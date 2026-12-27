import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2563008 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138550948364346) (lf 141838208024582) (lf 141838208024582)) (lf 11879686285) (lf 614411) (lf 133605831098546)) (node (lf 114910844559501) (lf 63225610002451) (lf 16443416725) (lf 8658067521)) (node (lf 1946378251) (lf 35737953443865) (lf 133606435250403) (lf 3342661)) (node (lf 100616656707719) (lf 106115557138589) (lf 1071985919098699946) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 133057014022256) (lf 22541666230281) (lf 22541666230281)) (lf 96768768688294) (lf 14832771277) (lf 139104664576181)) (node (lf 12013723795) (lf 1089973376620331187) (lf 14564368537) (lf 3490073)) (node (lf 103914654638235) (lf 106115288604825) (lf 128108608413863) (lf 3178845)) (node (lf 7046897705) (lf 11806208974138999439392) (lf 132507057627309) (lf 1245208))) (node (node (lf 614411) (lf 62126769446953) (lf 62127843385361) (lf 13872528070709319761976)) (node (lf 954862087519248530) (lf 16443220149) (lf 8389369885) (lf 3244331)) (node (lf 35736342732817) (lf 1414162721943142426) (lf 13282196222757367775272) (lf 3178861)) (node (lf 32438747488267) (lf 1679561) (lf 62129722499121) (lf 131951865233436))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 133604958691475) (lf 14020102025498824769596)) (node (lf 48930482233367) (lf 101167352135830) (lf 14967054497) (lf 3391803)) (node (lf 1417385) (lf 68723570860085) (lf 1925227) (lf 3342709)) (node (lf 837765199746654346) (lf 7047159881) (lf 1085497268139327664) (lf 128654538260526)))) (node (node (node (node (lf 9799024774) (lf 133053792796736) (lf 9799024774) (lf 9799024774)) (lf 15906218125) (lf 15705137290) (lf 66528306159669)) (node (lf 936845489248239752) (lf 11289920815357093109778) (lf 188022394601542) (lf 3162371)) (node (lf 10404224881745549475850) (lf 106115288719541) (lf 1892455) (lf 3359063)) (node (lf 127005875364007) (lf 139101174472861) (lf 68727060930637) (lf 1179664))) (node (node (node (lf 110511187370119) (lf 138554706460786) (lf 110511187370119) (lf 110511187370119)) (lf 130853629149350) (lf 14832738445) (lf 136905641074869)) (node (lf 14161436819) (lf 3825639475) (lf 16711884953) (lf 3244321)) (node (lf 103914386186381) (lf 7084382990303170461848) (lf 1044962122311188646) (lf 3309923)) (node (lf 15637749927) (lf 11806492703664302850080) (lf 1080994218401956012) (lf 126454038577176))) (node (node (lf 11476770955) (lf 132503030849709) (lf 16174948553) (lf 136904835801273)) (node (lf 1677910023) (lf 31339772796967) (lf 16980353237) (lf 3440943)) (node (lf 88521223381137) (lf 102816351084699) (lf 132506789404841) (lf 3375473)) (node (lf 10994736874783114616842) (lf 1630279) (lf 13577380161131920359472) (lf 1425454))) (node (node (lf 139275) (lf 8855234388183685070992) (lf 7852433491) (lf 139104664395965)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 14832771233) (lf 3522875)) (node (lf 1368103) (lf 68723839311901) (lf 1630362445917470762) (lf 3449251)) (node (lf 1417261) (lf 13490512009) (lf 63228563054643) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 3288719403) (lf 7315497035) (lf 68727597867061)) (node (lf 3422740499) (lf 102816485367955) (lf 1777753) (lf 3293443)) (node (lf 102265051635858) (lf 106115288719513) (lf 1612345848116297798) (lf 3490135)) (node (lf 1035927981531660455) (lf 9298023808194401697964) (lf 139104396091627) (lf 105562780467216))) (node (node (lf 110512261243017) (lf 35737416622121) (lf 663623) (lf 1135041812513849524)) (node (lf 99516071190675) (lf 12416622771) (lf 190221686292554) (lf 3195173)) (node (lf 8117288054694580748428) (lf 1531963) (lf 66528037642343) (lf 3457383)) (node (lf 12416524425) (lf 106115288670369) (lf 16175194343) (lf 136349643374616))) (node (node (lf 13624500363) (lf 106114751783057) (lf 1080978823225868432) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 1396146674501828630) (lf 16980353181) (lf 3277107)) (node (lf 10805813393) (lf 103366643761306) (lf 136905372803273) (lf 3482023)) (node (lf 129204361732267) (lf 127007083520135) (lf 132507057856721) (lf 1884262))) (node (node (lf 385035) (lf 1466419) (lf 14832804051) (lf 139104597278908)) (node (lf 119309428007061) (lf 35737953558553) (lf 122060556337312) (lf 3440961)) (node (lf 30239724199943) (lf 106115557187757) (lf 130307900334251) (lf 3219847)) (node (lf 4094042157) (lf 15638143177) (lf 1666395090623021106) (lf 136351656640566)))) (node (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 14027432139) (lf 139104933028083)) (node (lf 10403094675) (lf 133603213631667) (lf 5973286937) (lf 3482023)) (node (lf 33537319477275) (lf 136901614297241) (lf 131407277777123) (lf 3440987)) (node (lf 3288670247) (lf 35738222010417) (lf 139104127639725) (lf 133050571571216))) (node (node (lf 900812294652559497) (lf 62125695688721) (lf 7583965261) (lf 66527500640313)) (node (lf 117108525703317) (lf 12685090997) (lf 1810525) (lf 3326245)) (node (lf 8117414157133615890572) (lf 32439015923739) (lf 66527500754985) (lf 3342697)) (node (lf 1400875) (lf 106115489988768) (lf 16040911023) (lf 102265050841116))) (node (node (lf 95117487743115) (lf 132504104607917) (lf 63227623530515) (lf 68727329366109)) (node (lf 100065759912070) (lf 101717107957911) (lf 14967087321) (lf 3473719)) (node (lf 12953329817) (lf 35738222026805) (lf 1117024664621465800) (lf 3506547)) (node (lf 102816082649227) (lf 1646665) (lf 1085498367919587536) (lf 2031736))) (node (node (lf 5436088337) (lf 63225878454323) (lf 16443449557) (lf 1958111)) (node (lf 7969822186296669536392) (lf 66524279136281) (lf 63229100089443) (lf 3178821)) (node (lf 10847144912192706764806) (lf 139100906021045) (lf 1071986469458690218) (lf 3359103)) (node (lf 12684992683) (lf 1663051) (lf 134156727894194) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 129206375243915) (lf 2007157)) (node (lf 114910844559497) (lf 63225878437907) (lf 9003002018649834406036) (lf 8658034801)) (node (lf 3959660571) (lf 66524816023593) (lf 15705358563) (lf 3408207)) (node (lf 127005875314855) (lf 139101174472885) (lf 1941613) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 136355548954736) (lf 40133852274697) (lf 40133852274697)) (lf 1071953480082866342) (lf 15906513101) (lf 134706483601589)) (node (lf 14161207443) (lf 1089971177462849682) (lf 136903762026649) (lf 3244315)) (node (lf 121506840682651) (lf 136902151184553) (lf 131407143526567) (lf 3318163)) (node (lf 11879653543) (lf 11806492703664571351088) (lf 139104127393965) (lf 100065759117336))) (node (node (lf 2885902347) (lf 62126769446929) (lf 16174948557) (lf 136905641238745)) (node (lf 1237015) (lf 16443154581) (lf 68725718556701) (lf 3309867)) (node (lf 35736342700049) (lf 103916399648939) (lf 13282196226605859799080) (lf 3244397)) (node (lf 58827831894059) (lf 1745097) (lf 13577380161132188991568) (lf 133051376877596))) (node (node (lf 112711552966797) (lf 132504104607889) (lf 14228807826) (lf 14020102025498287898684)) (node (lf 48932092846103) (lf 101167352037526) (lf 14966988961) (lf 3440955)) (node (lf 1482921) (lf 68723570860061) (lf 59930564976683) (lf 3252619)) (node (lf 1053937981860438154) (lf 14027399367) (lf 1990771) (lf 131953073193006)))) (node (node (node (node (lf 188423) (lf 136352327729216) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 1679437) (lf 68727329415253)) (node (lf 936845490254913676) (lf 102816619602099) (lf 188022394601494) (lf 3187075)) (node (lf 102814874558611) (lf 101717107974297) (lf 57731273482311) (lf 3408215)) (node (lf 127005338427527) (lf 139100905971869) (lf 68727060930605) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 15906480269) (lf 139104664330421)) (node (lf 1220629) (lf 7852171315) (lf 136903761928345) (lf 3293473)) (node (lf 121506572181645) (lf 9150449853405433594024) (lf 1071984270166769830) (lf 3342691)) (node (lf 12416589993) (lf 106115557171377) (lf 1135037413930401964) (lf 128653061865496))) (node (node (lf 13624254603) (lf 106114751783081) (lf 14027399313) (lf 136905574121688)) (node (lf 3691192343) (lf 31339772796951) (lf 14832803997) (lf 3457327)) (node (lf 106113677893785) (lf 846779546229620890) (lf 136904835915977) (lf 3408241)) (node (lf 10994736881380184383498) (lf 598087) (lf 132507192107217) (lf 1490998))) (node (node (lf 3154255879) (lf 8855301943827497320592) (lf 7852466261) (lf 139104127525053)) (node (lf 119307280507029) (lf 31339772813337) (lf 14564335777) (lf 3350935)) (node (lf 30239724216359) (lf 68723570810909) (lf 1630362445917274154) (lf 3473785)) (node (lf 3288703019) (lf 14564335817) (lf 1666395641519816786) (lf 128655075131446)))) (node (node (node (node (lf 10134560903) (lf 133056342933606) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 6241787981) (lf 13724918087124272185396)) (node (lf 3422773267) (lf 133603213615283) (lf 8120901717) (lf 3326211)) (node (lf 102265051635850) (lf 136902151184567) (lf 1612345848116297766) (lf 3539287)) (node (lf 1035923583082487942) (lf 9298010295745849426076) (lf 132507057873101) (lf 126453501706256))) (node (node (lf 756688309946753158) (lf 62125695688745) (lf 614471) (lf 1135043461982617780)) (node (lf 117108257235091) (lf 12685058227) (lf 190221686292506) (lf 3227941)) (node (lf 8117414157133615939732) (lf 33539064487979) (lf 62129454243913) (lf 3506535)) (node (lf 15637881001) (lf 869298094524989600) (lf 16175194287) (lf 138548666662936))) (node (node (lf 909820593553113227) (lf 132504104607919) (lf 1728595) (lf 136904768684216)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 139103053717661) (lf 3359031)) (node (lf 12953329821) (lf 846779546229620890) (lf 136905372803241) (lf 3539313)) (node (lf 102815948431499) (lf 15436677319) (lf 132507057856689) (lf 1917034))) (node (node (lf 385031) (lf 32439284441139) (lf 16443416787) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 66524816023607) (lf 122060287901856) (lf 3473729)) (node (lf 56628540203047) (lf 106115557187741) (lf 130307900137643) (lf 3375485)) (node (lf 7315267629) (lf 14564270217) (lf 134706483716275) (lf 138550679928886)))) (node (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 131403519221931) (lf 14832738507) (lf 136905641320661)) (node (lf 12013707411) (lf 133602945163411) (lf 8120901657) (lf 3514795)) (node (lf 51129505521691) (lf 106115288703129) (lf 128108608643271) (lf 3473755)) (node (lf 3825541159) (lf 35738222010401) (lf 130307900154029) (lf 136349106503696))) (node (node (lf 1138699) (lf 35737416605713) (lf 7583965257) (lf 13872528070710125199448)) (node (lf 810733705035423890) (lf 12416622741) (lf 8389369941) (lf 3162407)) (node (lf 1318945) (lf 1414163272303001642) (lf 66528037642313) (lf 3359083)) (node (lf 32438747504683) (lf 106115221553312) (lf 1080995317913796782) (lf 105563585773596))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 942163) (lf 68727329366077)) (node (lf 100065692762246) (lf 100617327796375) (lf 14967087313) (lf 3506487)) (node (lf 12953329809) (lf 35738222026797) (lf 1080992019110232232) (lf 3539315)) (node (lf 129205167055019) (lf 5973286983) (lf 1085498367919587504) (lf 2064508))) (node (node (lf 5436219409) (lf 63225475784723) (lf 14564368533) (lf 1949918)) (node (lf 7969822190145161576584) (lf 35737953542169) (lf 194620672491619) (lf 3227973)) (node (lf 100617059377319) (lf 103916399599773) (lf 8781713157805590528170) (lf 3383707)) (node (lf 11611234445) (lf 630859) (lf 134156727763122) (lf 131953878499386))))) (node (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 15705145547) (lf 68727597867123)) (node (lf 792721505079361672) (lf 11289668611578937106450) (lf 5973368855) (lf 8658034753)) (node (lf 3959644179) (lf 66524816023577) (lf 16242229475) (lf 3457359)) (node (lf 127004935774343) (lf 106115557073053) (lf 68727060930667) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 130853696299178) (lf 14027432077) (lf 139104933028053)) (node (lf 12013756563) (lf 1089973376486105234) (lf 16711885001) (lf 3375389)) (node (lf 103914386186389) (lf 136902151184537) (lf 1071984270166999238) (lf 3514795)) (node (lf 12416524455) (lf 11806492703664571351072) (lf 1135039063399416012) (lf 102264782405656))) (node (node (lf 5033517067) (lf 106114751783085) (lf 14027432081) (lf 136905641238713)) (node (lf 30238247673875) (lf 9002857885867424759956) (lf 68725718491165) (lf 3359023)) (node (lf 1297054836503805968) (lf 103916399648923) (lf 136905372803303) (lf 3342701)) (node (lf 58827026554891) (lf 1745101) (lf 13577380161132188991536) (lf 136349911810076))) (node (node (lf 918828891648401546) (lf 7084346957107568115856) (lf 16242073746) (lf 139104664527069)) (node (lf 48932092911641) (lf 100617260679318) (lf 14832836817) (lf 3473723)) (node (lf 1482925) (lf 68723839311925) (lf 58830516477995) (lf 3375481)) (node (lf 1053944578930204810) (lf 14564270279) (lf 64329148555315) (lf 102266795671606)))) (node (node (node (node (lf 319495) (lf 138551351017536) (lf 319495) (lf 319495)) (lf 1433647) (lf 5436448843) (lf 68727329415221)) (node (lf 936845490254913672) (lf 100617462112403) (lf 188022394503190) (lf 3227907)) (node (lf 102814874558603) (lf 136901614297269) (lf 57731273482279) (lf 3424599)) (node (lf 127005875298439) (lf 139100905906333) (lf 13429788191944845393964) (lf 100065222246416))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 8707854109071898132620) (lf 1135043461982863540)) (node (lf 29139004497941) (lf 4094107701) (lf 1117012018828214424) (lf 3326241)) (node (lf 121508719730837) (lf 9150418326558640242840) (lf 1071983720075411622) (lf 3359079)) (node (lf 11879653513) (lf 106115557171361) (lf 1135039063399170220) (lf 131951596797976))) (node (node (lf 11476885643) (lf 97318524493969) (lf 132505178546321) (lf 136905574121656)) (node (lf 3691175955) (lf 30239992635415) (lf 16980353229) (lf 3522863)) (node (lf 10805813401) (lf 103366643826858) (lf 136904835915945) (lf 3441009)) (node (lf 102816082665643) (lf 843847) (lf 132507192074449) (lf 1523770))) (node (node (lf 139271) (lf 8855301943827497287824) (lf 7852499029) (lf 139104597410012)) (node (lf 101715094446217) (lf 66524279136309) (lf 122060556402896) (lf 3375425)) (node (lf 56628003282983) (lf 68723570745373) (lf 1630361895557480490) (lf 3539321)) (node (lf 4094009387) (lf 15638077641) (lf 1666395641519816754) (lf 131953610063926)))) (node (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 3154468903) (lf 7315529805) (lf 13724936101522781667380)) (node (lf 5570453523) (lf 133602810945683) (lf 5973385241) (lf 3350935)) (node (lf 102264984453258) (lf 101717107875993) (lf 1612345848116068390) (lf 3359067)) (node (lf 1035927981128999046) (lf 9298023808193998979228) (lf 132507057873069) (lf 128652524994576))) (node (node (lf 900812294115631238) (lf 35737416622097) (lf 183623811153990) (lf 2039929)) (node (lf 117108525670547) (lf 12148170901) (lf 190221686226970) (lf 3260709)) (node (lf 8117414157133615939724) (lf 33539064487963) (lf 62129454243881) (lf 3178857)) (node (lf 15637749897) (lf 106115490054320) (lf 16040943847) (lf 1277980))) (node (node (lf 1155085) (lf 132503030849681) (lf 696403) (lf 1121530463204868280)) (node (lf 83573018345606) (lf 1396146124410372118) (lf 139103053652125) (lf 3408183)) (node (lf 106113677861009) (lf 102816283967642) (lf 132506789159081) (lf 3391859)) (node (lf 129205167038635) (lf 13423403142) (lf 132507057660081) (lf 1966192))) (node (node (lf 1187857) (lf 63225610018867) (lf 14295916693) (lf 1139544861982818492)) (node (lf 7969714099905612644488) (lf 31339772715033) (lf 120960776274080) (lf 3522881)) (node (lf 56628003266567) (lf 139101174472891) (lf 131407411962027) (lf 3391869)) (node (lf 7315365933) (lf 15638012041) (lf 134706483585203) (lf 105565599039546)))) (node (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 131403519221927) (lf 15906480331) (lf 136905641320629)) (node (lf 14161191059) (lf 133603213598867) (lf 66526426865689) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 136902151184565) (lf 128108608643239) (lf 3490139)) (node (lf 3825606697) (lf 35738221944865) (lf 139104396091597) (lf 138548129792016))) (node (node (lf 221195) (lf 62126769446957) (lf 7583965201) (lf 13872528070710125199416)) (node (lf 954848893111279762) (lf 16443187381) (lf 8389369933) (lf 3326247)) (node (lf 18143888220177) (lf 1414163272303001626) (lf 66528037642281) (lf 3391851)) (node (lf 58827026571307) (lf 696397) (lf 1974385) (lf 126454307012636))) (node (node (lf 112710479093899) (lf 106114751733905) (lf 679955) (lf 14020102025498824900700)) (node (lf 1253401) (lf 828762948696850582) (lf 14967087265) (lf 3522871)) (node (lf 864779649611399312) (lf 35738222026781) (lf 1117020816129196200) (lf 3277173)) (node (lf 129204361715851) (lf 7047028807) (lf 1085498367919390896) (lf 105564793733166))) (node (node (lf 97316510998665) (lf 32439284424723) (lf 16443482325) (lf 8658067577)) (node (lf 7969822190145161560200) (lf 66524816023605) (lf 194621209362531) (lf 3260741)) (node (lf 96218610196615) (lf 139100906021037) (lf 1071986469458493610) (lf 3408255)) (node (lf 15906218155) (lf 7181279307) (lf 1099011914909499570) (lf 133053390143546))))) (node (node (node (node (node (lf 1204363) (lf 131954281152576) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 13691871370) (lf 66528306159701)) (node (lf 936836693155217544) (lf 11289920813158069854226) (lf 5973270551) (lf 8657969217)) (node (lf 3959644171) (lf 66524279021593) (lf 16242262243) (lf 3490127)) (node (lf 100617059360903) (lf 139101174472877) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 136355683172466) (lf 92918464454791) (lf 92918464454791)) (lf 130853696299174) (lf 15906611405) (lf 139104933028021)) (node (lf 14161240211) (lf 1482805) (lf 14564270233) (lf 3178785)) (node (lf 121506572230805) (lf 136901614182553) (lf 1071984270166999206) (lf 3162467)) (node (lf 11342766217) (lf 11806492703664571285536) (lf 1135039063399415980) (lf 105563317338136))) (node (node (lf 10403029131) (lf 97318524526737) (lf 132505178579089) (lf 136905641107641)) (node (lf 1677910035) (lf 1499191) (lf 12839492372788570325020) (lf 3408175)) (node (lf 1297071879269613592) (lf 103916399583387) (lf 132506789404873) (lf 3285391)) (node (lf 58827831861259) (lf 14228750536) (lf 13577380161132188794928) (lf 138548935098396))) (node (node (lf 918828892453707914) (lf 8855301943827497320616) (lf 1744981) (lf 139104664527037)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 14832836769) (lf 3506491)) (node (lf 12081004712) (lf 68723839311917) (lf 1630362445917470794) (lf 3424633)) (node (lf 1053944579064422538) (lf 15638012103) (lf 64329148424243) (lf 105565330604086)))) (node (node (node (node (lf 581639) (lf 128658296356966) (lf 581639) (lf 581639)) (lf 26941189349415) (lf 6241755211) (lf 68727597867093)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 188021991850006) (lf 3285391)) (node (lf 85772310036618) (lf 106115288719529) (lf 57731273252903) (lf 3473751)) (node (lf 819750800968704134) (lf 7084401006900703232156) (lf 13429788193594314162220) (lf 102264245534736))) (node (node (lf 110512261177481) (lf 62125695688749) (lf 5436432455) (lf 1117027414004367540)) (node (lf 86321931657363) (lf 7852204085) (lf 6241738779) (lf 3178789)) (node (lf 6936696433977169445004) (lf 9150449853405299277976) (lf 1908841) (lf 3424615)) (node (lf 15637815465) (lf 106115557105825) (lf 16175194347) (lf 133051108442136))) (node (node (lf 13624369291) (lf 132503030849705) (lf 16174948497) (lf 136905573990584)) (node (lf 3691175943) (lf 1396146674501828646) (lf 14832738461) (lf 3162419)) (node (lf 106113677893777) (lf 103366643826842) (lf 128108608430249) (lf 3457393)) (node (lf 96218878664843) (lf 581639) (lf 132507191877809) (lf 1572928))) (node (node (lf 385041) (lf 8855301943827363070096) (lf 14564368595) (lf 139104597409980)) (node (lf 119307280490633) (lf 35737953558569) (lf 122060556402848) (lf 3408193)) (node (lf 56628540153895) (lf 106115557187765) (lf 131407546245291) (lf 3187075)) (node (lf 7315234859) (lf 14027399305) (lf 1666395641519685682) (lf 133053121708086)))) (node (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 7315628109) (lf 13724936103172250435636)) (node (lf 10134659219) (lf 102816619585683) (lf 8120901705) (lf 3449251)) (node (lf 1286173) (lf 136901614297257) (lf 1612345298024710182) (lf 3391835)) (node (lf 1384489) (lf 1581121) (lf 139104127639757) (lf 131951059927056))) (node (node (lf 900812294652502150) (lf 62126769446959) (lf 1712209) (lf 66528306077753)) (node (lf 99516339658901) (lf 16443154611) (lf 190221015138330) (lf 3309861)) (node (lf 8117414155484147122316) (lf 33539064422427) (lf 66527500755017) (lf 3211625)) (node (lf 8560118009301034123400) (lf 106115490054304) (lf 16040943791) (lf 100066027552796))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 7718215763) (lf 2072701)) (node (lf 100065759912082) (lf 101717107957927) (lf 1135028616360984732) (lf 3424567)) (node (lf 10805780625) (lf 1548349) (lf 136904835670185) (lf 3424627)) (node (lf 129204227498123) (lf 15436669062) (lf 132506789224625) (lf 1982578))) (node (node (lf 3288604689) (lf 32439150206995) (lf 14832836821) (lf 3129472)) (node (lf 7969822190145161576596) (lf 66524279136297) (lf 1859683) (lf 3547567)) (node (lf 56628540137479) (lf 103916399665309) (lf 1071986469458690250) (lf 3416479)) (node (lf 11879686315) (lf 8560262142083443769480) (lf 134156727894226) (lf 126456320278586)))) (node (node (node (node (lf 891803995751907463) (lf 138554169589866) (lf 891803995751907463) (lf 891803995751907463)) (lf 131403384971431) (lf 13758980237) (lf 139104664576213)) (node (lf 10403111059) (lf 837769598330101906) (lf 16711885013) (lf 3383707)) (node (lf 85837127663780156267462668) (lf 136901614280857) (lf 131407277777063) (lf 3539291)) (node (lf 7046832169) (lf 35737953509409) (lf 139104396091565) (lf 85772107743256))) (node (node (lf 352267) (lf 62125695672337) (lf 62127843418129) (lf 13872528070710125068344)) (node (lf 954862087250813074) (lf 12685058197) (lf 6241755165) (lf 3162411)) (node (lf 35736342732825) (lf 1414163272302936090) (lf 13282160193960348811304) (lf 3457387)) (node (lf 58827831877675) (lf 178126521466952) (lf 62129722695729) (lf 128653330300956))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 7718199315) (lf 14020102025498824900668)) (node (lf 31338296188951) (lf 101167352135846) (lf 14967054545) (lf 3359035)) (node (lf 160532187676712) (lf 68723839311931) (lf 1117024664621220008) (lf 3309941)) (node (lf 129205167022219) (lf 7047094345) (lf 1085498367650955440) (lf 126455514972206))) (node (node (lf 114908697043081) (lf 63225878470707) (lf 14832803989) (lf 8658067569)) (node (lf 1269787) (lf 66524279119897) (lf 194621209395299) (lf 3293509)) (node (lf 127005338443943) (lf 139100906021021) (lf 1062978719843958954) (lf 3441023)) (node (lf 12685025453) (lf 876619) (lf 1099011914909499570) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7611c82430fb9 0x1f743c582370f21 0x1f761f583c68f17 0x1b22396c77b0e59) (w 0x1bb2364c72f0ed2 0x1a7437a482d8ef6 0x20be3b487668deb 0x1da43a648318de2)) (q (w 0x1d9e2e4874d8ece 0x1b12419c5010a49 0x14c431d48358ef6 0x1a7c3bc8676906f) (w 0x20e63bd87788d3f 0x1b7a41dc72d0ec9 0x1c8c35b46df8ef6 0x20f61df815f0dfe))) (q (q (w 0x145c41fc6990e61 0xb940d282e09083 0x20e641c87649087 0x211e41b88458cee) (w 0x157a362c82d0d89 0x10643ee48498352 0x1de43bd87489097 0x1d0a426c6770b92)) (q (w 0x57c2c686b30ec6 0x21460ed8228909f 0xb8a429c173042d 0xea242ac0d3030e) (w 0x1e0c33b4857846e 0x19dc34e878490b3 0x21761ae87c090b7 0x217e3e481db0f99)))) (q (q (q (w 0x22430c6390b91 0x1dbc3674863853a 0x57c14386af0d9f 0x219617982ce850f) (w 0x18ca433c35f0745 0xd8432f4869857a 0x1712435c67d0c22 0xda436c2330a7a)) (q (w 0x924112486f802a 0xa7a439c1d110e3 0x7f433748758562 0x16442ec487783f2) (w 0x21ee30c85fa90f3 0x3f243ec31b02cd 0x1544325487f8952 0x220e17380fc9103))) (q (q (w 0xeea442c7510e09 0x1124279488784be 0x1c1e39287069113 0x1bba36bc6970dad) (w 0xe9c377c7750eee 0x42c08680089117 0x1c563bd8714911b 0x1b82373c69b0dcd)) (q (w 0x1b9c38e46e18eee 0x223e38a87728dcf 0xedc1dd81ff0725 0x224e34a87009123) (w 0x1b723bfc77f0ced 0x13241e3485b90b6 0x80c1dc4895899a 0x22661c38673112f))))) (q (q (q (q (w 0x88a44dc32110f9 0x1a64365489d8312 0x44c0038110913f 0x44e3bd86d28223) (w 0x1c3234dc69b0db5 0x1dec38446d38ed2 0x1e02386c7650e13 0x1b2e33b86cb0ea2)) (q (w 0x892366c69d0d99 0x9141dc48a1839e 0xb92452c3871147 0x1ddc3ba48a78312) (w 0x22ae0d481669153 0x1b42456c24502cd 0xa2635a82890d1e 0x1ae2347c32102cd))) (q (q (w 0x8a234ac15f0d2a 0xb5c11446b983b2 0x193a368c1cd069a 0x92c45648af8c32) (w 0xed40fb834c915b 0x187445548b186e2 0xd3a455c64f0ca6 0x1341a648b386ea)) (q (w 0x76c11148b5869e 0x22e60ed857c916f 0x17e245dc2530769 0x14042bc48bd8c32) (w 0x23060c48226917f 0x112444a48c384a6 0x231e3bb8716918b 0x19f43ed48c98e16)))) (q (q (q (w 0x1f6c46287d49197 0x233e34287d8919b 0x110c27648d18f9e 0x18942a88895078e) (w 0x1452469c64f0ca6 0xc9443f48d58e5e 0x235e30c864a90ff 0x177234bc69711a9)) (q (w 0x116c3eb48d58b3a 0x5fc2a4852a91b3 0x237641f870e91b7 0x194c16081af02cd) (w 0xee246fc1ff0c9e 0x238e1c388e184b2 0xedc1dd84a911bd 0x30246fc31102b2))) (q (q (w 0x4b615f847f025a 0x874472c2b305bd 0x25c09648e7915a 0x62447288ac825b) (w 0x6242dc852a91cb 0x23ae0c4822891d3 0x1f1a476c45b1025 0x1de2477c35f06ba)) (q (w 0x1de633b83a7105a 0x14c428a482d86d2 0x1ae633c86b891e3 0x26423f81270181) (w 0x23ce27c87d2824f 0xad406048f58fae 0x23e60ec822491ef 0x17742ed83ed0ab9)))))) (q (q (q (q (q (w 0x5ec125822691f7 0x23fe392878291fb 0x24061b7828b0699 0x240e068829705c1) (w 0x24161f583f10bbd 0x1724483c6990e9d 0x13c2be85069213 0x7e4103857c9217)) (q (w 0x243e21185ac921b 0xcfa39dc77b0e75 0xcb23bdc3630386 0xea2488c16102ca) (w 0x8ac1134913846a 0x1d5e3b48756922b 0x16aa48bc0490109 0x24662ef85db0846))) (q (q (w 0x594195491b8366 0x1bbc1d2491d82c2 0x1bbc330491f8cc2 0x1b563bb86d48ddf) (w 0x9c41a649218eaa 0xac415c834e9247 0x249e0e68224924b 0xe92494c1f702cd)) (q (w 0x1dbc344492b8dda 0x57c00086af125b 0x6f60de81c5125f 0x1d520e2c6050fb1) (w 0x248416847558eee 0x24c61f980349243 0x1f6a499c6ed074d 0x1a2400041c5838a)))) (q (q (q (w 0x22a43a546898d16 0x1d2e30285ee8d17 0x89a49ac1f703c9 0xbcc3d84937802a) (w 0xe4c1da493985e2 0x5840b1893b84be 0x24fe17c87a0927b 0x198234ec69d0dd1)) (q (w 0x5cc28b46e98c0a 0x250e36f87729283 0x16024a2c6990db1 0x19024a3c04d009e) (w 0x16442bc49498a62 0x1a6634c86f29297 0x1d3a4a6c1db0449 0x253e1d486998d32))) (q (q (w 0x254630183570ce1 0x1f3a4a9c5910cd9 0x11e4317495585e6 0x2566301867092af) (w 0x1b9439fc7510e7d 0x19cc160866c92b7 0x257e0ff822492bb 0x68c112496183f2)) (q (w 0x25164a2873092c7 0x15aa4b2c27f0679 0x256c19f49678386 0x19b24adc1c30ad6) (w 0x1ddc39e49698b06 0x25ae18783b48e7b 0x89a4b6c5d50b51 0x160c339496f849a))))) (q (q (q (q (w 0x1a7419d497186ae 0x25d62a385d892e7 0x14424bbc47d0ce5 0xdd433849798a5e) (w 0x252624d894892f7 0x1f8e3f182350f2d 0x1f8a4bec20d046e 0x161433147e38f16)) (q (w 0x260617c880a92ff 0x171a4c1c06f0f21 0x1da439749858b0a 0x1da61b187ba8e5f) (w 0x9ba4c3c477078d 0x6bc2ae498982ca 0xf1a4c5c5d90bba 0x12941e3498d88f2))) (q (q (w 0x1b5636a8716931f 0x192c32982bd0c61 0x264624d863e8e2f 0x9ae136816104d5) (w 0x9b628a894505a5 0x156a4a2c2b10651 0x264e325864f0366 0x6ac4cac1af0ca5)) (q (w 0x266639f856a932f 0x225a4cdc50d0b89 0x64a44bc90f040e 0xb944cec2e1034a) (w 0xeec15c83b8933f 0x449686f89343 0x16dc28146f9877e 0x9f4497492d8b72)))) (q (q (q (w 0xb0431949a384e6 0x135a4d3c669134b 0xcb24d4c37506e6 0x26ae1dc83b70356) (w 0xb924d6c449078d 0x108427749af8532 0xf1425689b189e6 0xb9c16f49b38782)) (q (w 0x13c442584ee936b 0x26e614c8354936f 0xd424ddc30f076d 0x7fc1db49bd86e2) (w 0xfac27749bf8776 0x11e433649c189e2 0x110c2e583c71387 0x27162ab864a8b97))) (q (q (w 0xf524e3c02f078d 0x11f42fb49c987ca 0x192c0d9864e9397 0xa26144815e939b) (w 0x180245fc5b5117d 0xa3417049cf8532 0x56c22284f0851b 0x19dc41c863e93a3)) (q (w 0x1df24e9c6051073 0x19dc25889d5918e 0x12cc36a82d093af 0x1be236ac45b04fe) (w 0x14aa4ecc3fb0802 0xe924edc3ed07c6 0x11424eec68106d2 0xf0c27684ef02a2))))))) (q (q (q (q (q (q (w 0x109c2d549df878a 0x15b419c85f093c3 0x278e12f85da8673 0x177a4f2c5850acd) (w 0x52c1db49e78a8a 0x26de33c89b693d3 0x1d443c0c7810ced 0xf1a398c7310ea3)) (q (w 0x177a4f5c4a70942 0x19044f6c22b0a5e 0x263a4f7c3050752 0x110c4d6498f893e) (w 0x176410189e0935b 0x73c0b349f18bbe 0x27ce0c5817f0012 0x212c1e384230af5))) (q (q (w 0xb041a6457b87d6 0x258c114484b856e 0x27d614c85f892c7 0x27de0b385990c65) (w 0x1c424fcc85b05a1 0x1524293469b8d36 0xeea4fec18313f7 0x68c0c949ff84ba)) (q (w 0x280e3be86769403 0x1c42502c7750eee 0x123447fc67711fe 0x782504c3cd140f) (w 0x281432e4a0b83fa 0x60418a82e2941b 0x1dd43bb877c941f 0x1c0638083be8eeb)))) (q (q (q (w 0x101a3bbc38913d1 0x6144fd477d878a 0x14424f4c1670b5a 0x10dc27649fb8e62) (w 0x284e2e8864a9423 0x198a50ac7250e21 0x218a3bac6770eea 0x55c2794a1783be)) (q (w 0x286e34e87849433 0x1b7250ec6770682 0xbe44fc46dd8dee 0xc6432746f78196) (w 0x28861b1833c943f 0xeda511c2e70775 0x97c1da4a2582b2 0x7400d82e2944f))) (q (q (w 0x28ae18b86529453 0x170c3a7c7510e9d 0xb8400c8192945b 0x16bc33d4a2f85be) (w 0x1e0c33f86769463 0x1c4638887250f07 0x1442519c8450c81 0x6ac1714a358a62)) (q (w 0x28e618782de946f 0x160251dc0a305c1 0x16d433d4a3d87f2 0x149c0d28652947f) (w 0x60c2934a418a9a 0x17e2522c54d1487 0xefa523c61d051e 0x1a2c32e46fb8df6))))) (q (q (q (q (w 0x741ea4a498b86 0x29362928a4b8a4e 0x212629288490a59 0x192a527c2c1069d) (w 0x18643364a518a8a 0x29560d4855a94a7 0x180c3304a578ca6 0x187414785fa94b3)) (q (w 0x1bfe37f83be94b7 0x17dc30082b70c65 0xefc44986bc94bb 0x224e27083b68d7b) (w 0x1c7252fc4a30c9d 0x286c33b471d8e4a 0x29862d7898a9437 0x101a531c0b90905))) (q (q (w 0x29962bc857700a2 0x19b250dca1b0679 0x29a630f8a678992 0x12ca382c7510e09) (w 0x40c3a8c67713aa 0x13c423b84f293ab 0x29b61b9834e94d7 0x10d2537c8950cd9)) (q (w 0x7e40f04a71879a 0x15142ec4a738686 0x29de17883a894eb 0x29e6170801905bd) (w 0x21ba53dc3130c9d 0x26c47b486f834e 0x1f8e1cb87e291ef 0x20da4d3c47d134d)))) (q (q (q (w 0x56443f48378d06 0x283e0698a0e90ff 0x21b2439c5b310e5 0xeac472486d8d06) (w 0x277e26589de91cb 0x20b22e5c4e50b95 0x1a44000482d8d02 0x1a4e34980008d23)) (q (w 0x57a000c68d0001 0x1ac40af468d8d5e 0x1ac6359815e8d5f 0x57a359c6b502bd) (w 0x1bf41df415f8d6e 0x19de3c28676877f 0x1c9a350c7250d41 0x1dbc35d46b58ede))) (q (q (w 0x1aee3b786be8d6f 0x2357c7710d5d 0x1d8c35840018ec6 0x1afe3b186fa8d63) (w 0xefa359c7470d65 0x1c8c35543bf8e8e 0x1a4639186908d57 0x1ab237dc7230dfd)) (q (w 0x1bac34946ad8dd6 0x1bae211896c8d27 0x239a37ec68110cd 0x13448546ff8756) (w 0x1c9622485ca8e47 0x1bea393c8dd0a21 0xa7a3a3c4970926 0x2a42314763831a)))))) (q (q (q (q (q (w 0x1dc60fc81668edf 0x1e0444283ff14e1 0x1c0e46387028f0b 0x64a433c1031441) (w 0x1dbc2fc48dd802a 0x242e4638a0291cf 0x17724b6c3ff13ad 0x167453749d7884e)) (q (w 0x14dc29c883c9443 0x29f602681e294e3 0x29fe00280a3133d 0xd541a781f903c5) (w 0x1bb2540c007014e 0x1d3c2e34a838d3e 0x2a1612f81668e9f 0x1c3631f870d0915))) (q (q (w 0x272a543c59d1315 0x11cc30049cb88e2 0x16c433d4a898bf2 0x177c10185aa9517) (w 0x1cfc3c04a8d8bb2 0x19c410385a8951f 0x4c2533ca671523 0xd9c34a4a938092)) (q (w 0x198c44784b4952b 0x2a5e1b184c10206 0x294254cc3c91091 0xf2c37c4a9b8c36) (w 0xe141dc4a9d879e 0x2a8629d883c953f 0x118a551c15109e9 0x6341714aa58146)))) (q (q (q (w 0x2aa6349872a954f 0x1114555c15109e1 0x1a2c32f4aad899e 0x2abe54183a88d17) (w 0x1902558c22b074d 0x17ea418c3a91062 0x2ad61388ab388a6 0x22a55bc1bf1079)) (q (w 0x16143ba4ab98456 0x242e48584b49577 0x27c255ec51d05bd 0xdd433949f18a8a) (w 0x2b062c2874e957f 0xb7a561c4530915 0x127c54d4ac58346 0x8ac1ab83b89537))) (q (q (w 0x223e44784b2958f 0x19ea386c0cb0e19 0x1c743994ac989b6 0xffc1e685110962) (w 0x2b3619181669597 0x2a0c1d24acf863a 0x288e1158a2295a3 0xd8c081888f0cc1)) (q (w 0x219c2f384b2911f 0x160c2bb4ad38cc2 0xda4445866095ab 0x2b5e1bf86709117) (w 0x160456cc1fd0b59 0x1c3617c870c95b7 0x14fa56ec3cb13b1 0x13ea56fc6af0e6e))))) (q (q (q (q (w 0x13043774ae19552 0x159c39f870e8ddf 0xffc1e684f90912 0x34c07a4ae388b6) (w 0x223e260888e95cb 0x162e2c585891079 0xeec1db81ff04d1 0x2ba61ab83b695cf)) (q (w 0x2bae12c83710771 0x1894548ca910cd9 0x2bbe301864e95db 0x1de2578c66105ce) (w 0x40c5694af386be 0xc4c3294ad38982 0x29fe0548a7e95eb 0x18ba57bc2c10ce5))) (q (q (w 0x9c41a74af98582 0x1d5c38c4afb81fe 0x4d404c80be95fb 0x2be43394aff8272) (w 0x106c2bb4af98cda 0x134c26a83c69603 0x2c1634a87449607 0x2be44e1c4771385)) (q (w 0x17240ce863c960f 0x161432e4b098a7a 0x2c3627b85ec9617 0x2992587c2630771) (w 0xfb42ed4b118782 0x16d44194b138bba 0xf3c005848c9067 0x2c5e2808576962b)))) (q (q (q (w 0xabc30a4b198b6a 0x17e258dc63b0c82 0x103c21a4b1d8c42 0xb2c1424b1f8826) (w 0x2c860a783b88597 0xeea591c72909f5 0x107c0434b2584c6 0x21e62d78878964f)) (q (w 0x103e20b840f0acd 0x21a594c6950e71 0x18145854b2b8852 0x2cb601581b69617) (w 0x2cbe29683e70a4d 0xd42598c161031d 0x8ac0464b3386ea 0x2cde20d8a64966b))) (q (q (w 0xa8a59cc501162e 0xd541a88b3b8566 0xfac1f88878967b 0x2d060868350967f) (w 0x26b42784b4383be 0x90418186fc968b 0x101c0038462968f 0x2d2e1e684889693)) (q (w 0x2a025a6c4530911 0xf342464a818152 0xc0c12083a2969f 0x1984308860f0b16) (w 0x7542d64b518cc6 0xe8a5a9c58114ca 0x4b407e4b35966a 0xd42096c3b701f6)))))))) (q (q (q (q (q (q (q (w 0x2d5e1b88b5583aa 0x2d6621c85890b85 0xf042d885471519 0x2d7659f888896b7) (w 0x21e453285470a09 0xb7a5afc5910b5e 0x25c0604b618532 0x2b6204bc0fb01fa)) (q (w 0x2b662bb8581084e 0x72635886c10391 0x22a358c3130769 0x740c746c1840a) (w 0x2d962ce866c96c7 0x2d8e2938b630a49 0xb9417182b10549 0x27c62d889f096cf))) (q (q (w 0x2da617384910c9d 0x14925b5c551078d 0xf945264b6d8a96 0x128c1e34b6f8a4a) (w 0xc941dd44a38956 0x2dce23e871696e3 0x1f725bac54514a2 0x1c5a3eec4770842)) (q (w 0x17625bbc3c30aa2 0x6ac0b34b798b26 0x1664486867296f7 0x2dfe2cb83c696fb) (w 0xe925c0c3250ca5 0xd7c1d34b8386be 0x189c186864c970b 0x16641be8672970f)))) (q (q (q (w 0x189c1bc86709713 0xd4405282a29717 0x16d42824b8d869a 0xf0c1f68716971f) (w 0x1dfc3ab85ea9723 0x2e56186864e9727 0x59a5cbc2c10c61 0xe343394b999482)) (q (w 0x13dc5204b9b8b32 0x2e7e2a68a2a973b 0x18c25d0c1ab0ca5 0x21e25d1c55b02c6) (w 0x6c4e44ba5935a 0x2ea622d8b4a974f 0x2ea25bcc9ad16f1 0x18745ca48ff91fe))) (q (q (w 0xa640ea834c972b 0x2eb65208b629757 0x2d6a5d7c25b0bc1 0x81c3384bb187d6) (w 0x2ed62c1866e9767 0xd3a553c0d3154d 0x2d342fb4bb78532 0x187414985fa969b)) (q (w 0x2eee02f80849773 0x17da5dec59f0cdd 0xdc41da48e791ce 0x2f0614c8a2e977f) (w 0x2f0e27f86b50d19 0x156a569c36315a5 0x164c1e34bc5835e 0x2f26314864e978f))))) (q (q (q (q (w 0x2f2e1e186251325 0x2f362a985450325 0x17ac2f882ab0c2d 0x2f462cc866e979f) (w 0x2f4e2ca825b0bb9 0x1942576caed078d 0xadc527465185ce 0xf1c2cb8af8949f)) (q (w 0x2f5e1c1816697ab 0x90434a4bd9870e 0xaa41434bdb847a 0x14bc11585c497bb) (w 0xeda5efc64d076a 0x1d7c3094be18626 0xb9c1674be38df6 0x2cfc4e183c697cb))) (q (q (w 0x6ac2ef4b3f8b22 0x2fa600a803497cf 0xeda5f5c2b3053d 0x2fb631988690582) (w 0x9642ee82070771 0x278e2a489e297df 0x1d7a5f8c29d06a9 0xfc44244bf38df6)) (q (w 0x28543ac4bf58a4a 0xf142ce8af897ef 0x1534193865297f3 0x2ff61e285a897f7) (w 0x12225ffc45b0915 0x14c42e44c0188b6 0x3016431834e9807 0xcfa603c8c9091d)))) (q (q (q (w 0x22545ea4c098dce 0x302e13882de97ab 0x193a606c66511cd 0x129444a4c0f8c4e) (w 0x19b2608c4f309e2 0x18843384c138b2e 0x305e310866e982b 0xcfa60cc2591509)) (q (w 0x109c2ec4c1b8d3a 0x32c36a4c1d878e 0x30861d88652983f 0x16742ec86430cd9) (w 0xa0e14186889847 0x19ba612c3230ca5 0x11f45cb4c278406 0x18c2614c64f076e))) (q (q (w 0x30b63268c2b88f2 0x20f2617c2c10c99 0x6bc2af4c3186da 0x183c2c54c3387e2) (w 0x107c0324c358c22 0x30e608184b2986f 0x15fa577caef0cc1 0x14044244c3b8be6)) (q (w 0x640518008987b 0x1a3435d81ca987f 0x310e18287f09883 0x2422622c1db06a9) (w 0xd8c3314c478a62 0x14ec29e858a9893 0x313634c89849897 0xe92627c093050d)))))) (q (q (q (q (q (w 0x1982628c2fd06ca 0x314e1b283a5055e 0x315611682310d19 0x315e26784cb078d) (w 0x31661ac82fb0749 0x57a46ac44711a9 0xd5262dc22d0462 0x24ca62ec3510566)) (q (w 0x19ca62fc69f06ba 0x11bc2fb4c618992 0x14741134c6388f2 0x319e27b852498cb) (w 0x892634c1db06a1 0x31ae0ed88b90baa 0x89a636c50118c5 0x118a637c51d0bae))) (q (q (w 0xacc3384c7188de 0x89c49a822898e7 0x127c5bc898e926b 0x11be2378aa498eb) (w 0x101a552c2930699 0x31de2c08579083a 0xeea58dcbf31635 0xeda5f9c25d0642)) (q (w 0x31ee1c08c798636 0xd3a63ec257153d 0x42c0994c7f853a 0xe041db4c8186fe) (w 0x32161c081669907 0x14c44184c87870a 0x20ec28a4831846e 0x26409c483b8c82)))) (q (q (q (w 0x80c3394c89826a 0x140456d4c8b83fe 0xfc41e34adb962e 0x16d46368c8d96de) (w 0x18742fc4c8f8a02 0xdbc0b34c918526 0xd3264ac3711927 0x177264bc351014a)) (q (w 0x40c3bd4c9983fe 0x32761b187b49937 0xd8c3bd894312fd 0x2dce5b9864a8ef7) (w 0x2e8e38b8ba31325 0x23ea64fc1fd0449 0xa7a650c1610492 0x328e30085f7056e))) (q (q (w 0x2cf2652c1ed125d 0x31345c24ca783b2 0x16cc1124c4d8486 0x32ae0c482e29953) (w 0x149429681a9031d 0xd740a083a6995b 0x32c6130808c995f 0x282e2c08a0b0aed)) (q (w 0x5b60ba816d125d 0x15f20bac27f0bdd 0x1a2c2e24cb38b06 0x194c327852f0c06) (w 0x1aee35d868c8d17 0x85a65ac7550bdd 0x9fc1674cb78d9a 0x32ee15b866e9973))))) (q (q (q (q (w 0x85a53bc23714ed 0x9645df46c58d8a 0x32fe107833a997b 0x273415c83ad0651) (w 0x19a45cb4cc18c9e 0x330e10385ac972f 0x32ca662c2351709 0x5a46054cb38372)) (q (w 0x1b3434e82170676 0x331e2a285269817 0x332613983610675 0x2f1a2d1c5a30ce5) (w 0x25e43254bc7920a 0x33362c2865e9997 0x1762667c4f90bd9 0x18644734cd18aa2))) (q (q (w 0x19ba66acc6319a7 0xac40b3859906fa 0x335432789cd10ea 0x18642fc85f70152) (w 0x15e420e858099ab 0x335e0378796883b 0x22466cc06f0f11 0x337621e85c899b7)) (q (w 0x193266fcc6311cd 0x16542bc4ce18356 0x13c2034ce38b5e 0x15e4103858106a2) (w 0xac40b381d5083a 0x2a43278875139a 0x33962fb8cdf0bf2 0x101c00183d51959)))) (q (q (q (w 0x33a61e188e699cf 0x264a675ccd90f91 0x338c67285b519d2 0x21d4158816703aa) (w 0x2a466f864f139a 0xd4266fc5f90bee 0x330e20e85791986 0xd7c4b9c9730ced)) (q (w 0x1b0e34886c299d3 0x89411085b90329 0x33be493816699db 0x8a2678c96102cd) (w 0x11f43174cf3830e 0x33de3398cf58cde 0xb92438c5b310e1 0x21a267cc18701a6))) (q (q (w 0x89267dc5f91512 0x16cc1114cfd8b6e 0x34062d9822699ff 0xd42681c03501e9) (w 0x7e41a74d0592c2 0x13f42b34d0786aa 0x2cbc1ea4d098b06 0x34361e688029a17)) (q (w 0xd32447c45b111d 0x29c2fd4d0f8572 0x6ac0d282229a23 0x166467a8b889a27) (w 0xf242964cf586fa 0x345e1be8b8c9a2b 0x18ba68cc47108c5 0x2ecc336497792ee))))))) (q (q (q (q (q (q (w 0x8a40e889349767 0x32862d98ca09a37 0x16642bc4d1d8b3e 0x34862db81d11a3f) (w 0x89a682c1cd1a09 0x34960d58d23834a 0x882687c2b11a1d 0x18b2693c1ab034a)) (q (w 0xffc54b497792ee 0x34ae4d685de9a53 0x176a696c5b11209 0x1cac27e4d2f8b22) (w 0xffc21a4d318d2a 0x33b66938cec9a67 0x14aa69ac5b718ed 0x1bc3c64d378b6a))) (q (q (w 0x2494151834e9a73 0x34f6302881a9a77 0x34fe3ce86050f31 0x35062d785b10a05) (w 0x350e27789b109ad 0x1fa26a2c6190cdd 0x10940334d4789f2 0xeda6a4c085011a)) (q (w 0x109c2d44d4b86de 0x19c433781db1a9b 0x35460be82269a9f 0x59a6a9c18b0451) (w 0x352c0b34d559aa2 0x3566015808c9aaf 0x214269ac1db1a69 0x343c1db48518b6e)))) (q (q (q (w 0x76c2c04d5b86de 0x357e00c88509abb 0x135a559c6031565 0x27046b0c3c10786) (w 0x359619183ba9ac7 0x1f4a688cd1118fd 0x35343384d678b0a 0x35a615e8d4d8cde)) (q (w 0x35ae25c849109dd 0x2462691cd230659 0x35b667f85b303b6 0x89a6b7c3750771) (w 0x35540044d718316 0x355611281cd03b2 0x5f6126817d0441 0x35ce222844b078d))) (q (q (w 0x19e46bac019044d 0x35e612481669aef 0x16dc4934d7b849e 0x257c1a64d7d8406) (w 0x35fe0e88ce292bf 0x193c6c0c3f114a9 0xf0c52b4d838c9a 0x295e6c1863108f2)) (q (w 0x319a6c2c21905bd 0x1341a74c678792 0x361e15b82c11096 0x19e40fe82030445) (w 0x362e29885c49b13 0x9840b34d8d846e 0xb407a4d8f84b6 0xaa404882ca9b23))))) (q (q (q (q (w 0x364e1ba83b48597 0x36561e189ad16b5 0x2bde2c88af712a5 0x19ca4bac5b112e9) (w 0x16c42ed4d97912a 0x9246754d998a8a 0x33aa6cec44d1b37 0x11346ce8b130b66)) (q (w 0x7e41124d9d8b3e 0x7fc66c87c90b66 0x113c2cf8d9d1b2e 0x17842d8855c9b3b) (w 0x6ac2f04d9f8bba 0x12944e286530cca 0x16f432b8895119a 0xc8c6c949c58aa6))) (q (q (w 0x368e4d684ec9b43 0x12446968ae30fa1 0x34b61e387d30fae 0x36966d186791a55) (w 0x6ac6d286251399 0x154c32989c50aa6 0x36a6313864a9b4f 0xae46d5c8950ce1)) (q (w 0x19ba6d6c5510c4e 0x36b43274daf8b22 0x369c0b386271b52 0x190c510898e9b4f) (w 0x1932510cda70aa2 0x36b63138da98572 0x19bc6d8c59d131d 0x59a6d6c6271b5a)))) (q (q (q (w 0x28846d38dad138a 0x36b66d8866c938b 0x17842c1859d1a59 0x363c66c4d2d90f2) (w 0x18942d987c91a5a 0x263a696cdad0c32 0x26b2696cd2d1846 0x6ac3268dad8c4a)) (q (w 0xc8c3264db39a5a 0x36cc6d885da9b6b 0x59c69683eb0b96 0x172e4e28a211b4e) (w 0x172c3138da90ce1 0x1f422e5ca21138a 0xffc25a49c591ea 0x34b622683c69443))) (q (q (w 0x28b633f85851459 0x157a6d3c38b0ce1 0x70c2b44da987e2 0x81c09b87b49b67) (w 0x160c2d68a970412 0x5fc6854db78fb6 0x14042da816703c2 0xf9c1ea4db980a2)) (q (w 0x36e40b081d116c6 0x16d400282950536 0x7fc0b34db98a02 0x152433985dd1b77) (w 0x157c0d982e29b7b 0x239c310829f1b7a 0xf1420c876f14ba 0x742b98b39080e)))))) (q (q (q (q (q (w 0x241e88a4d0036 0x16d428080511b72 0x327609b8c9c9b73 0xf143b7867314b9) (w 0x36e41a18b39080e 0x1442b985010b6a 0xf5400284628edf 0x18045448b111b73)) (q (w 0x14042da85730ede 0x101c0258cda8edf 0x59c0d1817f0f92 0x180452e82b70b32) (w 0xfa45978b490bee 0x10742bc83c307c6 0x2c4628085b50ede 0x101c6dec00307a9))) (q (q (w 0x16d43b7841d1622 0x165c52e476f8a02 0x2c4628083c71b72 0x174c149822703c1) (w 0x2c640fe8adb13d2 0x2a241e285b50b02 0x10e458d49e98a02 0x241c3b285c30876)) (q (w 0x126c244870f0e12 0x114c23a80f90f42 0x157c2fb86830366 0x195c2c8861f0faa) (w 0x2c442338c6d13d2 0x14bc29080170036 0x178c6de8a4d07aa 0x1f641e485010b6a)))) (q (q (q (w 0x27a63b78b190b06 0x85c66c822b0111 0x1f6c33e87809623 0x2d8c14785f90c42) (w 0x227c66d81a302ce 0x77402487c91622 0x6e458c81fd0fb2 0xf9c1f1876f0b02)) (q (w 0x27a4597816907d2 0x1c321f3c5010b6a 0x3e43d08b1b8936 0x18042298c3f013a) (w 0x5fc3e58a0b053a 0x59c34181a50306 0x7f42c886210faa 0x14042da85811632))) (q (q (w 0xb843e54c6d8c06 0x3e43d0849b0e1a 0x114c0548c3f013a 0x1f6c52e88690cfa) (w 0x24473860318da 0xf441f48b2f07ce 0x1dbc4f483c307ca 0xf9e28085b50fb2)) (q (w 0x2c642c081fd1731 0x16d41e083e51692 0xf9c30e861b0a02 0x1c361f3861b1b72) (w 0x740bf8a1703c1 0x16d40b3854d0a4e 0x223b7c3e70a02 0x149c5b1801d0536))))) (q (q (q (q (w 0x6c171829e93d3 0x148432283d5000a 0x5840ea81d113d2 0x16d41e3841d0ede) (w 0x18041f3861d0c36 0x12e464e45218a02 0x81c3b9865d0cbe 0x19fc34f85830412)) (q (w 0x35fc0e887d50af2 0x14042da816113d2 0x29404d87cd1732 0x152c1e8800910c6) (w 0x1c34300852107ca 0x14042da86030c3a 0x3392290c7db07ce 0x14042fc85b5051e))) (q (q (w 0x282c3be8db88e1b 0x14042fb85b51a36 0x1dbc14c8cde8edf 0x29342a6870d02ce) (w 0x2a400483d1003a 0x16d429085f70bf2 0x22fa1e8c3e70a02 0x29140b3859910ee)) (q (w 0x186466a85f9051e 0xf52290c5010b6a 0x17dc638864b0a96 0x14841e880070006) (w 0x194a386c50107ce 0x1dbe2a58b2f05ae 0x1c3430d83c707ca 0x29140b381d7083a)))) (q (q (q (w 0xf9c29083d1051e 0x59a386c5010b6a 0x152c5208bad1afa 0x15e420e83c707ca) (w 0x186c30e829f142e 0x1c00185010b6a 0x1c341f3852107a2 0x14042da870d19ca)) (q (w 0x69c66d43e587ce 0x59c48787c90346 0x1c360fe81dd0092 0x16d42c0841d1691) (w 0x14041f28a890c02 0x1443868b188efb 0x75c0b3854d0a4e 0x187429083d10efa))) (q (q (w 0x14041f383e50bf2 0x2414520470d8b6a 0x68c3868593078e 0x2c640b3854d0a4e) (w 0x18743be805103ae 0xf441f285f91512 0x14042da83e70a42 0x164c2a383c687a3)) (q (w 0x157c1e08ada87cb 0x18741f3c62107ca 0x59c14785f91512 0x7740eb8b19195a) (w 0x14b40d4800300a2 0xf4441985010b6a 0x2a40c5800883af 0x32442fb85f903c2))))))))) (q (q (q (q (q (q (q (q (w 0x62c0f0470d8c3a 0x17e405482930012 0x188c1f3477d8bee 0x15cc0b3870d0efa) (w 0x16d429681a903fa 0x75c1e888330a02 0x8cc062828887cf 0x85c16982cf045e)) (q (w 0x18f43b686cd0dba 0x1f240f082f90662 0x5a40c6818b0f96 0x2c42062c7d90372) (w 0xf1c20c841f0d96 0x3e43d045738a8e 0x15cc3ea8bf5018a 0x178c3e48cad002a))) (q (q (w 0x6e40b488330a5e 0x180c15383e7162e 0x1f643ed867d0586 0x188c52e8c3f05c2) (w 0x1df415b82bd0c42 0x14b40eb81650e1a 0x31628085b507a2 0x12e43da814d0265)) (q (w 0x15ce25b84b10206 0xbcc07b81590f9d 0x20bc31d863d0922 0x2c6c3d085730e32) (w 0x62c42f8009014e 0xb843e580c5041a 0x1f6c2298c3f0cfa 0xaf4161862114ba)))) (q (q (q (w 0x180c31182b70582 0x594386877d0fb2 0x20cc29785010a5a 0x2c5c1fc81d707a2) (w 0x32b2062c5b507ce 0x18cc002864505c2 0x74423985f508c6 0x20cc0d480c502ce)) (q (w 0x16d41e8852d187e 0x22239c1d70a02 0x17d605485738ec6 0x75c2fa84730bf1) (w 0x3140b3865703aa 0x14042da852d0352 0x32b2239c3d11066 0x14b42b980050536))) (q (q (w 0x17d66ce85dc8ae7 0x20d4311c74919b9 0x2243c48239042e 0x157c34183ed07ea) (w 0x18643ec85f50faa 0x17e430084730fb6 0x7440ea87c90ae6 0x3140b381f703f6)) (q (w 0x14bc0dc81d707ce 0x16d429681a902d2 0x3161e888330a02 0x1a5424e87610c29) (w 0x21b4320863d045e 0x44c48387650b8a 0x1e8417c82cf0db2 0x834656801901f2))))) (q (q (q (q (w 0x1f2c341852d02d2 0x10f4044878883af 0x1d242e285c30456 0x62c004804b0d3e) (w 0xac415a81d70f92 0x18842fc8271051e 0x1a0c1f683f5054e 0x1f542af8bf502ce)) (q (w 0x14842c885990fb2 0x6a429785e30cae 0x16041e888330a5a 0x140406285790b06) (w 0x35f414f41d78b6a 0x1f221f3c1650312 0x18cc2fc83e719b6 0x157c1e183ed07ea))) (q (q (w 0xf44419852d0352 0x16b4104820302ca 0x3142bc81d7083a 0x3392239c5b50a02) (w 0x20cc2a583c70c36 0x16d4062841d07a2 0x13c6db449d8a02 0x127414c87cd0ae6)) (q (w 0x2a242fb83e708ea 0x152c1e3861b1396 0x16b433f816508e6 0xf4429688330faa) (w 0x16041fc841d0af2 0x1f6c28085b5018a 0x13c09b43e783ae 0x339c0c580090096)))) (q (q (q (w 0xad43e68a970f6a 0x19f414782930566 0x1f640b389cb1512 0x15142a38ce307ca) (w 0x6a40eb87db07ce 0x10741e888330a5a 0x15e42c1858107f2 0x75e2da8501018a)) (q (w 0xf940b382951511 0x20cc29681a919c6 0x1404062857907a2 0x30f21f2c1d70b6a) (w 0xf9e2da83c30c36 0x2974239c54b078d 0x17dc0b3859907ce 0x14b40d480a9052a))) (q (q (w 0x10742bc83d11066 0x75c28085b5018a 0x18842d641d787ca 0xf1c2a589f702ca) (w 0xf940eb85f91512 0x6a40628579083a 0x14041e888330a5a 0x8441e40c58b6a)) (q (w 0xc4c5df40218046 0x75e18982de8047 0xf4627c88410f01 0x242a1f2c2450449) (w 0x126c3d243e78206 0xfb42af449d8ffe 0x15ce37f867a8a43 0x92c365c30f0775)))))) (q (q (q (q (q (w 0x156c2eb8ca88dff 0xf14228470d87da 0x327c2ed47638786 0xadc16f476d8492) (w 0x20d62dc88ea8efb 0x170a420c21d0cf5 0x16e433d48bf8e92 0x242e0c380d491d7)) (q (w 0xed24f4ccf11175 0xa924fbc245070e 0x285e17182df0142 0x882420c84105bd) (w 0x16a433a4adb8372 0x19ea588c3c50992 0xfbc01a4b178b6e 0x2d260e882249633))) (q (q (w 0x1925ccc1dd0449 0x4e433980470856 0x27ac4444bad8266 0x113c66c4bf58782) (w 0x31b618e8166987b 0x2f1a64ec0c50fad 0x194c48c864d08f2 0x2ffc5fb85f0978f)) (q (w 0x6a41134ce588b6 0x24626bfc1af19e3 0xc945124db78aa6 0x140c0bf81669b73) (w 0x36fe2cb86729b7b 0x59a6e0c9d119b1 0x371612b8dc384ba 0x3f26e3c0130069)))) (q (q (q (w 0x18ac1e34dc9816e 0x1bae10186ea9b97 0x30da5cbc47d172d 0x16dc45c4c378096) (w 0x29d62d88a749173 0x2fca63dc14b18f5 0x16c44f14bf382aa 0x2e163408b8493c7)) (q (w 0x261246dc5b111b5 0x19f437449858cfe 0x25fe33f897e8dd3 0x3142697c5af1a5d) (w 0x59467a4c518cfa 0x36363418d8c99eb 0x31d25ccc5b71731 0x16bc6354c758b5e))) (q (q (w 0x31be6a08c6e98d7 0x31323bdc67f0ef5 0x5846db4c4d8d0e 0x211e34188469b6f) (w 0x29224e9c67d13a5 0x1a0c5844a498cfe 0x247e340891e9613 0x314a5bcc5af16f1)) (q (w 0x19fc3454c538d02 0x27be34289ee8d17 0x35e06b800501b1 0x344206cc67f16b1) (w 0x1a0c5854b59853a 0x33163408cc49617 0x29da653c007194d 0x16d459c4a778d0e))))) (q (q (q (q (w 0x2d7e1e08b5e9673 0x33a2579c68115e5 0x1a1c4184ce98d02 0x34460fe85a89063) (w 0x17e26e6c911177d 0x2d9a6e7ca890c66 0xda448f4dd1830e 0xc7461783b6923f)) (q (w 0x20cc2808a4a9ba7 0x292e27c85129067 0xed26eac9110769 0x59c6ebc3090706) (w 0xc241da4dd991fa 0x59a6eec1671bb7 0x37861878ddf8612 0x16aa6f1c98f14f5))) (q (q (w 0x16cc33d45ab8782 0x379e0bd81669bcb 0x7941124de9844e 0x37b61e685149bd7) (w 0x64a6f7c419080d 0x205a6f8c2a5000a 0x5ec47d4df3879a 0x89c6fac5b30312)) (q (w 0x37e6271867a9bef 0x360a2d5c5ab0ab9 0x29c3004dfb8312 0x149c597855e9bfb) (w 0x37fe0ad87888abf 0x25841dc4e01887a 0x205c298882a9c07 0x381e4e588e69c0b)))) (q (q (q (w 0x782704c05f0115 0x7862bc857700a2 0x2fa2a0cb290a81 0x148c2fc4b298902) (w 0x38360d18a169c17 0xb82707c5450c99 0xeda708c64d056e 0x19343ec4e13990e)) (q (w 0x385e1b186e89c2b 0x16b2420c28f1081 0x209a70cc579083a 0x22b270dc8130a62) (w 0x342c2964e1d8612 0x387e1ff84b69a17 0x38863308c350cc5 0x2a32711c3ff0ad9))) (q (q (w 0x2532546c5d90856 0x21c24a6c2530b66 0x167c2fa4e25839a 0x389e6fc85dc8beb) (w 0x348a714c4dd0cf5 0x27c0874d23857a 0x38b61fa80369c57 0x19a717c8fd02cd)) (q (w 0x9640114e318856 0x38d604f834e9c67 0x240453eca7d069d 0x2afa71bc36f02ca) (w 0x97c4b54e398b22 0x38ee391810e92d7 0x33ea6fcc5af1bf1 0x13ac2f04e3d8532))))))) (q (q (q (q (q (q (w 0x39062cf86729c7f 0x2d846e781830a05 0x25dc5de4e438532 0x7f41a64bbd8b3e) (w 0x391e2988cdc9c8b 0x162a724c15b076d 0x68c5b04e4b8882 0xb5c1a64e4d9782)) (q (w 0x39460e68e4f8442 0x2efa729c28b02cd 0x10f43cc4e55848a 0x209430288209caf) (w 0x396e26087c49cb3 0xdbc48082190769 0x397e56787d89cbb 0xed2730c1c50fad))) (q (q (w 0x43a731c3230496 0x399664b8351009e 0x18f2733c47d1745 0x76c67e4e698a62) (w 0x39ae0c5850499fb 0xeec1b8836f1b85 0x20d42824dc3876e 0xd441bd8e529cdb)) (q (w 0x2e3c2bf4e6f86aa 0x2e3e1fc857f8afa 0x39c612b825d1ca5 0xd52739c2990699) (w 0x39de1708e75813e 0xb8273cc4370115 0x39ee14c8b610032 0x640c08e5305c1)))) (q (q (q (w 0x39fe0e682289cfb 0x89a740cd750011 0x126c5ff4e83830e 0x3a1e1be81669d0b) (w 0x13440874e898572 0x33dc5fe862e9d17 0x3a3615e8bfd9a9a 0x194a4e2c9c50bd9)) (q (w 0x352747c3ed07d6 0xa2c3184e918952 0xa5c73b4e938532 0x3a5604f82e09cef) (w 0x160274bc2970696 0x80c67b4e998b6e 0x80c2bc4e9b97fa 0x8e43c44e9d9c32))) (q (q (w 0x2b2e22d8aca9d3f 0x2462750c17b044d 0x62416f45ab8b56 0xb8c0c18e529d47) (w 0xd0c1da4ea585c2 0x3aa60c18d0a9d4f 0x3aae33e8a050dd1 0x3ab62598ab30cc1)) (q (w 0x216434f871d0ee6 0x3ac66168af49d5f 0x3143e94eb38aa6 0x194a75bc7d71d6b) (w 0x153475cc64d1856 0x6b40964ebb8646 0x3af60ac83bb09de 0x162c62584970c75))))) (q (q (q (q (w 0x5641dd4ebf8cfa 0xb42761c3211d83 0x344c0b34ec584fe 0x36d46364ec79a1e) (w 0xc5c0b34db58c9a 0xd3a765c30d1d93 0x2a042fd4ecd86f2 0x3b3e33c8d709503)) (q (w 0x3b4618a817b05c5 0x59a769c1cd192d 0x174c3264ed5861e 0x2b2e27c8aca9daf) (w 0x3b5e1da8ed70cdd 0x289c76b862702cd 0x59a513c3b504b2 0x2f645134ed7870e))) (q (q (w 0x3b6e30c864c9db3 0x38fa76ec06f0f1d 0x359432686530cce 0x289c76c825f0aa6) (w 0x192c272866c944f 0x29ba6d6c5e11b5a 0xeac6d686450aa2 0x19143374dad944e)) (q (w 0x2b2656485d89c7f 0x19e41d885cf09e5 0xee427485e08b9f 0x191c3398ac90b9e) (w 0x289c6d68e3f0cde 0x36941d884f48b9f 0x192c3128665135a 0x289c2e7859d131e)))) (q (q (q (w 0x22541d684f49593 0x19142a885d11b56 0x173c2ce898f1592 0x16c45b145cf944e) (w 0x252e2d7894a944f 0x289a564c3750cdd 0x6541134a278a8a 0x36b603787989b57)) (q (w 0x1faa136c17304d9 0x19271fc7e50386 0x3b6609c8133008e 0x1ed26f5c0031bd5) (w 0xe0c1db4edf8206 0x32de65b86769dc3 0x3b8e3f881731029 0x1e02772c5b10a4d))) (q (q (w 0xfc6524ee78cfe 0x253c6c64ca5842e 0x76c4b1494f846e 0x2196138886492c7) (w 0xe9a68fc1d51a3d 0x9f416a4ee9846e 0x3bb674e82249dd7 0x222d6c42b0b59)) (q (w 0x641608d871c6a 0xadc15e82df05c2 0x5d622d81749b0f 0x1e2e4be878b100d) (w 0x36ca777c1ab04cd 0x6b41334ef18b0a 0x2aba779c08b010e 0x9441dc4ef585e6)))))) (q (q (q (q (q (w 0x3be614c85fa9def 0x78a77dc4790959 0xee277ec92d0aea 0x10f45604eff84ae) (w 0x302425a4f018cfe 0x824101808a9813 0x2a561b28a949e07 0x1d82782c03f0395)) (q (w 0x3c1410b4f0797b6 0x3c2653f84629e0b 0x3c1e1578f070c25 0x13f2785c5e3142d) (w 0x18446984f0d8e52 0x340bc4f0f8c0a 0x35fc2af400d842e 0xbb434a41798a4e))) (q (q (w 0x7644af42ed85ee 0x171431b865e85ef 0x18f432d85c492bf 0x1a3435b800c9e23) (w 0x3c4e0b985128d6f 0x193a78ac73f0ad1 0x113c2ee4f178952 0x306e60d86769e33)) (q (w 0x89278dca050cbd 0x132c6b94f1d8456 0x27ac78fc4f309de 0x90c66e4f21955a) (w 0x180454484629e47 0x3c9e0b482d49e4b 0x158e33185630969 0x3ab2794ca9b1359)))) (q (q (q (w 0x89a756c8a9118e 0xc743274f2b82fe 0x35cc2794f2d8c3a 0x34be2a48d2e9e5f) (w 0x3cc61fa83ef0bbd 0x3ec07e80af01b5 0x3cd63428ef49e67 0x3dc07980151261)) (q (w 0x89a498c2b9057e 0xb40464dbd9b7a 0x11a623486169e6f 0x13d230bc5511a55) (w 0x12a43128f399ae6 0x3cf633c8dbc9e77 0x3cfe5a2849f09dd 0x35ca23dc47b0271))) (q (q (w 0x3d0627784f10942 0x286a7a1c6190ce1 0xc6c5124f4584fe 0x3d2611b8af29e8f) (w 0x144c28b83dd0a85 0x241421383c68a87 0xc741db4f4b8bba 0x25ce0e189729e9b)) (q (w 0x13c427984cf131d 0x17b423485f09e9f 0x1ad43b084fb08d3 0x33527a8c68d0d2a) (w 0x15346da4f538a02 0x3d5e0dd82169eab 0x19c27acc0a9053d 0x16bc2ee4f5b8c3e))))) (q (q (q (q (w 0x2aaa7afc5911ebb 0x13443394aab889e 0x3d2e23b8f4a9ec3 0x3c5a7b1c89509dd) (w 0x141c2944f65864a 0x80c2be4f679a6e 0x16845b54f6983ee 0x34b27b5c5dd0bbe)) (q (w 0x3db67b58d2d888e 0x2f727b7c1c30675 0x2f7619f833b0126 0x3dc66c182b714ad) (w 0x33fa7b9c2b90cdd 0xaf47b94f759bea 0x3dde27c85f09ee7 0x22bc76d83f11789))) (q (q (w 0x156c1f8864e978b 0x35325c3cb870c4e 0x3de60b286270566 0x2c72521c1b31485) (w 0x5a428a4f7b851e 0x2c16582858e9efb 0x1de27bfc4110b1d 0x189c6a64f81846e)) (q (w 0x3e16298884c9f07 0xc642a584ab0ca5 0x1a5439c85428957 0xacc15c82de9f0f) (w 0x3e2e2aa83c69f13 0x285a4b3c3ff12cd 0x263c2774f8d82f6 0x3e4622588949f1f)))) (q (q (q (w 0x3d3a7a0c1571e81 0x1dd27c9c4cb135a 0xc2c6e44f958b06 0x58c49882dc9f2f) (w 0x2f1c2ed42dd8566 0x15141298a2e9263 0x18143e34bc78626 0x116c3a54f998f86)) (q (w 0x3e6e22d85ee8e97 0x249a5a0c1d91681 0x7f41a84f9d848e 0x2ac40444f9f840e) (w 0x3e860c48d0a9563 0x84c7d1c2270f91 0x4da7d2c22b02d2 0x15f27d3c3510092))) (q (q (w 0x91c112459b8b36 0x3eae1e689409f53 0x3eb610381ff1b31 0x22ea52cca591c1d) (w 0x7dc4de4faf992a 0x6a41714fb1977e 0x3ed623e8e929f67 0x244a7dbcb970c9d)) (q (w 0x3ee634f89138dda 0x1e8e49c8c430f45 0x24e649c89810f4d 0x338a4c0c0cb0f41) (w 0x9347504c4383aa 0x5ec51b82269f77 0x189c18f864e9f7b 0x3f064e681669f7f)))))))) (q (q (q (q (q (q (q (w 0x3a1c45a4fc38c32 0x12e44ac85ee9f8b 0x39161be8e4492b3 0xd327e3c3cd07a1) (w 0xdf45aa4a7d94fa 0x39061be8e4096ab 0x3f263cd82f30f19 0x3f2e1d383a5046a)) (q (w 0x1f4a7e6c2f315a1 0x3f1e3eb87d11f8e 0x23da7e7c2370f9d 0xda44124fd18902) (w 0xc407c4fd38f82 0x1f2c7e687d89fab 0x3f5e1388a1a9f9b 0x194a7ecc183142d))) (q (q (w 0x60c5b04fdb8a8a 0x3f7e0ea8b8c9fbb 0x29f2704c25b1c11 0x1840434fe18526) (w 0x3f9673d80089fc7 0x21a7f3c1d306a1 0x140874fe980be 0x215c7e94feb8006)) (q (w 0x394c7664fed874a 0xdec7f34fef82ce 0xd3c5a188629fcf 0x3fce15b81669fe3) (w 0x3fd600180050229 0x193a7fbc0610261 0x154c3294ff98c4a 0x3ff601a80fc9ff7)))) (q (q (q (w 0x168a7ffc0b90261 0xb8a26ac38d09aa 0xdf45d55001834e 0x235633c88d4a007) (w 0x3bd25f1c3df17c5 0x2277ac685046e 0x2f4a802c8b514f2 0x312c2e44bd38cf2)) (q (w 0xb840688f24a00f 0x3e063438f80a013 0x402e33c85011d51 0x149a806ce930c9d) (w 0x403e33c81b3034a 0x600086a30211 0x1f42084c67918ed 0x15c470346a38a56))) (q (q (w 0x33da63bc66f0ce2 0xc9c7fd4cbb9976 0x404630e864e9ff7 0x9c45f25013863e) (w 0x40560b98dec97cb 0x194a80bc293069d 0xddc0b3501992f2 0x1bc3ce501b86f6)) (q (w 0x407e1e687f6a03b 0x22a810c1c31c45 0x116c2f8502380c2 0x2372813c27f204b) (w 0x81c48c48dd834e 0x81409850298bb6 0x32fc65c502b8722 0x2a443a4cbf84fe))))) (q (q (q (q (w 0x17e243ac5f70bf2 0x402a816c5f71eb2 0x1874707500b941e 0x40c60838690a05f) (w 0x19ba819c06f0289 0x6e42c1834d0be6 0x13dc283856d0ace 0x400680080faa06b)) (q (w 0x4148185037862a 0x40e630e864ca063 0x1be268ac1691a29 0x167453a503b88ae) (w 0x40fe10385daa07b 0x3362820c1af1251 0x5cc525504384ba 0x411e1318cd8a08b))) (q (q (w 0x1e4a824c3871779 0x68c293504b80de 0x19e419083bb035e 0x5941c18d4ca09b) (w 0x414600c80f4a09f 0x17e274fce9f0fa9 0x415615990538582 0x415e3fd81c31031)) (q (w 0x31e282cc36f18f1 0x5941344c798706 0x554592505b82c6 0x29e40688008a0bb) (w 0x18846a6505f85c2 0xdc477f506182ca 0xd3c45a810ea0c7 0x419e12c83b4a0cb)))) (q (q (q (w 0x60c2a68edb142d 0x41ae1e68810a0d3 0x2fa836c30d181d 0x95c0b3506f8136) (w 0x9740a78d64a0e3 0x6bc5b08eb0a0e7 0x41d618781630346 0x2fa83bc30f110d)) (q (w 0x41e6097813508fe 0x1efc0b383851641 0x41ee0a789be9643 0x782824c1652091) (w 0x2eaa83ec5af0b22 0x32141db4bab86e2 0x31f2642d07b029e 0x82466d4c7d829e))) (q (q (w 0x20944e9882099b7 0x3e6441b87bca0f7 0x20040e1881e9f33 0x3f660b18fd8a0ff) (w 0x208a71bc28b1c6d 0x58c759507ba0f6 0xe1c8334eb3861e 0x309e6138d4ca0cf)) (q (w 0x28ca5e8c38717a1 0x68c1da50818a62 0xa92841c2df145e 0x25dc5e85085856e) (w 0x3f924bbc3870b32 0x273c0b38a7f061e 0x16ec5d585751ef6 0x39cc14c834f009a)))))) (q (q (q (q (q (w 0xfe456a457586ea 0xb8c0d18e5294ff 0x246256acd9305c2 0x2eae0b0825f0a92) (w 0x59a843cedf0679 0x9a2844cc7b070a 0x302c33b508b8406 0x344146508d8386)) (q (w 0x401e80385c6851b 0x28ba847ca57142d 0x38341dd50918566 0x285a84acae72127) (w 0x59a6f8ca2f1be2 0x333a84bca2f051e 0x426641088191cb2 0x333269ec5851a79))) (q (q (w 0x205c409880f0c0a 0x16145064ccd9022 0x38dc2918dcea137 0x28fc14c8b610cf6) (w 0x427612b808a9c6f 0x24ea4ffc15513fd 0x108c781493b82c2 0xd22d3c5a70b4a)) (q (w 0xee2781c0fb2002 0xda800c259207e 0xde042808b07de 0x38b2470c38511c1) (w 0x8247184e2d836a 0x16b610485ac9c63 0x27f23c5c20d0f15 0x4347f349fd8b62)))) (q (q (q (w 0x3c8e3438f229fcf 0x3a0a7dec6791f79 0x173c824503f8cf2 0x25de0b28976a093) (w 0x20ca708c30d1c21 0x28471a48338b6a 0x3aee0b18eba9c6b 0x215a75ec3211d79)) (q (w 0x24b476348578d0e 0x23062dc88c09d8f 0x362a5e3c553178d 0x19e41134d8b8d06) (w 0x3ace2e78eb2a13f 0x2ef2533c4c914cd 0xa745404bbd82ca 0xb7615c82dc9503))) (q (q (w 0x3c8230bc3c30c2d 0xc5c8344f218292 0x42860aa8dc2a0d3 0x3ac24a7c687129d) (w 0x58c7214eb18626 0x40d62b090349c87 0x2d42803c67d200d 0x187c5334b518d0e)) (q (w 0xfae1f58b9094cf 0x39725c8c16320d1 0x19fc5604e5d8612 0x3db612d8f6c9583) (w 0x2042834c90102cd 0x264284cc8232132 0x39663d688231cb2 0x3832851c1fd02cd))))) (q (q (q (q (w 0x7dc0f14e0da0b6 0x1b2e12e86caa14b 0x1efa770c3091dc1 0x429e4b98a1b0206) (w 0x130c31d8c4b0cbd 0x3aac17f882f1152 0xd8c4e9877f1406 0xc1c72550a98c0a)) (q (w 0x17142e486110c1e 0x30c2725c63b0c82 0xbfc32f84c50986 0x1f6c3da85851616) (w 0x335c29d87d30f42 0x71441c863b0342 0xbfe34f87650ee6 0x335c4238a3f0fa1))) (q (q (w 0x1f646d682ff038a 0x2c2e24d87a085ff 0x3f1a17fc7d905fe 0x17b413882df02d2) (w 0x1dfc3ab87d111ea 0x28c441c82e71516 0x2c2c6d682ff038a 0x3f1e1e687d09863)) (q (w 0x1eca855c15b19b1 0x12e450850ad8936 0x1f3474f908c9423 0x9c41a5508d8fa6) (w 0x10dc3b3434b81fe 0x29ac25647678c82 0x26cc2288a6b89e6 0x35ae6b589d29367)))) (q (q (q (w 0x1e7a857c4070afd 0x181424d849d111e 0x42c626087b8911f 0x42ce7738907200d) (w 0x1ffc4eac45b13a9 0x126c41c50b59cb6 0x1f1485a882aa16f 0x17841f88a6aa16b)) (q (w 0x35ac75550b989e6 0x28cc4e98e049ad7 0x132c23d84eea177 0x42f68388cd888f7) (w 0xedc184830f0772 0x13043da50bfa156 0x1b2c0b350c19d56 0xdc41b9836f05fe))) (q (q (w 0x336285fd0ab217e 0x428685f83112142 0xd842798437200d 0x35ac248849d0926) (w 0x1f643eb87db13a6 0xee4173822b1cb2 0x1d2485090ab076e 0x42521b0c69f0eca)) (q (w 0xe041c28ed5041a 0xd8485590a105fe 0x441ee89d885ff 0x300450d84b70122) (w 0x119c76f845b17fe 0x12e485884ef095a 0x223c75586050c76 0x1a7c3b28d630fb6))))))) (q (q (q (q (q (q (w 0x280c463877f0da6 0x42d2008cc8706ae 0x1b2c3eb8011190e 0x4284855836105fe) (w 0x8347068ae68023 0x4485583110776 0x27444f542ffa142 0xd8675584b909de)) (q (w 0x1f1c7a084b91871 0xd5c22d83611002 0xd8650188c72112 0x1b2c1b08f212169) (w 0x42ac18883b705fe 0x463eb90a10022 0x377a17fc9eb09e5 0xd861db83b904b2))) (q (q (w 0x321c61847c7a0ee 0x223e00890ab20ee 0x1f1c3ec801104c6 0x1f62618d0ab0022) (w 0x81c85c844f111e 0x30c44d083bb1daa 0x1f1e00890ab0f8e 0x13bc447c4a11689)) (q (w 0x1f5c75584b9168b 0xc441db83570fb6 0x1f6485580110f8e 0xdbc83a81668023) (w 0x6bc75847c783fe 0x32141c94c3182c6 0x35cc59589d0990b 0x237c3268e2d1bc6)))) (q (q (q (w 0x634189864f093e 0xacc1608f89145e 0x7fc1068ae7190a 0xeec6188be10f8e) (w 0x2cae00890ab0626 0xacc1608bc70c99 0x15146f84bc78626 0x30c45958bc71d62)) (q (w 0xc4c5f083bb0f8e 0x46855820d0022 0xedc1ba8ee12125 0xe1c0b380112156) (w 0x42ac0088ee1076e 0x13bc4ab86709657 0x59c4bb8c26990b 0xee464284c90c5e))) (q (q (w 0x447708b2b061e 0x2cac1878bd92156 0x238c0b34b2b8022 0x38367708d6ba0ee) (w 0x2cae85580111656 0x285c83ac1a302cd 0x2f841dd8375070e 0x447708b2b0626)) (q (w 0x42ac4dd4011a156 0x39cc0fb8de09377 0x3420686bc9657 0x16140e189850ad6) (w 0x14ec21f883c801b 0x2b04308860f0a7a 0x1e3c3fc89911c96 0x1ffc40087fb093a))))) (q (q (q (q (w 0x1a7c3b287490f4a 0x14ec307800c881b 0x20e4702853d0a62 0x1cf434f87491466) (w 0x363c0889f1406 0x13cc3d984371581 0x3600684910936 0x20542c2899b1de1)) (q (w 0x70c65b800d1056 0x280c39e869f0e92 0x1af624d9080801b 0x3440e87ab101e) (w 0x21b44358d30801b 0x4074436c5851de2 0x1cf434f87730e92 0x266e3ec85091406))) (q (q (w 0x57c803843f0df5 0x1844307853d0a76 0x1eac24d89911466 0x266c40e881f0f2a) (w 0x1d943a482c7001a 0x10362068cd70d3e 0x183c3c9843d200d 0x28cc41c85310c22)) (q (w 0x1ea221fc69f0e92 0x38124cdc7871c8e 0x266c24d8a33087e 0x10fe3ec869f0e92) (w 0x95c2068a3f19ae 0x8ac2f18ddf03d2 0xedc17383111656 0x444dd90ab0772)))) (q (q (q (w 0x26ee85589bb06c2 0x2062595ce371c99 0x4232698c7fb12e6 0x2cac1ab90ab0d96) (w 0x83400889bb0756 0x28bc705867a9c6f 0x59c14782c11f12 0x26ec1d58e0b83fe)) (q (w 0x38de71b820d0022 0xf644e084b91c41 0x100c02e80529c43 0x3af450789eb0012) (w 0x26cc71087d880a7 0x1dcc60581b900a6 0x286c34f867701fe 0x9c485586cb032e))) (q (q (w 0xd5c80e80110536 0x28e40ff81630726 0x42ac3658edd0346 0x26ec1d58b2b1c6e) (w 0x335c115820d0022 0x28fc84b90ab0d96 0x8341d581ff1c6e 0x3782029c9bb0022)) (q (w 0xeec3e6805d86e2 0x2cae4dd90ab00a6 0x18443078e792165 0x1d2443687ab1322) (w 0x1cf434f87730eca 0x1f6400685091406 0xb9c2f182c7081a 0x377c3ed820503d2)))))) (q (q (q (q (q (w 0x4402e8b2b061e 0x26ec02983bb0622 0x21b2006c7d52156 0x1d243c387950d7a) (w 0x280c39e869f0ee6 0xcfc4358c4e881b 0x1af62c289730386 0x1bec3cac4c51891)) (q (w 0x28cc0af853b1896 0x264424d86110c1e 0x103435e8b210f56 0x1b8434f87730eca) (w 0xaac627440d9406 0x1ecc4c88973067e 0x1f64206881f20fe 0xb1c11c8233045e))) (q (q (w 0xb9c4d083570bc6 0x1a7c3b28311061e 0xeec02e8a030dc2 0xaae00889bb2156) (w 0x24c519819f050d 0xcfc0f4849b0c22 0x34c40b387ad1322 0xaac411882520ae)) (q (w 0x280c3b286e1001a 0x178c1638b2b0d3e 0xc3c17389a106ae 0x14c1dd805d0622) (w 0x3600889bb2156 0x13ca049c1030ef5 0x13dc21b8a5d18c6 0x122451a85c908a6)))) (q (q (q (w 0x1dac384872d120e 0x14c41e686410eca 0xaae3ff849d0fee 0x14ec3d48c351321) (w 0x171c2e4853d0a62 0x241c3b2808b086e 0x1d9a206cee70d3e 0x1ecc702808b0936)) (q (w 0x9dc4ec440d881a 0x14cc039858b10ce 0x1b842e484350a6a 0x241c44285c708ce) (w 0xf3421b8d731406 0x1f1440a808b1dce 0xaac21f840d1056 0xb9c6ef8385040a))) (q (q (w 0xeec02e8311061e 0x28fc4dd90ab00a6 0x20ea13bc011001a 0x1fdc29883cd0426) (w 0x26ca155c7ff093a 0x131437d440d9c42 0x21ac624843f82be 0x14c429d85bf0f7a)) (q (w 0x125c308858a8a67 0x14cc320863d0b86 0x22c21b8d7308ce 0x268476a8385040a) (w 0x3b9c48383bb05ce 0x103434f87730eca 0xc441ab869f0ee6 0x126c519440d8776))))) (q (q (q (q (w 0xb9c20687b31c0a 0xaac3ec83bb0622 0xb9c13b8233045e 0x14c1dd805d0622) (w 0x3451f89bb2156 0x1a2420083e68467 0x20f406380c9098a 0x1844307848d0d1a)) (q (w 0x20e436985390a6e 0xf343bf87c11466 0x20440f483850936 0x20943fd81670f5a) (w 0x3451f82331046 0xb9c187831100ba 0x42ac02989a10776 0x382c1dd400d9376))) (q (q (w 0x3485590771376 0x13ba029c20d0022 0x8ce2818c631396 0x26b213bc44f1db9) (w 0x377c10390b90466 0x42ac83b80111462 0x14c1d58311001a 0x126c3d540539376)) (q (w 0x3454580528467 0x14e10685ba801b 0xedc1ba86cb1db9 0x429c00690ab061e) (w 0x68c51c82710712 0xc3c1db83570776 0xee2155d0ab001a 0x3b841ba8e731252)))) (q (q (q (w 0xaac77090bc881b 0x3b5c00690ab0772 0x348558ee10556 0x13164cd87ac8557) (w 0x1f441e682150a2d 0x1dfc33b872f1816 0x27044d388e709ee 0x3b741ab89b30786)) (q (w 0x14de5a787d08a67 0x124429cc77f0da6 0xb8c06185331d7a 0xedc1dd822b0346) (w 0x15d4855830f0d96 0x441558a3f0cf6 0x1312008c20d001a 0x1d243b287d91322))) (q (q (w 0x9a45e886030d3e 0xc44838822b041a 0x3b841db83b905ce 0x341558a3f2156) (w 0x3b840088ed70022 0x3b846b590ab001a 0x1f22006d0ab001a 0xd0c11040118496)) (q (w 0xe4c3e4817b05be 0xed40b0816302a6 0x46187800d0022 0x20da155c5b90f91) (w 0x22da262cd8b0e9a 0x22299c17b0b6e 0x242c1704575852e 0x1af66c28e9705be)))))))))) (q (q (q (q (q (q (w 0x1c262c286050989 0x157a35ece530d79 0x41a23a6c1890b72 0x42ec70d476783b6) (w 0x126c3d4476b9466 0x1ebc30287b28ef7 0x1dec298863d0936 0x1af241dce590ed6)) (q (w 0x377a35ec3b51caa 0x1f2435e83b11ca2 0x1af60ac8011001a 0x1fec3fb849b0e11) (w 0x1fe43d288010ffa 0x362c2c287da8e13 0x205c1b18ccc907b 0x20f469e881e90d7))) (q (q (w 0x3e644358d8b108e 0x362c2c290ac907b 0x1f5441e82330ef6 0x1a7c3a487650ee6) (w 0x1d9441d47098e12 0x8ac1da82e70d3e 0x54c35e87d90e12 0x188c69f46bd82b2)) (q (w 0x1f4429888470d3e 0x385c3d946238faa 0x1c2624d879f0f5e 0x1af40068b170f91) (w 0x141c3a687c88d7b 0x4400686bd147e 0x20ee73088468d7b 0x205c40990a90f51)))) (q (q (q (w 0x1a7c3b28f991076 0x1f643ea87cd1616 0x23043e4483b992a 0x54c0ac883b107b) (w 0x3400886bd075e 0x1af664f81668023 0x94c2d9830911f6 0x444b587c91176)) (q (w 0x230c3e4486b801a 0x44006886b0b62 0x16cc47e8c9490d7 0x21ac008800d0f92) (w 0x16ae2d588fa90db 0xebc47d82071462 0x24f400687c90b66 0x4443583ad10da))) (q (q (w 0xe041c28e2e90db 0x1f2454585b310da 0x46008886b001a 0x1e7a435cf310069) (w 0x21b624e849b06c6 0x59c4728309076d 0x1f22461c2450496 0x38741db48e5801a)) (q (w 0x44472824b192a 0xee402e83ba9217 0x20ea02ec0111216 0x230c70e83b70496) (w 0x20ee008800d0f92 0x20ec485c3811159 0x343e48e1d076e 0x2c6407e483b8022))))) (q (q (q (q (w 0x1244311493d89e6 0xafc16e80d3127a 0x944125822b0726 0x422418883b7048a) (w 0x1743e488c30496 0x20ec18883b7001a 0x15e216ec7d90022 0x1dac83d46238b6e)) (q (w 0x2814384849c8ed7 0x1dac24884ef0972 0x127485a8826893b 0x268402e8ed5070a) (w 0xeec18882e70772 0x1f24475801105ba 0x26840b3405d801a 0x41dc3e4825305bb))) (q (q (w 0x81c0fc8f74893b 0x127412c83b90f92 0x46006801100ba 0x38f46e78e5d16c1) (w 0x19ec14c87c9125a 0x1c26420816680bb 0x1f24122824b0762 0x25fa3b5c00d0022)) (q (w 0x12444368a2d1422 0x14c411990ad104f 0x1f543ec883ba102 0x54c34f87730fa2) (w 0x2c5c1da82e70622 0x1dac006805d0f92 0x110437d48418022 0x392c11f815f0826)))) (q (q (q (w 0x1f4c3c4897f145a 0x1dcc3b28749060e 0x1ec6c544418d3e 0x1e1c3d58585145a) (w 0x1a7c3a4860f0882 0x420442382af0a62 0x1ec413823280f7 0x1f543ed87d90a62)) (q (w 0x1dcc0a9815b0fa2 0x1743e48b170d3e 0x21041ab8011001a 0x1f243b588c102b2) (w 0x230c460407b801a 0x110654f81668467 0xeec12582450e11 0x4400687c900f6))) (q (q (w 0x31240f4843e8e13 0x1fdc3de8c3502ce 0x14f429d86110c1e 0xc3c320863f2102) (w 0x1d9438482e70612 0x3402e869f0ee6 0x396c624443f8022 0x1ffc40e87c50b0a)) (q (w 0xb9c41d877a8ed7 0x2c5c3b58709087e 0x1743e4869f0ee6 0x20ea21fc011001a) (w 0x20ac40b870905ce 0x1a7c3b98b17087e 0x44006805d0f92 0xeec48583b6887f)))))) (q (q (q (q (q (w 0xc3c70e84408ed7 0x10fc220c76b0612 0x10fe03d800d0f92 0x7a453885870f29) (w 0x59c32086110c1e 0xb9c184830f1322 0x1dcc3b287c10e12 0x1fec40888250d3e)) (q (w 0x1743e48b171032 0x1eb424d8011001a 0x228a008c43f1046 0x1104008405d870a) (w 0x4603d800d0f92 0xc441dd8573076d 0x1f2403d82330022 0x33c42d54011801a))) (q (q (w 0x328203dc5b31232 0x94c2d9807b193e 0x44518800d0f92 0x1e4a006c0111516) (w 0x2d22008c8110472 0x3e3203dc5b7048a 0x42ac3e4423382c6 0x11061878fd8887f)) (q (w 0x1f4c3da84c10125 0x320a049c7d50f9a 0x130470b45738612 0x58c187893a8b0f) (w 0x3a6c10d89008c1f 0x428c727421b86ea 0x364c6ed830f19ee 0x1d9c12585328c83)))) (q (q (q (w 0x86c320470992ee 0x239438483750cf6 0x34746ee421b801a 0x59a320c96b04a6) (w 0x2c7410f81cd1472 0x19ec14c8e730a06 0x2394320821b162e 0x28ba10dc00d06ea)) (q (w 0x4f43c4421f958a 0x41c4320c7a10f6a 0xebc5da8d8a8e13 0x1df46a647678456) (w 0xe0c1da867b043a 0x8764fb823302ce 0x1e1e50a88d90915 0x86c472821d0019))) (q (q (w 0x1f6484087d08437 0x1f64585821d8faa 0x86e10d82e70622 0x180c33985830989) (w 0xed447e8bd68623 0x20dc17386030ece 0x241c10e87d90fa2 0x25dc3bf8781105e)) (q (w 0x86c47287d50b6e 0x2c2c3ec421b801a 0x86e0ac821b043b 0x211c1e686031699) (w 0x216450a87d90fa2 0x86c58b85030faa 0x86e0ac821d11ca 0x59a262c24b0775))))) (w 0x229477087678dfe 0xf2b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,9298276027915946090624),(8,8855473062466562695215),(16,25390246351217788077613065),(17,9187347846252058771629),(27,53198934889711963091337350),(41,1080995317913796655),(46,869290946961080477),(61,129205569708205),(73,8855491099958440861743),(75,534854176828936409132123234440),(98,16309379303),(107,12215058583),(108,1657393389933232205),(132,1058470172212674698),(136,12483526811),(137,3383607),(147,121508115734677),(150,66801121396443998319747208),(175,222104838832168),(182,31131758528153741401669642),(186,1666395641519497271),(188,74962256325246109491781798),(190,788223404620783751),(222,32340684347767820887670790),(226,138555109056627),(228,32038452888361113923944458),(235,1121502422369714342),(240,71939794188743396533059756),(269,614090803521227673239272300672),(270,16644243545),(271,8486331036855090684078),(281,8929061902373466005673),(309,1080969475564880016),(310,31435871654542306642878486),(315,1085482421644116015),(321,14352084835742194417670),(323,34456378341592113233592338),(324,34456525915544702910005266),(326,828762948898070675),(341,16040910894),(357,1378133375638200343),(366,869291496649851040),(374,1842038771873669164),(379,8781492450084345192587),(383,999913480177057945),(392,5132056286840979053167358778212400),(412,7505387856700126030729720984199195),(421,846779545691775003),(432,8892199941622461694112),(479,220457719136328),(488,4722884455657577693222),(498,1071962825931727018),(499,576511334804840477),(501,1135044011537080521),(518,76473524077542662844252320),(519,1630361895557636173),(526,1071985919098724522),(543,12953436321),(544,8929264569304701395113),(564,921139219441970303187357696050),(567,14564352151),(569,1121524415823773900),(573,8191313738812502548620),(590,8892199938872944361518),(593,136903761952921),(597,1121523314298642585),(610,869295894897696928),(618,139101979648157),(656,1117024664621293736),(665,8670811988390934077609),(667,188031924109334),(668,126452427849750),(672,36271648864101102147436584),(673,891425031574052344718489354278),(687,74962256325246109491724454),(689,7708172342585058639872488351555610),(697,869295345544462493),(698,842273747645841542),(701,71939757254717906410414250),(703,1090000867967975594),(707,14020088512500852023325),(709,37783101318056363772248104),(717,8781708637711677890730),(721,1139531665762648237),(723,9298240007368015610001),(725,5111781311226268831380319266767016),(726,138554573168781),(741,139104932995244),(743,139104932995265),(762,1139543212849234093),(775,76171218835662160956563612),(779,1121528814339956912),(785,1062978719843737770),(800,85772108693537),(808,1121530463204868153),(827,3539072),(836,213856219643910),(837,616559428347343398083389521968),(838,213308745809960),(839,869296444989079705),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,1896072624640409638),(844,3023169),(845,2810167),(846,3547451),(847,3383424),(848,3514649),(849,1071984267951915110),(853,3318049),(854,3350817),(855,216057524879400),(856,1121502422705299632),(857,220455571390504),(858,3187043),(859,6125540256393235927987932551790632),(860,1004405532986228875),(861,164380478373928),(862,8781717631165292470440),(863,218258695880776),(864,7674696811761380884625),(865,164378196393990),(866,1445681871819456550),(868,2941231),(869,869295344739156113),(870,3547439),(871,3186995),(872,71938023085116998112633005),(873,3449175),(874,34760011780573319361937430),(875,3449143),(878,3547447),(879,3383611),(880,3416379),(883,2842939),(884,14020088512500852293692),(885,130307833077937),(887,11843386224801097416733),(890,3547457),(891,576527276448301081),(892,3099395317538511470598),(893,222656742391880),(894,11806479192865622130736),(895,869295345141883040),(896,224306009833544),(897,2842959),(898,2744448),(899,3514703),(900,58337312421501896609693729),(902,8597218681173656813736),(904,23019364465),(906,3383643),(907,9298280542513307254996),(910,3514715),(913,8929296118144344219787),(914,1139543212916678865),(915,1544791853705740358),(918,3383655),(919,3449191),(920,2941056),(925,3383659),(926,3416427),(927,3481963),(931,222659225526348),(933,1666400589724934194),(934,74962256293718160435437736),(935,576522881958805552),(936,70374918864922),(938,3416435),(939,3449203),(945,131955691233424),(947,7121267470151487684768),(948,7084252354570109820987),(949,869295894897623197),(950,1085498367650685101),(951,616566079173800141666003640499),(952,103915929821352),(954,576529479028670524),(955,1139516820946133145),(956,576496490458251296),(957,1035911485299933273),(958,1103483076057931942),(959,3440768),(960,3473536),(961,28723617905),(962,70375925669968),(963,235861485223958),(965,1080969473349263407),(970,1139516820879171744),(977,1116992773347090489),(995,76171513983568989845381297),(1006,14832836817),(1009,1080959577744744497),(1046,562985690770702365),(1047,3449209),(1048,299615645461891771489036132384),(1049,1094503917638443208),(1050,127005875364010),(1051,13872496542763753201752),(1052,576527280542253112),(1054,127005875372078),(1055,3481959),(1057,100617260703894),(1058,3088512),(1059,544999334170386520),(1060,74962256325246109491986630),(1061,134702725243050),(1062,576522881690370096),(1063,37480722275684918531293224),(1064,129205167055014),(1065,11142297321521979711530),(1066,828762948495417479),(1067,11806425149669892284448),(1068,3506304),(1069,2547840),(1070,8855139778499468304443),(1071,129204092354606),(1072,911162559004888571988586995760),(1073,1094477525801844870),(1074,11437787536558037327910),(1075,1414199006430904349),(1076,1135043461982617785),(1077,72846562074686396581355654),(1079,109962371203209),(1080,132502896615594),(1081,132506923163821),(1082,9003105606937009922230),(1083,139104596893867),(1084,1139543212648366288),(1085,1139547611231568050),(1086,869296444452176025),(1087,1121502420356202632),(1088,1121530463808848073),(1089,7969714099905478328377),(1090,3481935),(1091,1085473625417785504),(1092,1085489570484134048),(1093,316950433268979299539568820253),(1094,102814874558598),(1095,8892330563606123118745),(1096,76169447916704787734986908),(1097,1004422026868785336),(1098,16980353224),(1099,9298240007366338158752),(1100,1139531664957218976),(1101,106115288629401),(1102,8781690611216795689130),(1103,3481903),(1104,1071953480082890891),(1106,1139516820342284448),(1107,1040432131183337622),(1108,3416445),(1109,9187573042176412975271),(1110,106114953126063),(1111,1139547611231617208),(1112,869297544769192109),(1113,1139516821147631770),(1114,103366643826827),(1115,8781708627814328426662),(1116,1062978718233223343),(1117,1085473625686343855),(1118,1139547611231699122),(1119,15200693639618629533776),(1120,127005875372207),(1122,139104395960529),(1123,3416411),(1124,2842967),(1125,16912490617),(1126,121510061637744),(1127,16644055105),(1128,16644571265),(1129,9335174030110299455672),(1130,9335137991416534663313),(1131,1139547611231748312),(1133,1085494517078286505),(1134,126455515504777),(1135,136902151168153),(1136,1085473624679514269),(1137,1139543209829310624),(1138,9150584965792368279680),(1139,134156727894228),(1140,1044962120432017583),(1141,15503966383),(1142,133056342835283),(1143,1134992872366907451),(1144,13208413754460270542886),(1145,128650578813027),(1146,133056611278947),(1147,116560246309013),(1148,1071959527463968907),(1149,74962293218737005958398120),(1150,1071962826468614313),(1151,70376462540888),(1153,842274297670213779),(1154,1085498366644265136),(1155,3481969),(1156,15680308985534809243696),(1158,1071985917487980717),(1159,1135039063399211180),(1160,1116994424628682904),(1161,124524082079554439898988561),(1162,130853629116465),(1163,6494024117452704669832),(1164,76171219038350535755694252),(1165,623994626362167563072124059817),(1166,1116998273120780461),(1167,37783211921949165929889821),(1168,1670866251771428886),(1169,103366643761203),(1170,102816753819802),(1171,1071959527463968941),(1172,98967926169768),(1173,15200693613227128848416),(1174,16040878255),(1175,1918659564040838266886),(1176,623997044324505297010300420268),(1177,15200693613227128782880),(1178,8781704123664878059658),(1179,1071953480082595975),(1180,1116998270905163831),(1182,4503229777724428647336817605083270),(1183,83571004350519),(1184,13208332681418425950255),(1185,3121467),(1186,7084382990303103352984),(1187,1071985919098314891),(1188,113643749955255696299065369),(1189,1139543212648317098),(1190,1085496715766096047),(1191,299615645646426766220542205984),(1192,139102985822269),(1193,1139544862318485724),(1194,105561236906039),(1195,1117027414004408500),(1196,111834973213594453799485490),(1197,32644945066126123295170586),(1198,139104060407989),(1199,63145794043468081231188187460934246448),(1200,130854568714413),(1201,1071985916481233065),(1202,11585073225236054728730),(1203,1630362445917151279),(1204,139104597278829),(1205,1085473625686335657),(1206,70375925579858),(1207,1071952929924366481),(1208,139102985756733),(1209,4722848401019082522671),(1210,1085497268072218825),(1211,9335169527061300125869),(1212,1612416766616289350),(1213,1139544860908855483),(1214,1080943079768596527),(1215,14020088508102268911676),(1216,10200997911),(1217,105562780467247),(1218,13577366650333239574576),(1219,121510599164104),(1220,8855301946026721869968),(1221,74962293218737005958660296),(1222,134704738697416),(1223,16711885004),(1224,13872528070710124806169),(1225,9187577558973267247304),(1226,1121515066820534441),(1227,136903694622889),(1228,1914089222441615402),(1230,69519986937908557633470598),(1231,8486326530506415587462),(1232,106115020226720),(1233,17833685210871661313736710),(1234,1135043461982617789),(1236,8154415755863763951803),(1237,74960522106096258303393944),(1238,16174973137),(1239,1094477526070509718),(1240,122060287877280),(1242,100617260679225),(1243,1076481271449346208),(1244,1094477526070542490),(1246,869297544030929050),(1247,106115221528736),(1248,122060556279968),(1249,139104060383445),(1250,111834567592453638510764082),(1251,954875282531164297),(1252,14564253830),(1253,133605831188693),(1254,136905573990569),(1255,1094498968359362743),(1256,999920077314203793),(1257,563016481593032760),(1258,576523980396519453),(1259,8892402621749313249456),(1260,378343605217148934),(1261,1071983718934585510),(1262,11806479192865420607517),(1263,1080985970856861853),(1264,1135037413930541228),(1265,1085497268072095913),(1266,13356005721448725102666),(1267,9187564047074940551344),(1268,72846562151256388755906728),(1269,14564294809),(1270,1085498366039498801),(1271,62480206769723252257225476491819876377),(1272,76171514199766513923891408),(1273,8523206506205483950226),(1274,1099011914909311159),(1275,1139516820946280621),(1276,576491542320398358),(1277,576517933821083718),(1278,1085494518957400233),(1279,869295894494912657),(1280,1035925232752582790),(1281,3408000),(1282,3121280),(1283,70374650331158),(1284,70375657111574),(1285,71939757254709658328088714),(1286,576529479565672540),(1287,100616656593031),(1289,9187577559523492823249),(1290,3514711),(1291,8929061902373466046630),(1292,999917878491947153),(1293,576493741612089370),(1294,576493191252230170),(1295,1121530462130856089),(1296,190222693007386),(1297,106113609965617),(1298,106115490054297),(1299,75264524642109965081100456),(1300,109413756493959),(1301,1121523865061089449),(1302,563012083009781840),(1303,8486331036855090659496),(1304,16175161566),(1305,576527279736946744),(1306,13208413754460270772294),(1307,824256049930616982),(1308,869295345343209638),(1309,950360688727310483),(1310,1071985919098437707),(1311,15772475614),(1312,9187550532427432263849),(1313,8781690634856899731625),(1314,9187550532427431993513),(1315,1121529913046130869),(1316,37783212016548400826384464),(1317,13208386729564038815782),(1318,1071984270166999240),(1319,134702725243034),(1320,1121530463808970968),(1321,1139547611231781084),(1322,1080992019110232231),(1323,623997044361407791257462669479),(1324,7707932216373502736753025411153980),(1325,1121529911972389045),(1326,9298276039463033012434),(1327,1121530461929537689),(1328,74962293209729256948105416),(1329,73752592536779443454320793),(1330,1071986469458690252),(1331,9335147007963584700620),(1332,139104530301141),(1333,9150584974039846224024),(1334,869297544366366874),(1335,139104597409992),(1337,851278747542053002),(1338,1121528814205984976),(1339,96718234826095207838384153),(1340,101167352135815),(1341,1121530462130938039),(1342,8633923006042299809964),(1343,1071985919097937995),(1344,9003105611335123452051),(1345,2629760),(1346,1085473625149415596),(1347,626472622171621152804904214728),(1348,133605831123122),(1349,16175128798),(1350,76171219038350535755956365),(1351,2973824),(1352,9335151511563212128460),(1353,66497229585940075653529739),(1354,1842040971433844776),(1355,4722929492201660964893),(1356,74962256325246109491986503),(1357,1121529914053157077),(1358,378344154905853962),(1360,299615645535660739432410349608),(1361,990910679237238929),(1362,1094478076094881962),(1363,1040432681274515591),(1364,195164521971718),(1365,1085489570752209041),(1366,122059549286545),(1367,576496490189815840),(1368,6490886100053603915788347133886496),(1369,133602609111123),(1370,134156726722611),(1371,264944558653512676857186967592),(1372,936836693155217457),(1373,4722929494952654897212),(1374,8597223194669492920498),(1375,1139540462862344379),(1376,563012083009585200),(1377,188030649040918),(1379,106113609998385),(1380,1139544861982597307),(1381,517972787999858780),(1382,1121502422503948460),(1383,136902151184556),(1384,576496490458316832),(1385,940939013525417482116043071517),(1386,76471679376112044857458838),(1387,1139544860908806301),(1388,76171182144862937690120394),(1389,96768768655403),(1390,378343605150040070),(1391,33853797224871843798024232),(1392,3911169165215450349574),(1393,517973337956999256),(1394,65288746488181016082055303),(1395,72542670448848202592682128),(1396,106115221422141),(1397,1085473625619144864),(1398,76473745650166570851860680),(1399,940909693458982192140555878460),(1400,940909693458729988909940834361),(1401,562985691509030944),(1402,1121523865061171383),(1403,1139543212648267957),(1404,9335169527061367455956),(1405,103366642786331),(1406,3039579),(1407,544757697290793403921059741836),(1408,8781713157805590683853),(1409,139103053611165),(1410,37480832969660159670714408),(1411,9335169527061367455961),(1412,113652604392412726822567977),(1414,1666456664482406450),(1415,1085473625686147217),(1416,76473561182725833286451372),(1417,1085498367919333552),(1418,22951952391),(1419,15772401839),(1421,4722911482201734832153),(1422,1139544311555596466),(1423,183624683593798),(1425,222108463186019),(1426,1085473625417711761),(1427,7674768884197953249416),(1428,1103480874954039442),(1430,70124486732194071539032209),(1431,1071983720075436198),(1432,819750801304248454),(1433,1139516821147566234),(1434,6490886104587260206783943634550840),(1435,8781713157805590683851),(1436,1094504467595583709),(1437,1089975025887764626),(1438,8929066404872709161106),(1439,1139543212648243404),(1440,846779546028187787),(1441,1058449279075721355),(1442,1085489570752233625),(1443,96718677800186443045756969),(1444,1071985915743035565),(1445,188023401283666),(1448,7708107968796173888456230609363004),(1449,623994324130717185556325417147),(1450,1139539910891774106),(1451,1058452027854921882),(1452,1099011912359174291),(1453,9298244509318174605513),(1454,9335137998014745485472),(1455,9335142504913780211913),(1456,1094477526137757862),(1457,71939646596776408078729384),(1458,1139544862318362829),(1459,8929061901822569136274),(1460,136905572950073),(1461,1121528814004502732),(1462,9187550532427432140998),(1463,1071984270166999257),(1464,1121502421899804825),(1465,9298280542513307295960),(1466,76171514204273961841959128),(1467,9298280542513911234761),(1468,1085496718383546573),(1469,101716906614956),(1470,9335124487215729164461),(1471,1139541013624946888),(1472,1121523865061171353),(1473,96718788498638895130804256),(1474,11806479192865622065184),(1475,626472924366146514227314466984),(1476,1139539913106481325),(1477,1139547609687875765),(1478,8929070911221921120426),(1479,1090000867967713355),(1480,9335174024610325127337),(1481,576524531696156754),(1482,1121529912375042229),(1483,134706416558269),(1484,129204428857483),(1485,1139539913106366621),(1486,9187550532426760790115),(1487,1121523315305275561),(1488,1121523865061040297),(1489,623997044361407791259610415304),(1490,1139543212648366292),(1491,14564253847),(1492,188024206712920),(1493,76171219038350535688724649),(1494,626464157735231702525732356240),(1495,8892393620597372199057),(1496,9298244509318174679241),(1497,139104597278893),(1499,1094478076094898330),(1500,1121529911972421813),(1501,6494033124652764766344),(1502,9335169527061702738093),(1503,869297544769175725),(1504,73450729886136926427529384),(1505,4206335084795594637352),(1506,76473745663680668939780273),(1507,75264524470952838343073969),(1508,1121515068766748853),(1509,9335174029561080512725),(1510,9187564044322335940742),(1511,921139219441970303187357958226),(1512,1139544861915488429),(1513,8892389112049942503569),(1514,9335169527061300281544),(1516,139101174472872),(1517,1842034374364004401),(1518,6368958884011645846577117779017768),(1519,7464543302034975121872213387386988),(1520,1121502422705299616),(1521,297140974715045566830726447156),(1522,1396217601323360294),(1523,8892402627796627038377),(1524,900812295659192457),(1525,851282596369686674),(1526,9298276040561604960416),(1527,8892402614601480773792),(1528,1094477525197996179),(1529,106114214731921),(1530,1085489569477165209),(1531,3039575),(1532,9335169527061703000269),(1533,1121523315305160857),(1534,626472622208523650349258932396),(1535,188024206589974),(1536,188024206590022),(1537,111225898316026437949849648),(1538,8965964399367460831366),(1539,190770770919446),(1540,3394534208924291514394),(1542,9335147006313780453588),(1543,1139547609419415733),(1544,1139547609822265504),(1545,1139544861915709645),(1546,1139544311153000629),(1547,1139544312226742453),(1548,132504104632497),(1549,576493741612023834),(1550,72846562326917117336223944),(1551,34760011780573319361937433),(1552,9187523502581115920545),(1553,626472924403076050965243756749),(1554,1121523865061171369),(1555,9335151511563211866289),(1556,623997044361322215168565248160),(1557,1135041812513890484),(1558,76171514204269013099806900),(1559,1121523863249158325),(1560,76171514204247570341306537),(1561,1117024664621359281),(1562,37783396502006285545832488),(1563,111611974123661),(1564,1558296054108479517),(1565,74055672631994578025996458),(1566,16174948399),(1567,116009685147786),(1568,32038674276311596202786826),(1569,1085496717980688557),(1570,1058448728716075162),(1571,128453091245534903689412656),(1572,114852675792881974466011165),(1574,309519165923712737481087778833),(1576,11806479223652350337056),(1577,114859759342597481028821024),(1578,1747432393037717551),(1579,14832697501),(1580,96718788228419618550841369),(1581,1819489987075645487),(1582,102816485294234),(1583,4722659249284238802973),(1584,139104060350652),(1585,133605831155925),(1586,8781699644807752057007),(1587,1071984270165958727),(1588,1058449279075868826),(1589,8892389104352958570671),(1590,1121502422503882920),(1591,8892380109250009637039),(1592,14564352146),(1593,1139544860908757171),(1594,1121528814138884313),(1595,9335151513212546416811),(1596,1139516820744831129),(1597,106115020071065),(1598,106114483200145),(1599,1094478076094660755),(1600,76472675500278829288685715),(1602,626472622208442577859384869024),(1603,106115557032093),(1604,8117414157133615882380),(1605,139102986313901),(1606,8781690634859047452876),(1607,1094503917571219660),(1608,1121529913046163637),(1609,869298644482097320),(1610,106115557187752),(1611,103366643761299),(1612,8892402629995650326701),(1613,11585118287070851620893),(1614,15772475506),(1617,8966135548799832473746),(1618,6125438744705404038538038238920710),(1619,8929066404873044705419),(1620,132502963740842),(1621,1040432681274695830),(1622,71939609680754869359984774),(1623,96718788228419618215272465),(1624,8892267485169968095368),(1625,1071985917487325227),(1626,1878064824006098994),(1627,576487143736950822),(1628,11437499272096421175334),(1629,9335169527061367193779),(1630,1085473625619234989),(1631,6369444173129812637842476311650351),(1632,75264635255000071962632344),(1633,623994324130717185555184304282),(1634,96718677547955175890878481),(1635,9187564047074940698790),(1636,11585118260682304167978),(1637,108208048433055081740124230),(1639,13651113095330943262770),(1640,9187564047075276095689),(1641,1139547611231699156),(1642,9335174031210683580598),(1643,131951059927087),(1644,1179695),(1645,8744693536429454721071),(1646,13577380161131920097297),(1647,9187577560622870315190),(1648,1121530463204548777),(1649,1085496717980573866),(1650,517967839123357718),(1651,589329282504770922941376807086),(1652,562985691509047338),(1653,1425552),(1654,6826115059173484216454),(1655,8781492451183923945640),(1657,1071957328373563527),(1658,9335169527061300076717),(1659,9335169527061367193780),(1660,824256600088977543),(1661,9298276039463032791218),(1662,129205167063215),(1663,1085464278964977830),(1664,132502963740838),(1665,4381495701185263034733794614706310),(1666,1071959527396843674),(1667,102816283992218),(1668,109420848037343917704527946),(1669,1071983720075149446),(1670,126456722677824),(1671,102816753819818),(1672,1080994218401956011),(1673,1071958427885191337),(1674,1071983720074371111),(1675,76473487157030168680571050),(1676,14832787602),(1677,8781487944835316105354),(1678,9335169526511208620205),(1679,9335124487216131694765),(1680,1139539913509036205),(1681,614092314973483457471097200792),(1682,130854300278953),(1683,101716571013289),(1684,4722929492203875557405),(1685,1085498367650988208),(1686,132505379938449),(1687,9335137998015349260457),(1689,183625623142470),(1690,1058470169796796554),(1691,1058473471284658342),(1692,100065222246447),(1693,73146948904731627220058258),(1696,16175194339),(1697,9298158931028374454428),(1698,1139547611231781052),(1699,8486321992267675230262),(1700,53199082463666751790989448),(1701,869297544769216672),(1702,9335151511563211866284),(1703,626471413208682846405227020459),(1704,1071953480082858119),(1705,1071983716652630151),(1706,8781492451183923945618),(1707,7121285486748819062944),(1708,7674638261117061898385),(1709,869297544567799968),(1710,8781708649256550097071),(1711,1058448728514551943),(1712,138553297805468),(1713,1135029165378240668),(1714,1121502421899878560),(1715,128651249983597),(1716,76473413581726355199271084),(1718,623994626140594960057253593254),(1719,1139516821147615392),(1720,1071983716719779975),(1721,14228791441),(1722,1071953480082710663),(1723,1004399485672153223),(1724,1085466478122492072),(1725,132503232192687),(1726,1067482316853862573),(1727,130857521504425),(1728,1080992019110371495),(1729,9187577558973266985127),(1731,134702725259445),(1732,1067475718978773158),(1733,13577348635934797389872),(1734,111225640025577860217970735),(1735,132503232192657),(1736,65289410570967669760229521),(1737,1139516821147680944),(1738,1135039612953878729),(1739,139104060244156),(1740,1121528814205984944),(1741,132503030833296),(1742,139104395862189),(1743,74962293209714411527602344),(1744,9335174003719671251113),(1745,1085489570752692436),(1746,8892375599602330140848),(1747,1139544860908757149),(1748,1117024664621359272),(1749,71939572589096243238862982),(1750,133050571571247),(1751,1139544862318485692),(1752,1139547611097571545),(1753,13355929156955920621615),(1754,1121530463204679852),(1755,76171514199768713148104873),(1756,136902151209113),(1757,103915929870504),(1758,71939720365713015237370028),(1759,1139539913106628796),(1760,999920077314203695),(1761,869297544769044625),(1762,106114953126033),(1763,900812294585450633),(1764,65288783476248604570755208),(1765,1139545409590984885),(1766,74960522101592658407694488),(1767,9298276039463032750258),(1768,73146875099735434166681735),(1769,1121523863517569184),(1770,74960522106096258035064984),(1771,1139516820879220912),(1772,76473339610099726255775916),(1773,869298094457921712),(1777,1121530461325631671),(1778,16175055023),(1779,824257699600760999),(1780,8781474436785414463660),(1781,71939720181063231424790663),(1782,196819561537574),(1783,14027415690),(1784,599232499111769452597506064552),(1785,138553901154375),(1786,74962293209700666021634215),(1787,74962293218737002804281519),(1788,132506923442337),(1789,75264635363083714307678375),(1790,1094498966211616915),(1791,12953329680),(1792,106113677533265),(1793,8781519470582597787808),(1794,9298276032309361516649),(1795,134156727894237),(1796,8892267487368991449233),(1798,1139543209829392544),(1799,1121530463808970936),(1800,1121523862846480534),(1801,869295894427861149),(1802,134155989352568),(1804,76171182144862937689718954),(1807,190222692925466),(1809,199018786078762),(1810,132503701938349),(1811,1085498367919128737),(1812,15973720225),(1813,85772310077578),(1814,128103306305670),(1816,130302598029450),(1817,9187564022332975931565),(1818,103366643605651),(1820,9335137998014611202235),(1821,73148793799838467915735186),(1822,76171477315281164759933111),(1823,8633913996085943459883),(1824,1139543211641364653),(1825,623996742166819330510323900585),(1826,1139541010403442861),(1828,106115490054289),(1830,73450729886136926427553966),(1833,842273747646120104),(1834,869297544769167533),(1835,1089950282312196177),(1838,7121285486199667286183),(1839,106115288629368),(1841,1121502422705234089),(1842,914334090999971996),(1843,5111783788315420822729688700616904),(1844,113643749955257346237980728),(1845,1089995916138832007),(1846,1089995916675768490),(1847,6899906535768945041562),(1848,7121285486199533084817),(1849,1094478076094898346),(1850,842270998262898835),(1851,842274297670353043),(1853,1094477526137757831),(1854,6899911046515666509959),(1855,1071959527396843686),(1856,8781442908837565841546),(1857,1071957328440713351),(1858,1540297600731914262),(1859,1139514622124392616),(1860,1139514622124433576),(1861,1139532212162674826),(1862,5132063722038993922395282962063532),(1863,136903225057464),(1864,1121515614361501830),(1865,9298262511619103187123),(1866,828762948696760467),(1868,1058470170803429546),(1869,626472622208523650349258932401),(1870,76171182144862937689759914),(1871,131951059410991),(1872,1071957328440713385),(1873,1040432681274720431),(1874,8523238036351483216022),(1875,7121285486749288890539),(1876,8781690634856765399174),(1877,563016481593065532),(1878,1032515441575166157706788044826),(1879,73448811159008440918442010),(1880,76171514204269011489185972),(1881,9187568552321285021865),(1882,16309346410),(1883,15503081578),(1884,9298280542513306992820),(1885,9298280542513239957673),(1886,999917877485445273),(1887,7626495532557135621407211329585192),(1888,106115221553305),(1889,106114684625049),(1890,11437499272096421175318),(1891,8375664084311025746090),(1892,1121498024323219628),(1893,136901614297260),(1894,1139513522210095258),(1895,1040454121281675399),(1896,824254950418882710),(1897,846779546028318867),(1900,544755279439118145865691332752),(1901,1139547611231748280),(1902,102264245534767),(1903,10469466139),(1904,1139516820879220896),(1905,9150620988537844391975),(1906,1085495069049110694),(1907,28455182449),(1908,96718788444595699669393440),(1909,11437247068317056942099),(1910,76171182144862937689743530),(1911,8855301948225745174700),(1913,594274090083935937877033230476),(1914,4464621008333423632416),(1915,869298093920878737),(1916,1099011913835569335),(1917,1117027412326547608),(1918,1076485117055426698),(1919,869298093786661009),(1920,563012083009323025),(1921,4381495706021814894946548746158214),(1922,747805852612901954708832616486),(1923,297140974715081595626671513649),(1924,1035944476689227950),(1925,6863017558368784269427),(1926,222109000056931),(1927,37783396502000237560561704),(1928,62481180045575623294736281731837919280),(1929,13208337187768711438383),(1930,1914089222441812010),(1931,136905573728409),(1932,1085498367919128721),(1933,576529479565672508),(1934,130853629149233),(1935,999917875270754449),(1936,122056328028305),(1937,1657386792259166225),(1938,133605830836370),(1939,1396207697397170198),(1940,1121529914053157073),(1941,1071983716719780009),(1942,1121529912375124149),(1943,999917878760439953),(1945,534845714274322056791045767302),(1946,544971292731113504),(1947,7674750854956036858001),(1948,990910679505698961),(1949,76473745672676868380369041),(1950,70730536273666955619459244),(1951,1121528813266370720),(1952,122060555886737),(1953,1139547611231649980),(1954,4722884429816101527578),(1955,106115490029721),(1956,4612194960923368480800),(1957,8892402621749917253808),(1958,1121502422705283232),(1959,1121518366965891229),(1960,61479310120983581885907971940762877992),(1961,9335174031210683621558),(1962,9187577554022981533865),(1963,11142099159290017587238),(1964,950361788171845811),(1965,1139544311153205436),(1966,1085497268340654256),(1967,1139543212648169648),(1968,139104060145821),(1969,1139532766012571808),(1970,136905573802137),(1971,1089998668676251814),(1972,1071985917487882413),(1973,75264524673627467636146349),(1974,9187564047073665196177),(1975,11585037196439035723823),(1976,623997044361407791257462661287),(1977,139104060121269),(1979,13651108587333000773682),(1980,9335174029561348661427),(1981,1139544311555612853),(1982,1612380482799722566),(1983,13429788193594314154028),(1984,508942496047685664),(1985,76473745650166568704188588),(1986,4722911480553876881456),(1987,7261399777570449922909246547361830),(1988,103916131229862),(1989,1085495617529675945),(1991,1121518367771558048),(1992,139103053684881),(1993,9187564038278176047261),(1994,1067423488820346940),(1995,65288746582760457151651976),(1997,203417436708914),(1998,1071959527396843665),(1999,130304678666394),(2000,8781690634856765448326),(2001,130853696225326),(2002,15972311079),(2003,66497856896835771717288075),(2004,1071952930192834705),(2005,1612345298024587311),(2006,1121528813870096557),(2007,8892199941072773046440),(2008,869297544769151130),(2009,1049439880529387670),(2010,9298262516566905512115),(2011,9187568541327712297144),(2012,4722659247634904252433),(2013,1071957328373555345),(2014,1004403333962997910),(2015,1139547609419391129),(2016,1121530462130831532),(2017,9335174031209408135340),(2018,9334894773395344654475),(2019,1884231),(2020,9150404794861318774800),(2021,6490985146439458115534816635379744),(2022,9150404786065225777184),(2023,105560699969583),(2024,134702188167317),(2025,9298239962829606625341),(2026,65289410679062857111486612),(2027,806214706070511642),(2028,8929264565456276480169),(2029,1121528813870317752),(2030,8966158054153451397289),(2031,73148682903179255057121453),(2032,73450877464594764864536748),(2033,7674768860558251925640),(2034,8965959894120512241802),(2035,102815948316811),(2036,7674624745370176069768),(2037,10470252679),(2038,6490995067489639504846907622416416),(2039,9334894775044209442970),(2040,73450914358082910672863366),(2041,134702188298408),(2042,12483518599),(2043,66498483964537087903039633),(2044,1139547609419653304),(2045,1121528812863299737),(2046,4381495706021261492624337325392006),(2047,66498779112442267255906444),(2048,8892402627795620307104),(2049,9335147005211651268781),(2050,6936818046012461826194),(2051,911161652310523858267926855728),(2052,8966135534505979953305),(2053,73450914551757487604048025),(2054,623997043402050974995499638963),(2055,1040455773703315625),(2056,1121529912375050421),(2057,1121529912375025817),(2058,1612345848115945519),(2059,1094478076094881946),(2060,108208048306936699987705926),(2061,103916399558813),(2062,138548129792047),(2063,126456320024634),(2064,1630361895557357615),(2065,7674768869354546372753),(2066,203417369460786),(2067,1666395090622832695),(2068,76171219038350535755800752),(2069,41875144472763757057525538908229812372),(2070,9003105606937009897652),(2071,9187573055923462537397),(2072,222655064268806),(2073,1297062533420777496),(2074,109417121750045719400374346),(2075,7969817691493806317718),(2076,1121529913448792245),(2077,34759679815749979865169926),(2078,9335174030110903369933),(2079,1004403334030155911),(2080,128105185681579),(2081,106114751733807),(2082,108203104088588605979025455),(2083,132504104607791),(2084,1139543762806513837),(2085,126453501706287),(2086,69823805015474982675021977),(2087,9335151511563211907253),(2088,65288156192370657376403591),(2089,1094498966950027442),(2090,133605830926517),(2092,869297544567718041),(2093,1080963428250927248),(2094,1085473625417654417),(2095,828762948696744074),(2096,9335147007963584495797),(2097,869297544030847121),(2098,846779546229506194),(2099,1139543209829400749),(2101,131956831289415),(2102,1139547609419407541),(2103,954862089062776981),(2105,1121502421430018193),(2106,98967926177959),(2107,1085473625350676640),(2108,465519862336850895076083253388),(2110,76473450479738993033724076),(2111,9298212957725321977899),(2112,4722911480553876947000),(2113,69520355917831526730317998),(2114,1103514962096447634),(2115,1414216048928317490),(2117,8855504605810728960144),(2119,5111783787408652625982233968566452),(2120,69520208325863988654358696),(2124,7505115550093248009750285254524978),(2125,4722929496602325114972),(2126,7674714824509750386828),(2127,122607359090854),(2129,130304208887976),(2130,1053939631262097546),(2133,12953329711),(2135,8929287110393790283914),(2139,576527280541990937),(2144,702630269467648060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563008,get4 s2563008 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563008 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e523b3c8a50ecd 0x86e472800d0436 0x38323cac8771a99 0x1ef610d800d087e) (w 0x94c2d98d1d1bb1 0x3410d87bd104f 0x3a6c187840c801b 0x3b841ba83b9076e)) (q (w 0x13441c48c848437 0x1ef61c38efe881b 0x13c41dc86eb0ce5 0x239241dc4d10712) (w 0x59a006c00d11d6 0xb5c1134841839a 0x8940fd803690db 0x230e18288309147))) (q (q (w 0x26ba46ccfcf042d 0x3fba472c299133a 0x2d82480c35106fa 0xdf40b3817b1a4e) (w 0x242e0ec8e7306f2 0x240648081d31fdd 0xe9a49dc575069d 0x116c7bb46c58d8a)) (q (w 0x12341e688129337 0x25b43e9499d97fe 0x26ce54383c6934f 0x41f44a581f91779) (w 0x93c0bd82229377 0xc2c1704a118b66 0x2a7e518880494e3 0x2b164a581f920f9)))) (q (q (q (w 0x28ea197c1a5065d 0xadc6394a3b8152 0x2c660528dfc9617 0x388a590ca210fa5) (w 0x117c81d4b2b89f2 0xc461888670969b 0x1e8241dc1531075 0x3362461c7d51186)) (q (w 0x6ac4204b4f9ae6 0x29ba5dac2270452 0x28aa5ebc3c10b2e 0x22840b34c0b8aae) (w 0x99c04448a1915a 0x290e5218fd89897 0x25fa627ce671325 0x2b40104c7386d2))) (q (q (w 0x1fb2010c0e701d2 0x2dba056c78d1e46 0x16143fc40e78a8a 0x3b940d18db681d3) (w 0x3d0a641ca270a8a 0x17f2642c6191982 0xe8a2fec47108fa 0xaec06046998d32)) (q (w 0x299264fc0f501f6 0x24e43f34ca18b22 0x1a0c33e88249983 0x101620d8404999b) (w 0x20342c2867f1a51 0x33c640387bb100a 0x208a693c22719d5 0x2282694c67d0cfe))))) (q (q (q (q (w 0x30f43e482531342 0x1c0e3818a209143 0x33aa698cd9b1ed5 0xe047a64d3d84a6) (w 0x2b1e563897e8703 0xffc08183631811 0x288419b897e9813 0x1cfc38e87730ad6)) (q (w 0x19fc77388590d3e 0x261219bc3ff0b0a 0x3f5c757456b958e 0x34fe30e8a50958f) (w 0x275a6b5c25f1ac9 0x109c53049d78842 0x3da44eb44218842 0x40c5634d858836))) (q (q (w 0x112c2794ac786c6 0x359e6b387d49bb3 0x265619189951ac9 0x3592415cccd1055) (w 0x16144b34ccd8496 0x131619084c49bbb 0x31ec02e8ddf82ce 0xffc4f2414b8296)) (q (w 0x28662258a1893cb 0x2c4a495c35d1255 0x26ca6f0c5910b5e 0x8dc1d14dfd8b5e) (w 0x1f6434187d49c17 0x37660ad8dd89c1b 0x385e40a86831021 0x17ea70dca350fa1)))) (q (q (q (w 0x21744034e1d8cca 0x38867aa850290bb 0x2792717c25d1ac9 0x4fc3da4e3789ee) (w 0x17da723c7cf0f42 0x20aa71bc4531c6e 0x1a043e7482b9a52 0x5cc3c64d298fb6)) (q (w 0xa4c420478d8f26 0x30165a08c049c97 0x392e1a88e4b069d 0x134727c10b0011) (w 0x3012728ce73176e 0x1f52602cb411c9e 0x393e3ed87d313ca 0x59a72cc1a50a55))) (q (q (w 0x7640044e5b9fce 0x109c20d88b89cc3 0x11c423e8ef89173 0x39e623e89929ccf) (w 0x388a6c2c5af1b09 0x5043c44e978372 0x3c741d44e9b8f6a 0x35346138dcc9dab)) (q (w 0xffc3e94dcd86ea 0x3b961298fe09daf 0x39ca778c1ab1789 0x172277fcbb7009a) (w 0x250c433442f885e 0x343c17045878b0e 0xb8a433c1671ca6 0x19e4433817b1a26)))))) (q (q (q (q (q (w 0x3c7616081669287 0x1f22798c38102cd 0x8943e44f55976a 0x30927bbc06f1eeb) (w 0xc745e44c258aa6 0xc8c6168c249793 0x30b62e781630aa6 0x17827c6c4a91701)) (q (w 0x36c64d68da51b62 0x3e66529859d078d 0x36d476581ab1289 0x140c2a28e0f0bbe) (w 0x25166a085a10b26 0x3f5e0b38d8f1b35 0x3f663998a150919 0x1f9c40185110196))) (q (q (w 0x1f6a7f0cd0d0f4e 0x3f5c1478fe10d02 0x12947cc84a90922 0x1242be4fd789ee) (w 0x7c0048403085a 0xa3c14a819101ae 0x94c12c803902ce 0x154c1e98fd704c6)) (q (w 0x29d42ec85030a5e 0x263c6a089450bba 0x12942fd85f7135a 0x26043e540398952) (w 0xf4e1318d3c8323 0x205c393c7270911 0x1c9c40149459be6 0xf4c4a286811a1a)))) (q (q (q (w 0x31d42c9852f0bba 0x350427b84910a06 0x159a1e9c98f135a 0x1c3c39f872787fe) (w 0x1f9c387c0cb0916 0x1fca4a2c7a7100a 0x1a0440f87b30e1e 0x16846da8ecb128a)) (q (w 0x151470785010b06 0x26b44c783d314ea 0x3e64254849109ee 0xe601c8453094a) (w 0xf4e40b86811005 0x1f2201cc03911cd 0x1bc3e4470f9306 0x1c3a4a2c79d0f67))) (q (q (w 0x59c127825f04c2 0x93c13089448e1f 0x1684387868102ce 0x26b44c78d2b0bb2) (w 0x251685584f08e1f 0x16cc3e486791b81 0x3e64387898f1a52 0xe4321861d094a)) (q (w 0x1c3e4d684f48073 0x308630b85511841 0x9641d8901102cd 0x30841e385930bba) (w 0x30942d7870f1bf2 0x308612c8f6a8e1f 0x36d6473861d02cd 0x140c69fcd3f02cd))))) (q (q (q (q (w 0x30944d68c211b6a 0x1f22387c0390e1e 0x16cc2768dc1987a 0x1c3e01c870f0cf2) (w 0x220630c88811f31 0x192c329861d16f5 0x185c66885510406 0x6ac2d081668c2f)) (q (w 0xf1c6d286530bb2 0x168627686790c2e 0x140c0b38bd31a61 0x34c25bdc61d0cf2) (w 0x15145bd8db51eda 0x19e430e85a10aa6 0x168601c89ad09da 0x17ec0c88453091d))) (q (q (w 0x59c76582b1063e 0x2dec7b68d9a96f7 0xf342888733142a 0x13dc28185930bba) (w 0x193c47383d30a5e 0x1684528864b139a 0x13b433c8617078e 0xe43878881135a)) (q (w 0xf4e12d8cea8073 0x167c2d0c2b91f85 0x33aa387ca531e86 0x56c2ee90a3044a) (w 0x1c3c6948bc90762 0x273427684f50cf2 0xe424f861b0c9e 0x15f445084068763)))) (q (q (q (w 0xee481681f90a06 0xf14271816715d6 0x3b7c26087028e1f 0x3f1c3e687b51a66) (w 0x19ea381c7db0fa6 0x2a6c5e48a7b0e1e 0x192c2eb85cd139a 0x127c30d83b11426)) (q (w 0x284c5298d290072 0xe430d849f0762 0x27842f040398fae 0x185a1d8c1610356) (w 0x35044d68895131e 0x186426484cd11ce 0x185e0a988e08b9b 0x177426d8de51b81))) (q (q (w 0x2a6c4e585030b2a 0x3094796816704b2 0xe43eb85cd1a52 0x1c3c47084d68e1f) (w 0x59c12c89d71c52 0x17346948f2d184a 0x350a387c7d70072 0x1f246da86172156)) (q (w 0x19e46a085b31396 0x17346948c250e1e 0x59a387c7d70072 0x239c30e8647137e) (w 0x34a433d8d411ad6 0x139c24f87d70b9a 0xe601c870f09b2 0x1c3e1e68fd91f55))))))) (q (q (q (q (q (q (w 0x34ac4c78bc90d79 0x3aec6cc85df0846 0xee235ec5cf0a8a 0x1cce0fc81fd1c4e) (w 0x1ccc6f58acf1f5d 0x36dc35e8195044a 0x299235ec2270b9e 0x193a399c4430ba2)) (q (w 0xb04518888189c2 0x22ec1dd81530726 0x178c35e81db0b9e 0x2d2456782250072) (w 0x1af601c85e30d7a 0x1f22450cfb709d9 0x30b40ad8cd913d2 0x22046f248e18bc6))) (q (q (w 0xe447088bb0582 0x94c2d986bd0626 0x38d235ed0ab0f92 0x39f406a816706de) (w 0x3acc72982e103ae 0x2e32470c3131c66 0x27a66c98375063a 0x21025bdc1690a85)) (q (w 0x364c6d089e9063a 0x1f6c33f87d49083 0x76c7328e9893d3 0x309615e83289793) (w 0x20f2616c4432079 0x8e441e4d318456 0x3ba469842398456 0x1df43274d31874e)))) (q (q (q (w 0x7442834d43861a 0x91c6b882231a16 0x6c1ea4d9b8b72 0x36d6283852c9b4b) (w 0x4e26f5cf4b09e5 0x6ac1194df99606 0xc00380d49c4f 0x3a660cd82169c53)) (q (w 0x32624f3c5b113cd 0xc545964c998b3e 0x2942596c1830a92 0x80c4f34eb38c4a) (w 0x2e142c64f9994ea 0x6842a0458d8386 0x3a6674c86b68a83 0x17827d7c7dd01f9))) (q (q (w 0x49c07a4fb78cd6 0x1dcc5a84fd789de 0xd7c33b869f0dea 0xfe456c4fd98d02) (w 0x4c4077808e9fc3 0x160c3a740ef80c2 0x258e2db89629fdf 0x70c50e50118f92)) (q (w 0x40f64f584f4a077 0xda4774505782ae 0x3a8633c8ea0a0d3 0x302e26c8c0b1129) (w 0x39d2838ce650afd 0xb5c17b4e75852e 0xb8217bc6790d72 0x624296507b862e))))) (q (q (q (q (w 0x42363028990a113 0x19ca849c45b0ea1 0x425633c8a65099a 0x123a7f8c88d1fe1) (w 0x1b5c36982d51a2a 0x37846cb4d158cf2 0x14143994de18b22 0x19e46cc85db0bba)) (q (w 0x425e12487b28e67 0x177a850c8710f91 0x338633c855319c2 0x19e41e485251a19) (w 0x2de42a48dfca14f 0x37f61e083c50886 0x12da5d2cf8b1749 0xae433850a988b6))) (q (q (w 0x193a856c6270c9e 0x23a858c6271ee6 0x122a859c1ff040a 0x1f5285ac7190da6) (w 0x123a85cc7cf0d0e 0x13dc1e485eb17ee 0x69433c8a410a56 0x137c4e64bf78ca6)) (q (w 0x172c3ec4ce199c2 0x176c26f8ba0a177 0x2e8633c85530bb2 0x1f3c34282072175) (w 0x42fe4ae8166a17b 0x42fc26c90b102cd 0x19b431283c6a163 0x326426d84430892)))) (q (q (q (w 0x233c33c8ba12162 0x22525d0d0bd0f9e 0x19e433984db19a2 0x32642cf90ba9933) (w 0x1f3c5d08685119e 0x1f6c3e786870faa 0x101a5d0c7cf0d02 0x18943254c998836)) (q (w 0xae44e68770a163 0x3fc25947718c9e 0x19d285ec34f118e 0x59a33ac59f03f2) (w 0x2e3285fc327063e 0x1a1440250c39a1e 0x8a43e450c5903a 0x43264ad87c8a18f))) (q (q (w 0x3362865c71d1441 0x263c40a50cd84b6 0x3792342c8030d0a 0x233c4c150cf9742) (w 0x433c3e4844f093e 0x127c46848cf935a 0x1df615e877ca19f 0x43460fa81ef067d)) (q (w 0x12c2660c7a31981 0x160c4638b070972 0x2ea4571845b0e16 0x1244694868507fe) (w 0x13345fc4685a18a 0x141c2d88c8c95c7 0x34a45718b3f0d0a 0x263c342c7d7219e)))))) (q (q (q (q (q (w 0xe8617883a095c7 0x323640187a90fd2 0x2a7c3d583a10fd5 0x9c410f8c8d09f2) (w 0x1bd43aa85eb0bde 0x8ac5d087130e16 0x32c17187e8843f 0x2ea40b387a90346)) (q (w 0x116c10f899d0186 0x4ec1ab81ff0b66 0x1f5c61686030c8e 0x2d943218db10922) (w 0x16744ae86731846 0x13344678ba11822 0x1a142548d2915c6 0x22544a9421fa19e))) (q (q (w 0x34a410f88790c86 0x87e34284a5119e 0x87c2f1803911a1 0x544277421fa172) (w 0x2bf40ba43a189a2 0x1ea64448f628d0b 0x33442f085b307a5 0x42ec44a859f0aa2)) (q (w 0x18d485c8d2909d2 0x19d438643d391a2 0x5843128eb32162 0x110c31a90bb078e) (w 0x151452646758892 0x30f433a87c890f3 0x34a45d083d309da 0xf4e85c88d1043e)))) (q (q (q (w 0xf4c27988cd09dd 0x87c69486571742 0x12ca10fd0b90b7a 0x116c24743d388b6) (w 0x222622d8b928ceb 0x3ee2466c5911b2d 0x106453248cf8286 0x7e433948d18aee)) (q (w 0x26762cf894b1b0a 0x2a7e2f687570efd 0x1492571caaf0f9d 0x35ba5d0ca4d07c6) (w 0x56c1dd4ba982b6 0x2ce42648c0c9847 0x319c6004b398a02 0x14bc31b86391726))) (q (q (w 0x1e0450a89070b92 0x303633c845b10b2 0x30b644a802d012d 0x2e245aa804f1931) (w 0xc42633c6791ed2 0x3be2188c4f50922 0x90c2e3486990d2 0x2abc4838860991b)) (q (w 0x130456348618f02 0x5e633c8178958f 0x3ab2694c1b90211 0x7447d44d6f8982) (w 0x19e445682269b0b 0x308e12e8c229b63 0x123a756c8930ca5 0xdf42d14eb3942a))))) (q (q (q (q (w 0x3d8e10f88588b47 0x193c26c8c13131d 0xa6474a8fe49827 0x1f840b488d89d2b) (w 0x38ac71189af1032 0x13440dc81cd0436 0x19cc6a2834d09ba 0x341c1be8fc51c8a)) (q (w 0x1cfc38f86cd0532 0x1c6e27b87db0e36 0x2c823f0ca831a61 0xdf472286730972) (w 0x341c07f871b0fb6 0x8dc557471b8532 0x38ae58c8f249507 0x1c6e14c8d070e36))) (q (q (w 0x7dc0fd808b19d5 0x325c76984db09ba 0x1f6c1be8e450ce6 0x20ac18988b09f53) (w 0x12dc4638a03043e 0x207c41483ff08b6 0x19ca414cd0701fe 0x3f1472288b19d16)) (q (w 0x1c6c7d4882906fa 0x54c44c48299a0e 0x2f8410d4e8b89a2 0xed44368cea8437) (w 0x13740ad86730406 0xdf441486790436 0x1d544ac89a68437 0x87c3eb8a0308b6)))) (q (q (q (w 0x1dbe33c876e90db 0xdf44acc27110d9 0x59432b871b1052 0x32d4501471b82c2) (w 0xdf410d886c9053 0x5840b2865710db 0xb0415985fa996b 0x23f633c88fc9f53)) (q (w 0x26fa2b9c1530ae5 0xa4c7354fc582b2 0x2e9c3294e6b90a2 0x940464fe585c6) (w 0x26664cc8780a163 0x42e626c8ff713d5 0x3f27fbc4cf1fed 0x2d12862c227034a))) (q (q (w 0x2b42867cbf518ae 0x16c42ef50d385ce 0x111c04750d58a92 0x11fc060444780c2) (w 0x43661b98350a1af 0x99a617c2b9185d 0xf9286dc16302ca 0xc7481c43e5839a)) (q (w 0x192c6128652a073 0x161433f8f1a984b 0x437605384629e37 0xa4c82a8e2b069d) (w 0x415605482a29c57 0x225450cc4a71431 0x1a1c54150df9e82 0x80c6a290c29507)))))))) (q (q (q (q (q (q (q (w 0x216c16750e183ee 0xa26048828890b7 0x3b560ed85b71da9 0x3cea871c21f0d3d) (w 0x3efc3278625185a 0xd5c6dc4c2d82ae 0x439e57d82d4a1cb 0x3e0a874c19113f1)) (q (w 0x151c6954f8382ca 0x2b7a2a3c8950992 0x5348674adf833e 0x43ae1298ca8a19f) (w 0x20e22a1c2c90a85 0x30ac7ed50ed85f2 0x2d6468c4e0f9c1e 0x17ea4bdc97b0bf6))) (q (q (w 0x2d665ac82931a32 0x118a4ccc3ff1331 0x43be1a786011632 0x140a86ec47121b9) (w 0x216a878c34d03b6 0x5640c8485b85e2 0x35048298a7ca1e7 0x414e14981650b5e)) (q (w 0x1f9a465c8cb0fb1 0x116c70f40ad815a 0x27ba70fc7d30fae 0x1c024f7c6ed0eca) (w 0x24a221cc43b0872 0xee41db90f58356 0x40c1ae8c1aa1ef 0x225427383f6a1f3)))) (q (q (q (w 0x87c3bc50fb89d2 0x43f61cb814106ba 0x1f6016807d1bf1 0x28326fcc35f0ee9) (w 0x26fc10f50ff8c0a 0x166461d8bd0937f 0xdac1b6868c9877 0xdb618290b686d7)) (q (w 0x20aa743c3791d0d 0x406285bc21f0626 0x1dfc504872f0922 0x280a80cc3cd09f2) (w 0x2a3c2b65101843e 0x1ffc17987f4951f 0x2b8e10f8ae2a207 0x3d1a049c0930fb5))) (q (q (w 0x2782882c16706de 0x23ea883c2070cd6 0x2872884c1610b3e 0x8dc10b4a1d84fe) (w 0x2f843e383baa217 0x1a6c76247c78626 0x443624d80cb091a 0x37e432f846d0c25)) (q (w 0x184e34f877306be 0x2c9a4ddc5051375 0x5246c84b278832 0x443e08783509b23) (w 0x4446268814d09e1 0x444e338884b1719 0x22544f5802d01f9 0xfcc4c3511582ae))))) (q (q (q (q (w 0x2f521f9c0f301ee 0x9b24c3c4a1094e 0x1f747a5426d8a62 0x445e78b80d49e97) (w 0x156c1e183f12019 0x403614582991d72 0xa2c5088d7919fd 0x33fe2db8d5c9423)) (q (w 0x3fba54fc4f9153d 0x129444a8673087a 0x1e243298eb90faa 0xd0c7dd81af049e) (w 0x33cc1158929043e 0xa2c14c903f1b62 0xb6433c857505b6 0x44043aa89c499e7))) (q (q (w 0x141468f886c938b 0x15442a5865702ce 0x193c3298e930aae 0x9c41e083c3131e) (w 0xb6433c828b0532 0x2e247208cb48aa3 0x1f4480c87d290db 0x3ab265ac21f0fae)) (q (w 0x347e1ba8d93035e 0x29162838a451969 0x15e4282854d1ecd 0xf1c2cb86730686) (w 0x347c5228c130c4a 0x9c444a886d02ce 0x6c16d80c30516 0x291614c82d90cf2)))) (q (q (q (w 0x357633c890f11a1 0x54474983c500cd 0x357404680891102 0x15342a9850519b2) (w 0xa6475c8161035e 0x1f5a6bcc7c90516 0x220430188899112 0x75408484f7043e)) (q (w 0x29140098d7902ce 0xa6416c828b0aa2 0x1e22756ccf30aea 0x15fa7ddc7d519ba) (w 0x2340428def0412 0x59c0ea8cd91d5a 0x29143e480131af2 0xb641458cf30aa2))) (q (q (w 0x2c9a756c2990aea 0x7fc2038e6502a2 0x75466c8ead1ed2 0x4c3e48d7902ce) (w 0x33cc2a88a450cf2 0x2c9e14582d90aea 0x101c2a6850516a5 0x3a4c7d883c502ce)) (q (w 0x1f1c0a98881021e 0x34c14b8b2711c2 0x15445228eb90cf2 0xa2c16c82990aea) (w 0x1e4c0088f00964f 0x4640788171022 0x14b465a843f0f8d 0xa645228b270a0e)))))) (q (q (q (q (q (w 0x15d400d82db0186 0x154467982d90cf2 0x203e11b89848aa3 0x20464568ea70441) (w 0x1f543ed871117fd 0x2922388c4910fae 0x1f6c3da84c11ace 0x1d8c45049858faa)) (q (w 0x155c0ad87111746 0xeec0b38eb10a9a 0x30c0118d93076a 0xa2c16c80d311c2) (w 0x1c4614c85750aa2 0xb6c145881119d5 0x1c4638882d91ce2 0x315c55681511f1d))) (q (q (w 0x1f6c6b385c49023 0xf3433a48a18faa 0x2240fd81e291c3 0x29262dc8cb4948b) (w 0x241c2e282370f92 0x1f3c3ed87811ace 0x1c4410f80c30faa 0xb6414c8eb90a5e)) (q (w 0x2c9e2a8867b0516 0x2bb2679cbff1011 0x152c0b388950b46 0x168a576cf670a9a) (w 0x2bb465a45a3899a 0x30c1458299164e 0x1c4416c801b05b6 0x7542bf4aed8aea)))) (q (q (q (w 0x13b40b386651932 0x2f2c1e38e8f0aae 0x2c9e4c7864f0ca6 0x107c3e78ab102b9) (w 0x15fc7238419136e 0xd5c1a1837f0dea 0x13342cb86730cee 0x26de10f8b27078a)) (q (w 0x3f4c2e484310919 0x1b4c3c089070ef2 0x8dc3ea4ab18efe 0x391c3e78ab1164f) (w 0x2e8c2488cd91022 0x14bc3e4821f078a 0x26dc75c900d0aae 0xb6c4288a3f0cf6))) (q (q (w 0x4c2a8871115da 0xa64061857501a6 0x1f52558c28b05b2 0x2bb442887c91f9e) (w 0x1f525e5c71105b6 0x10dc5e58d79909a 0x2ac44c78c4f09da 0x3ae4806852f0aae)) (q (w 0x2bb451f867b136e 0x4c069828b0532 0x1c4410f82d90aa2 0x383c65a49b78aea) (w 0xb64061828b0532 0x15444db8a310e22 0x1784130815c9563 0x19cc321816706fe))))) (q (q (q (q (w 0x16745b285a31822 0x12944c78725112a 0x26dc55888d30cf6 0x15d406985510e22) (w 0x5b20aec2d90516 0x17c4289860d08be 0x1f5c67188f50bda 0x1e043aa883f03d2)) (q (w 0x284410f87c92202 0x1f440b381d3197a 0x1f6c29785530a0a 0xa2c1388eb91c1e) (w 0xb640ae803b05b6 0x15fc4e2403b8532 0x29d4337804f0c06 0xdf46ce81d31202))) (q (q (w 0x173c2e581610b3e 0xa6413887d70076 0x16c4663403b82ba 0x1546615911688bf) (w 0x122a306cccf0f7d 0x1b4c321ca0911da 0x352388c21f0efe 0x237c14b815d0006)) (q (w 0xa64524867a8e4b 0x1ae458b82d90186 0x1c943e4815d05b6 0x26de0ef907091a7) (w 0x2032508c6791a15 0x352524c825046e 0x26dc6b34ab191be 0xda411b868b0b06)))) (q (q (q (w 0x1f543e787b50fb6 0xc2a8803b11a6 0xa6414b828b02ba 0x3e9a345c72505b2) (w 0x3ed43458481021a 0xa642a8864f1d26 0xc16c828b052e 0x53405f468b82ba)) (q (w 0xd440248137026a 0x17143ea4725821a 0x87c297869f0e92 0x30b446f86530f16) (w 0x160c39280d50952 0xa5c33886730c4a 0xb640ae80030516 0x1c96345803b11a6))) (q (q (w 0x59c33d821b0e35 0x152c2ab89b70b76 0x129432786530cca 0x195c39284d1112a) (w 0x57414582990d16 0x234c10682d90076 0xc5cb91168437 0x100e201857e8ccb)) (q (w 0x284427b85ed0fad 0x6d4880900d0eaa 0x4ec27780d501fa 0x86c33282db04e2) (w 0x12043018eb90076 0xc2a8864f1d26 0xa6414b828b02ba 0x1bbc774466585b2))))))) (q (q (q (q (q (q (w 0x1f543e787b50fb6 0xc2a8864f0c06 0x330c65a468b843e 0x277c2a686790a0a) (w 0x3ae4061868b1cde 0xd5c33280030aa2 0xc2a8864f1d26 0xec46983430516)) (q (w 0xa6414b82d902ba 0xc558821b068a 0x3fe201dc29702ba 0x100c65a4551893e) (w 0x194c5cf8557078e 0x154488b86671d22 0xd1401d83751202 0xa5c14c821b0686))) (q (q (w 0x57400182d90186 0x5763bc87ce8077 0x330a10dc9c50fad 0xa5e33c81df128e) (w 0xda201c22b155d 0x64a02cc00300b2 0x3ae2332c2e31c1e 0x336a345c3170aa6)) (q (w 0x19e42ef85dd1c5a 0x370486683190006 0xec33287c902ce 0xa64145868b0006) (w 0x76443889428ccb 0x295a332c03b0cca 0x250c35c82f70312 0xec145829903b2)))) (q (q (q (w 0xa2c76482e283b3 0x3a947b842f78076 0xa6417b82d70d73 0x8dc45042f78076) (w 0x1f3c3e4821f0faa 0x87c297869f0e92 0x1bbe14582991d72 0x1bbc5df8e7119d5)) (q (w 0x64c75c851d052e 0xc145829905ae 0x19940ec82f702c2 0x1bb47f687ce8327) (w 0x42dc17382978d3e 0xc4c3e48fe71c8e 0xbdc0c982e30632 0x64e01d866503b2))) (q (q (w 0xc5c34586b905c5 0xec145829902ce 0xbde0ed862283b3 0x188e0d18ef1142d) (w 0x41e20f0c50503c1 0x1996003810d00ae 0x292411b85851009 0x1a2e10f85c90b86)) (q (w 0x20143dd84c12135 0x1f2235cc21f101a 0x1bbe10f8e47052e 0x1502392cf291f31) (w 0x544046454187be 0x694492816691a7 0x2716186902e9203 0x277e18c84a90ca5))))) (q (q (q (q (w 0x16e468580031a35 0x9441dd4a118312 0x32c2464a4982b6 0x2f841ba87c69563) (w 0x39540bd8e528f8f 0xeea576c2e305c2 0x309a5b2c6cb1b76 0xe245f04b978c32)) (q (w 0x3b840b34b9f82a6 0x56c36587bd177f 0x3b845b28be09797 0x2f2c4154b658626) (w 0xe1c12b86b09797 0x313e0bd8cea9857 0x75a661c627209d 0xa3c79690391b02))) (q (q (w 0xc247c483b6998f 0x3b8426e8af6999f 0x3934618900c99b7 0x338e18986b12106) (w 0xb7c0bd8e5d02cd 0xc4c72a8aed0076 0x360601d82e295db 0x367600e801b135d)) (q (w 0x383e73a81f91c69 0x1f6a716c49b0919 0x2402726ceb51582 0x273a72ac9b903f2) (w 0x39d40518e0f1dfa 0x39545db4e0f800e 0x395614c82e105ca 0x2c64496852311c9)))) (q (q (q (w 0x1470782e51caa 0x4fc5574e0f8532 0x200c4cd88089cbb 0x2a7c4044e71900a) (w 0x2a7e10f88051006 0x34aa68bc1651a2d 0x24146d14e939f16 0x345c2d44905878e)) (q (w 0x360416f4d119a22 0x3a9e0c083171b03 0xeca756c1cf0451 0x26aa1d9c25d0642) (w 0x3a6c3e74eb9857a 0x2de61e28b789d93 0x87a77ec6190bed 0x16cc82946bd8d7a))) (q (q (w 0x2f2e5e5821e9ecf 0x299a1d9c1550765 0x16c45d54a67878a 0xa36185828c9757) (w 0x3ba25c1c6811705 0x16e46b84ee98d0e 0x9861308b2c9f17 0x3fda596cacf043d)) (q (w 0x1c247234f8f82a2 0x30262608c088e13 0x42327d3c68720d1 0x35f417b4fb58cfa) (w 0x1660b080589afb 0xec2210c3c10841 0x16c42a343b18366 0x3f4e17c910c8a8f)))))) (q (q (q (q (q (w 0x261a7f6c1ff21c1 0x34442d249878952 0x3fde33f909a9a23 0x34c27c2c6831f09) (w 0x52407746878d0e 0x526266911481df 0x228a2fec5fd21dd 0x54c20648a382c2)) (q (w 0x16360f7858c881b 0x26da616c4a91859 0x1a0c78849b79686 0x2fde2a68bf69a63) (w 0xe9a010c13d0041 0x28aa09ec397043e 0xc5c1718529174e 0x20aa788c54d0306))) (q (q (w 0x1a0c8404b2d965a 0x32862d78ca09ff3 0x37e2806c67d21fd 0xc345c34df98d02) (w 0x320e2d88c82970f 0x1f2279dc1571e75 0x91c451501984a6 0x125424c87009147)) (q (w 0x40fe1e4848ea05f 0x140a498c5451261 0xdd44bd504f8a9a 0x19c42138d4492f7) (w 0x15342a58e87078e 0x25543e550538c32 0x41a6743867092ab 0x336272cce591db5)))) (q (q (q (w 0x54c27750719bb2 0x420e8488890a103 0x17821b0c3611055 0x1a0c3cb45558aaa) (w 0x94c3d947978f36 0x232c41387b2a11b 0x209e6ff8a8b001a 0x336c7afcc191ebd)) (q (w 0x376c1ab877499b7 0x40343eb47758982 0xc3c30781a916c2 0x160c2ca877502ce) (w 0x13048468f5d0bbe 0x37fc66d88cb0fb6 0x138c33c81530f6a 0xc1c1b5460f8fb2))) (q (q (w 0x40451986630d12 0x2c5422e852f0b06 0x269c2ef85dd1442 0x423446388a9142a) (w 0x1f6c50188590982 0x54c3da8dff1196 0x1f6424d84e30cf2 0x183c3e981590f42)) (q (w 0x1f34081895a860f 0x23f46c983570f92 0x59c2c1830f12d6 0x19e46eb85f50bba) (w 0x1f4c183908d07fe 0x37fc41384e30c1e 0x20e2183c1530f6a 0xed433882e70c06))))) (q (q (q (q (w 0x3a7c3a7430f870e 0xc3c0b388fd0f92 0xc3e6eb87d50b06 0x1f4413881831471) (w 0x40c0b388471436 0x1f341ab83870c06 0xc3c55f86730cda 0x54c3da815b1bae)) (q (w 0x126c26e87d51c02 0x1f641838e0d001a 0x19ca187c1590f42 0xc3c11583af1fde) (w 0x3426e87d51c02 0x1f5a187c3071c1a 0x1f4441c8e4d181a 0x14f4298853b186a))) (q (q (w 0x241c3ec85c719ba 0x1f52307c7db0f02 0x3e94478474f8472 0x183c3a787d11f8e) (w 0x126c1878781107e 0x1f540068e010cf2 0x37fc3d083071c1a 0x1e6a183c1590fb2)) (q (w 0x3052187c79d0cfa 0x8140b3460f8706 0x98c587808b1342 0x2f2c365874f889e) (w 0x2efc1874775860e 0x41dc3ba849d00de 0x7e4850479d860e 0x238c187836100de)))) (q (q (q (w 0x1dd418390770f3a 0x3b843b387c8861f 0xc3c3cb882b00de 0x23c2187c3070eea) (w 0x1f643ea87d11f8e 0x6243c0883f06c3 0x1bfc0b38ccf02d2 0xc1c1878cd90f92)) (q (w 0x1dd61228e028ecf 0x1f243ba849d0ecd 0x3433c830719b2 0x126c7fc449d861e) (w 0x9443ba82dc8ecf 0x1b2c187800d0cf2 0x1f5a3cbc307093a 0x1304062879d9d56))) (q (q (w 0x24c84187db06ae 0x3b841db8dc30f6a 0x127436583090ae6 0x1e5c3e487d9060e) (w 0x24341fc83e68613 0x24c3e687db0982 0x418c3de83b90f6a 0xc240b3825718fa)) (q (w 0xc1c24e86cb0cf2 0xc3c00687970f92 0xc1c24e86cb0e9e 0x1ffc33e8800801b) (w 0xc263a587d8860f 0xc3e3e286830f81 0x1ffa24ec1b91479 0x188a2b9c7fb0d06))))))))) (q (q (q (q (q (q (q (q (w 0x188e0b1800d0626 0x11023a5c17b0f91 0x34189854d1db6 0x59c311c6230883) (w 0x16ea3a7c3bb1dc2 0x19ec5eb81e50442 0x445c4408de30006 0xb8c50b80a10c32)) (q (w 0x59c220831303ae 0x3435883871bae 0x27dc6158cea8b77 0x16ea3cbc00d0626) (w 0x209e311815b189e 0x2e1c75184e71615 0x33640b387c9181e 0x34189815b104e))) (q (q (w 0x1d3a413c7db0f2e 0x1f6c3a7c00d0626 0x341898827137e 0x3a4460748278cfe) (w 0x2b5473e81671c6a 0x364c1ba87970346 0x19fc4138d810fb6 0x1e5e3ea800d0626)) (q (w 0xa3c5d385b91b69 0x75c0b18c0f170e 0x209e006831305c6 0x23f666b867f2039) (w 0x24224adcb4d0915 0x1e5c50387810862 0xb84061852f0456 0x29ec61784910566)))) (q (q (q (w 0xeec0ff81670582 0x10c60068be10626 0xf2c50a81c112b5 0x281c42c8cb7079e) (w 0x1fec41083c70816 0x14743e48a470862 0xfc40618491093e 0xb8453d8d831bf6)) (q (w 0xacc1608c2f02d2 0x1f1c3cb8167199e 0xc4c1dd81ff0456 0x412a218c00d17c2) (w 0x1f2436584911412 0x19342f98f110dfe 0x30c61881d7035e 0xc4c1dd81a305c6))) (q (q (w 0x1e5c0068431132a 0x12443cb853883af 0x1ed456387da8863 0x30c17082e31ee2) (w 0x343cb83130862 0x1ac2218c1d702a6 0x14e60b081af0726 0xfb45d1855b198e)) (q (w 0x3418986530ec6 0x14e629c800c8d97 0x1f6c37fca050cc1 0x914675490986ae) (w 0x59c48483b512b7 0x180c3cb8cc70a72 0x34189865314f6 0x54c36584ed0972))))) (q (q (q (q (w 0x1b2e21881d702b6 0x5a441f8ded0fa1 0x1e5c8478d430f02 0x3418986530a5e) (w 0x1c0c6d88a0a9213 0xb8c71484071c02 0x1454288816909ee 0xc4c1e68781107e)) (q (w 0x19e40a9800d11be 0x14e42ad83c10fa2 0x1e5c4848cc70d96 0x194c29781d702a6) (w 0x1f3400683130862 0x138451f44318faa 0x1e5c6bc852f15ea 0x2b043e94539801a))) (q (q (w 0x75c3ed82390a72 0x8e63ea843d0862 0x37fa218c18919d5 0x42211cc1d70472) (w 0x10c46c0453983aa 0x56c00683130472 0x324c358443183ae 0x338a011c00d0046)) (q (w 0x10c411c800d15da 0x3a44707867a8d97 0x6a451582e109c2 0x8c73e81d914ae) (w 0x1b2c1d7837106de 0x75c11c8d810862 0x59a0ebc00d0626 0xe1c0ad85bb189e)))) (q (q (q (w 0x1ac41dd8dd71b26 0x8e600681d70626 0x2e1c0b389f71be1 0x341898bc50c46) (w 0x2ccc7f58a00875f 0x189c0b3892913ee 0xebc6c08d830346 0x75c5cf83130472)) (q (w 0x147c3294239801a 0x19cc26e84e70cf6 0x68c0c4815b2116 0xc4c6c087c706ea) (w 0xebe11c81d7001a 0xc4c21f8b6515cd 0x75c1d78623001a 0x209c4408a3e8863))) (q (q (w 0x6243a781670c4e 0xebc311843113ee 0x8e40eb800d0626 0xe1c2208166875f) (w 0xebc3588dd71b26 0x3418981d70472 0x8e67d6893083af 0x59a1d7c15b1649)) (q (w 0x35ac1dd81ff178e 0x75c006831317c2 0xc4c1d78d3c8863 0x75a220c1d7001a) (w 0x110435881f910e2 0x38cc0ec451f801a 0x76600681d70b9e 0x16ee33c84e30bb9)))))) (q (q (q (q (q (w 0xc4c28f83af19d5 0xacc0a981d90726 0x10c422086b10b9e 0x8e20ecc00d03ae) (w 0x383c2ef42398b62 0x3ac42758e910726 0x75c2e78af5185e 0x1104358843102a6)) (q (w 0x76417082df0032 0x792275c00d0626 0x220488b80071462 0x59c2d982c1044a) (w 0x13ac2a98bcd0046 0x1104358843103ae 0x76417082df0032 0x28ba011c00d0626))) (q (q (w 0x8e401181610a3e 0x173c22086b103b2 0x36006831303ae 0x59a011ccc50f11) (w 0x93c79541d79616 0x41042ec41d98cf2 0x10742c988d10bba 0x4ec0998e468627)) (q (w 0x4244a383508863 0x11c09c44418cf2 0x4ca088c1150222 0x391433944eba056) (w 0x2d240b3451f86fa 0x107c2bb46238cf2 0x452358c6790856 0x19e477646cb928e)))) (q (q (q (w 0x1e5e0d18a368e9f 0x1f1e09d81110861 0x1db2413cead1269 0x19e4413476d8cf2) (w 0x237e66c87c9104f 0x1f22484c95b0771 0x25ba498ccd91cfe 0x25c44b3495b8cf2)) (q (w 0x2186121886092d7 0x1f924b7c9550fb1 0xbcc41147e5a206 0x1f62411c7ed100e) (w 0x306a4b8c7d11cd2 0x92c67549f79dbe 0x25bc42289709403 0xc4c65048458faa))) (q (q (w 0x15f420f84069417 0xd3220fc209008e 0x18ca50bc37121ee 0x6e47bb447988f2) (w 0x3d0c1038a529443 0x1f348108eb4945f 0x28e61238b98946f 0x28f63ea82430f11)) (q (w 0x19e46a84a478f9e 0x15c46544a57849a 0x6ac5b04a7b9eba 0x3a82299c17b0a66) (w 0x6bc2ec4ad5849e 0x256a573c6790bba 0x177a4adc50302fe 0x58479e4aed8366))))) (q (q (q (q (w 0x19e449b4af58496 0x1ee41b48800926f 0x18846d347b991de 0x446088813291df) (w 0x1602592c14d09e9 0x15da5a4c5772146 0x13cc33c84f5166e 0xa3442a8008966f)) (q (w 0xc404b428d8616 0x11dc3ee8c1c969b 0x2e7e2db87c896cb 0x39e25d3c32702cd) (w 0x29045a44bbf88ee 0x14bc7be4bc58a02 0x2f2e7e38488978f 0x1a325e6c7e30ef1))) (q (q (w 0x6743318c5303e6 0x7225f0c3a7074a 0xcf419d804303d6 0x1e8418287d88393) (w 0x1ed41ae908683d7 0x3bfc0f18e72981b 0xdfc73d8e50982b 0x145422e816c983b)) (q (w 0x28241e68639091e 0x5b63bf872f0da6 0x178c3e884fd146d 0x18e673d88e488bb) (w 0x30ae123824d02cd 0x30c61ba837f1c8d 0x4cc1a7848120dd 0x16cc55685a8989f)))) (q (q (q (w 0x313c0858d550cf2 0x391c2688ad70ce6 0x4ec6188cfd1dee 0x38c43394c4f9856) (w 0x137c689808f068e 0x26407a80f309b2 0x19e4015810b013e 0x31fc4ac4c53800e)) (q (w 0x35224acccfd069e 0x1c629895906fe 0x3b0c86f86791aaa 0x314e01581611856) (w 0x320407a87dd0119 0x31fe1bf80af1c6a 0x4ec0b08c53189d 0x6947d78132989f))) (q (q (w 0x3554113810b015e 0x314e615802b011a 0x12e43da8a0518e5 0x3d0479087d50fa6) (w 0x1f6c33c85b30b6e 0x13143e7821f189e 0x314c6a44a058276 0x3554003802b02c2)) (q (w 0x42e48624c539856 0xe54790810b015e 0x1314015816118a6 0x4ec5028c2b1aaa) (w 0xbc48744395989e 0x24ec1388a058f96 0x87c00387a1069e 0x3bdc723810b0f9e))))))) (q (q (q (q (q (q (w 0x266249dc0050276 0x240be8c538372 0x359c10f8e470cca 0x24ec6aa85b31dee) (w 0xe5462787db0276 0x5f66158cfd0fa6 0x280c45484c112fd 0x1f6c627c7d30ccb)) (q (w 0x344a649c7d51196 0x35b4649885f0b6e 0x59c19181a50366 0xdc41288a490f6a) (w 0xcc4106836f06e6 0x30ac1124c9386ae 0x1b5c0c882d2998f 0x5ec3e582f10efe))) (q (q (w 0x87c3e7901b02d2 0x2662667c7a11926 0x16cc6b387d315b6 0x64424d8a0895b7) (w 0x333c56d822699af 0x391c1bb8c2b19fa 0x30c43ed8c93043e 0x5f60b1817c95b7)) (q (w 0x2eec7a783ef1021 0x324e6aa81670cf2 0x20467a7844b1021 0x204433c8e970449) (w 0x324447a8a030e7a 0x1f4c77b821f1926 0x3fe2649c5030fa2 0xbe416987d501c2)))) (q (q (q (w 0x61c04687cb089e 0x5609d8169002a 0x16cc0dc8d671331 0x1b5c00a82270442) (w 0x324c3ec88cb0efe 0x1e8409d893b0012 0x2d043e887d302fa 0xe82667c7db15b6)) (q (w 0x1b5c2488015213e 0x1f64182877f1072 0x2b5c0048c930c06 0x87c3e784d11276) (w 0x4ec5a08ccf1dee 0x1f4456d817d0f42 0x23e449d8008802b 0x2b6c00a85b91f16))) (q (q (w 0x9c41458a04802b 0x9443e7821f0f42 0x25720bec0151856 0x160c6b387db09a2) (w 0x87c0be834d18a6 0x5412a82511856 0x216a00acadb0fa6 0xa2c42887cb02d2)) (q (w 0xd3410f87cf04e2 0x217c67e82511856 0x1e84198820d002a 0x3bdc723401595b6) (w 0x5609d8adb002a 0x9442628c950771 0x1f4c25c8aba82fb 0x16cc2db8f410faa))))) (q (q (q (q (w 0xdf43ed8f9d0cf2 0x540be821f02ce 0x269a128c3570276 0x35bc22980ff188a) (w 0x280c75587d70bf6 0xd5c2608f170fb2 0xae40be821f0fb6 0x94415982c106f2)) (q (w 0x94609d80150f6a 0x365c33c89270b51 0x11142258cfd21be 0xda4332485b889e) (w 0x113c3ea885b0fb6 0x1f4c0be87cf043e 0x3e5478c485b99fa 0x130455d87d50b66))) (q (q (w 0x24ee67e87d306d2 0x13dc38e8e2b1c3d 0x256454780ff10b2 0x33bc11280090372) (w 0x1f6c86f867911f2 0x1f3c10f83ff1276 0x42c467e87d302fa 0x543da825110b6)) (q (w 0x58c1ca42518276 0x87c6274395802a 0x1f3c3ed83690faa 0x3c5c0e2485b82fa) (w 0x1f5c50187550bda 0x212c27b82710526 0x16dc70c834d1a1e 0xcc4106885b10be)))) (q (q (q (w 0x52242dc17d043e 0x343c4259069056a 0xcc4106885f069a 0x2be42c189989277) (w 0x212c31581490372 0x41847c182bd0586 0x216c49d87d3184e 0x91c12a817d043e)) (q (w 0xd5c33241499856 0x5f41bc87db043e 0x95461587d30faa 0x3aac75787d68ccb) (w 0x3c5c260821f0fb2 0x1f6c3328c4501fe 0xacc16083790572 0x944615814906ae))) (q (q (w 0x4ec00a817d0f6a 0x39ac74e4149872a 0x954615834d0012 0x16dc67e8b43192e) (w 0x946198820d10be 0x30c16884a912dd 0x9436b8dc901e6 0xac43e580090efe)) (q (w 0x4ec138828b0522 0x1f4a332c0b7043e 0xd340dc885b9332 0x5f410f8d670cca) (w 0x2d0412887db0276 0x540a483952036 0x223422790b08ccb 0x3a041f9493b84aa)))))) (q (q (q (q (q (w 0x249409980610522 0x95449d812f069e 0x4ec05b86650b66 0x52480d8b41002a) (w 0x38942d34665872a 0x59c0e6805f0416 0x94409d86651856 0x9460a483952036)) (q (w 0x20e22d3c6031fed 0x180c24880d312de 0x87c16280fd01e6 0x5946b486658fb2) (w 0x30c4fc493b9f06 0x25663e5896f01e6 0x24ec138828b0562 0x2d0410f810b0012))) (q (q (w 0x24ee80d8f83016e 0x2494138828b12b1 0x87c7c1893b1d9a 0x3ca49dc0b72036) (w 0x325c68780091abe 0x24ec198820d10be 0x2d040be825500fa 0x199203ec0b72036)) (q (w 0xaf4766888d004a 0x33f47c180b7056e 0x33f40b28d4d02fa 0x42c463f80da82fb) (w 0x34b40168d911f2e 0x2dc2698b031e96 0x34b485846658b66 0x2b5c640862b0012)))) (q (q (q (w 0x2dc03e817d0cca 0x2eea03ed01b1682 0x59c7698009004a 0x9445a0807d1856) (w 0x541ca81492036 0x335c3d040158276 0xe844e0898c80fb 0x132c749417d89a2)) (q (w 0xac227844720ae 0x3b7c1b18f4484a3 0x28f43bc43958f9a 0x199601c88ca888f) (w 0x1f3c3da8e4713b9 0x31cc454910090bf 0x22543ed84b90faa 0x24ee3e78c570f6a))) (q (q (w 0x16c45b28a2b02cd 0x24ec4e285450e4a 0x2dd24acc00d1d6a 0x26362a285b116ca) (w 0x87c2548e470fc1 0x1ed400687cf06d2 0x26343ea87db18ae 0x391a3f0c89512b2)) (q (w 0x19843438603143e 0x440434f88a90dda 0x343e78369043e 0x26343ea87e10f6a) (w 0x1f6c62b84b912b2 0xda475547e1912a 0x271600689598f9e 0x27763ec87db0f6a))))) (q (q (q (q (w 0x2304751828f1af5 0x3be473384629183 0x326c30187cd1502 0x44043b986e10cc2) (w 0xb9c46087c90d3e 0x1ed43e78369043e 0x3ad449d80c50fb6 0x315c3f089dd0fae)) (q (w 0x281600684b9112a 0x160c1158f191d35 0x1bb433183a3074a 0x87c880869f1152) (w 0x1ed43e78369143f 0x3ad449d85b10fb6 0x315c3f089dd0fae 0x281400684b9112a))) (q (q (w 0xb9c52c896e8fc3 0x16c48808a1f1152 0xe5c34083691276 0x1ed444a87db0972) (w 0x1a0675a87e118ae 0x59c2ee836f1dc9 0x137426d8aeb13c2 0x231c2b1493b8cf6)) (q (w 0x1a7c50189f70ee6 0x24ec3e683631dbe 0x12e42d886651756 0x315c3da88950fb6) (w 0x1f3c0628eb50bc6 0x38dc4d346818d02 0x3fdc50186030e7a 0x31434087d50cfe)))) (q (q (q (w 0x22543ed84b91d6a 0x2f7c62990c28d03 0x31cc3e683570f9e 0x1a744638ad312fe) (w 0x180c0e287490ee6 0x3fdc34f86771406 0x1ed425c87d31ace 0x1f8434087d718ae)) (q (w 0x22543ed87d50cfe 0x1b5676f86d49277 0x3b7c61c86e712c9 0x9fc2c346e786c6) (w 0x277613888288b0f 0x2b6427b845b0bd5 0xd5c2c189b71932 0x1f640e28eab201a))) (q (q (w 0x1f343aa85b50972 0x1f5c50188c715a6 0x19dc34e869f0ee6 0x22543ed87d50cfe) (w 0x24ec62b87b50d02 0x14bc21784b093c3 0x2dcc22d848f0456 0x137426c81910772)) (q (w 0xda43e78a3f1b72 0x28543a484b906ae 0x1f5c50188c710b2 0x22543ed867f0d3e) (w 0x315c3da87e10d02 0xd3c26c8770885f 0x13dc2f88271147e 0x3fc1fc8ad90afe)))))))) (q (q (q (q (q (q (w 0x1d542da87510962 0x280c4638ad30f9a 0x315c3da86770d3a 0x160c3eb86610c06) (w 0x1dcc4f0842f0cc6 0x19fc340893b0d3e 0x12e444a87db0faa 0x10be34087d708b6)) (q (w 0x26343ec84b90f39 0x22543ed842f0d02 0xedc1b78c188f3b 0xbe43d081590776) (w 0x1f643e582e712de 0x278624d89d29277 0xee460c831b0f42 0x281649d87d9076e))) (q (q (w 0x1e8452cc45b1635 0x1f3c50281591503 0x1f343ce835706d2 0x1f6446581c50b0e) (w 0x1a043eb842f131a 0x22543ed87e10f96 0x2a02217cc570f6a 0x1f6444a88cb038a)) (q (w 0x2892340c7cb0fae 0xda431e87cf05ce 0x1a7c755876506ae 0xee23cec7d70a62) (w 0x5647a387e19832 0x30647618166931b 0x564575898d06de 0x1a043ce87d512b2)))) (q (q (q (w 0x12e43e585870f9a 0x1f4462b87b50fb6 0x71446587d9085e 0x1f644e287d7112a) (w 0x1ed444a87db0972 0x1bfa2c3c7d718ae 0xda410f84b90c06 0x1f6c62b87b50f9e)) (q (w 0xc6478b4681912a 0x1f4424888fe8f3b 0x193a4acc7d7085e 0x1e74723895921a6) (w 0xda410f85870d02 0x315c3da800d0f9e 0x2e3a340c8950fb6 0x8dc42984b10372))) (q (q (w 0x160c17b87c908b6 0xda463986630fa6 0x2b4c3e686cd0a0a 0x1dcc3eb87830e3a) (w 0x19fc33b869d0d3e 0x2f2a17bc7d10faa 0x2d5c567864f0922 0x180c22d909301fe)) (q (w 0x28544bf86610fa6 0x19fc34f87730f06 0x439c84949c58faa 0x1f240b987cb0322) (w 0xd5c6dc86dd1792 0xbdc3e78505138a 0x12e42c386810f96 0x1e0c38e8ad30f9a))))) (q (q (q (q (w 0x1a7434f87730fae 0x1f6c3ea867f0cee 0x1ed421787d1112a 0xd2c4cd4a0598ae) (w 0x23d42b481b92126 0xd5c50287d31ace 0x1f3417b87cf138a 0x1a7439e875515a6)) (q (w 0x19dc501871d0ee6 0x1f5433f87830d3e 0x1ed444a87db0972 0x10bc3e887d718ae) (w 0xbde34087cb0b0e 0x1f5c25c845b134d 0x28c426e8c288697 0x141444a8c43159e))) (q (q (w 0xd2c4ac8587085e 0x22543ed839505ee 0x1f2c3eb8c570f6a 0x2b3c6ab434b8d02) (w 0x1b9c3e68d6b15d6 0x12e41a586bd08b6 0x315c3da88950fb6 0x1a043e585870fae)) (q (w 0x29fc258434b85ee 0x1dcc46385af0cc6 0x116c34f8a03134e 0x10bc28287d70972) (w 0x1f3c1b482f7043e 0x1f6c62b87b50696 0x137451842f7912a 0x8ac44587ce8697)))) (q (q (q (w 0xe5625c89d71842 0x1f3480a8bc10f95 0x1f243c08ac7107e 0x154c0b383950b66) (w 0x194c301861d0a5e 0x315c3da87db0c9e 0x178c44a86650fa2 0x272c1e384e70276)) (q (w 0xd2c17b842f0a06 0x9643e7439589d2 0x187448f85e102ce 0x239c17386030c8a) (w 0xf1c21383950762 0x13a41a585031396 0x22543ed84b90276 0xbdc2178c570f6a))) (q (q (w 0xe5628188e68697 0x3f1c1d8c4f713f5 0x16bc5bc85770a5e 0xf14213841b072a) (w 0x178c44a86650fa2 0xec21cac42f05ee 0x192c7e38e070a5e 0x19943e88395131e)) (q (w 0x10bc17b85e3112a 0xda43f087ce872b 0x187437f83b186ae 0x13dc468441b8c06) (w 0xd2c20d83948aef 0x315c3da87db0972 0xbdc2f188950cca 0x27dc6598c488697)))))) (q (q (q (q (q (w 0x1f2463587cd06c6 0x1f4c03783f90b5e 0x113c3c284350f12 0xec21cac7b5086e) (w 0x198c2fd87cd0526 0xf1c2c184711892 0xe543da842114c2 0x1dcc3c088851f8e)) (q (w 0x178c332834b0d3e 0x1f6c21787d105ee 0xe5625c8c57112a 0xe541d8c5031c0d) (w 0x1f21cac42f05ee 0xda473387cf02b2 0x312433183c70f9a 0x1f6c25c8583084e))) (q (q (w 0x1f643e88c570f6a 0x199434f8773072a 0xd2c17b85e3112a 0x3504703441b885e) (w 0xe54274841b1316 0xe561a582f7085e 0x3d9c20dcac70f99 0xf1c4d684271316)) (q (w 0xd2c1ca847d0c66 0x1ed444a87db0cca 0xbdc2f1842f18ae 0x14d435a836a8697) (w 0x178c7d5901509fe 0xda43e7800d0f96 0xd8c3e688b90f92 0x3fdc33083c70fa6)))) (q (q (q (w 0x1ed425c860308fa 0x1dcc21787d118ae 0x19fc3c0883f0d3e 0xd2c44a87db0faa) (w 0x13dc66f436b85ee 0xe5647885170fb2 0x3c22210c2c702e6 0x1f2c20d8ef91cce)) (q (w 0x315c3da820d0842 0x1e0441f842f0fa2 0x22543ed87d50cfe 0x106e17b836b0696) (w 0x1f3445c8e67078d 0x1144d14421958e 0x421c62490d1096a 0x1f341b18edf13ee))) (q (q (w 0x5a40b7817710a2 0x1f2421087cb072a 0x1ed425c8fc70836 0x1f443c1871d18ae) (w 0x1a7434f8773085e 0x19fc3c0883f0cee 0xd2c44a87db0faa 0x10bc1d8836b05ee)) (q (w 0x2b620b7c36b05ee 0x10d428883f909ee 0x13d21a5c885107e 0x1f4a1b5c4a51d1e) (w 0x14bc3c285110aee 0x13bc33c86531f8e 0x123a1cac4370fa2 0xec622d8c0101c6))))) (q (q (q (q (w 0x165c3eb850319a5 0x124424f898f1802 0x108676a87c88837 0x3b7c37682370f9a) (w 0x1f5c849869f155e 0x377a213c397043e 0x10be77b8383114a 0x3cda238c24d1ab1)) (q (w 0x91c26488951ae6 0x383403e87d889d3 0x345248acf0a6b 0x13dc70345779c8e) (w 0x1f5c3ec8a350c42 0x1dfc8498fbf0e5e 0x27ac238821f02ce 0x1f5425c8577085e))) (q (q (w 0x13440a487cd1dbe 0x13342648d73079a 0x22942748e468293 0x52626887d10292) (w 0x59c217c3831e8d 0x3b24238c8a5098a 0x52626881490c82 0xc844f58b4d1129)) (q (w 0x133426484d102c6 0x5260a48cea89d3 0x1f3c3da8c5f0f99 0x300c4054577843e) (w 0x161e10f88071006 0x11ca332d0ab043d 0x322c239c4cd0992 0x14bc56587d08d03)))) (q (q (q (w 0x1f4c64584b90d02 0x1b9e6a287d68d03 0x1a0634081ff0406 0x20fc3c09071043d) (w 0x1a1425846ffa02a 0x1f2c37f88ed0fee 0x204c37f87ee8d0b 0x26dc6f887c90d0a)) (q (w 0x14146909095215e 0x180c32288950a96 0x1a042bf866f07f2 0x7dc0b081650a5e) (w 0x80c6a284cd0972 0x206a340cc8b03fe 0x1a161fc83ff0afe 0xf9c10f82571b59))) (q (w 0x1f24122821e87cf 0x12d446383e71406 0x40c0fb82030d0a 0x322c26887c30972) (w 0xf9e0ff82031a8a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(6,1581239),(8,76171182126845784897667119),(10,102816082436129),(16,46524764912514075155380629188968103953),(17,96719378794449253836382240),(27,53198934889711963091337350),(28,136905371951218),(29,1121499123834839191),(41,1080995317913796655),(44,6494033124652429222027),(46,869290946961080477),(61,129205569708205),(62,819738703656067175),(73,9298240005715526909999),(75,534854176828936409132123234440),(86,111230030706492458335535158),(98,16309379303),(107,12215058583),(108,1657393389933232205),(115,9187564047074940698841),(116,8633913964753821999162),(119,4462667441652123926058495919726737),(132,1058470172212674698),(136,66497856892333821558685842),(137,3383607),(147,121508115734677),(150,66801121396443998319747208),(158,1441187618913386528),(164,76473413563730096953622561),(165,106114617417881),(174,864761501226237984),(175,222104838832168),(182,2596448041888863894405899989729290),(183,1810632),(186,1666395641519497271),(188,74962256293718163119792294),(190,76473597995132691181445265),(200,12215058455),(201,76171514118675878886400139),(222,32340684347767820887670790),(226,138555109056627),(228,6368939076971017257972522568499240),(235,1139531664017686696),(236,1085494518756008105),(240,599234918808312798646732439724),(245,136349642924089),(269,8929278100444950724658),(270,16644243545),(271,1572993),(281,8929061902373466005673),(284,76171514199764861837574320),(296,596759036515835473191528243345),(304,8892371075658583056529),(309,1080969475564880016),(310,299615645461810701747874029590),(315,1085482421644116015),(321,14352084835742194417670),(323,34456378341592113233592338),(324,34456525915544702910005271),(326,824258249356419210),(331,623994322433260892518481256480),(341,16040910894),(357,1378133375638200343),(366,869291496649851040),(374,1842038771873669164),(379,16242155720),(383,999913480177057945),(387,1135043458022514746),(388,1666468209958477874),(391,1117024659453255708),(392,5131994386212237500954510483054640),(393,8892402629447102603444),(407,9150449853405299269784),(411,563012083009683515),(412,7505387856700126030729720984199195),(421,70620349037576934583176254514847678534),(432,1612425022148493350),(437,1121517266984698016),(438,576527280542064665),(448,1121502422235349149),(458,59488003715743514473248544606077059200),(464,1139532766012219537),(471,132504104665233),(472,1540294299177394201),(473,869298093518168209),(479,220457719136328),(488,4722884455657577693222),(489,190223229878298),(498,1071962826737049773),(499,9335173994922638196795),(501,1135044011537080521),(505,66800678634040638034854036),(513,797207507151290400),(514,15705284811),(518,76473708765679023805595805),(519,1630361895557636173),(525,103372492751078706250457158),(526,1071985919098724522),(527,8781708620117344215181),(528,792352656434204515457015595040),(531,599234009161919520852360495136),(535,139101174407321),(536,66498004475290311619412001),(540,224307956056145),(543,12953436321),(544,8670987650767439487146),(547,8855085744100032872480),(558,13357037117236950384687),(559,1121528813870399654),(564,921139219441970303187357696050),(567,14564352151),(568,1139516820342177945),(569,1139547610560651485),(572,1135043461982658740),(573,8191313738812502548620),(590,1071985919097659435),(593,136903761952921),(597,1121523314298642585),(610,869290946692645017),(618,139101979648157),(628,9335047902928896786585),(629,5111711971772808855189187672096916),(655,1139531664554606765),(656,1117024664621293736),(665,8966176068551893704873),(666,1117024661198274663),(667,188031924109334),(668,8670987650767372263562),(672,36271648864106050285371436),(673,59822521210098784730594229708680224808),(675,1139543212379840688),(680,139104932765880),(682,8892393607402762928297),(687,74962256325246109491724454),(689,7708172342585058639872488351555610),(693,7708226831593123118503808989888592),(697,1117024661466521658),(698,842273747645841542),(699,864793393505894432),(701,71939757254717906410414250),(703,1090000867967975594),(707,911198831170329078187952701488),(709,37783101318056363772248104),(710,60486364449180741304786930597185806368),(717,8781708637711677890730),(720,76473745663667472048791724),(721,139101979762861),(723,1103450635766685788),(725,5111781311226268831380319266767016),(726,138554573168781),(733,1085497267535085729),(741,139104932995244),(742,1139547611231822045),(743,139104932995265),(762,1139543212849234093),(766,8966135554847280685234),(774,916146356987535491015058538524),(775,1139544311153041589),(777,7545373322991838050063339166851124),(779,132504104575133),(785,8670974116328251973800),(796,73450729886136926427529366),(800,85772108693537),(801,12618662943979584815126),(808,1121530463204868153),(818,10805583919),(826,188024206442518),(827,3539072),(832,9335174025711849971885),(835,96722588789153246367678496),(836,213856219643910),(837,7464550728467797665528642026471471),(838,213308745809960),(839,869296444989079705),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,1896072624640409638),(844,13614273622888107409456),(845,2810167),(846,3547451),(847,3383424),(848,3514649),(849,1071984267951915110),(853,3318049),(854,3350817),(855,216057524879400),(856,1058470172212961421),(857,220455571390504),(858,3187043),(859,6125540256393235927987932551790632),(860,76170960576725032224301120),(861,164380478373928),(862,136905372213377),(863,218258695880776),(864,7674696811761380884625),(865,164378196393990),(866,316932297315451575566866890784),(868,2941231),(869,8781708649255476093074),(870,3547439),(871,3186995),(872,71938023085116998112633005),(873,3449175),(874,47152350130471096080064534),(875,3449143),(878,3547447),(879,3383611),(880,3416379),(883,1139547610761625714),(884,14020088512500852293692),(885,130307833077937),(887,76171181937663815028244536),(890,3547457),(891,576527276448301081),(892,3099395317538511470598),(893,222656742391880),(894,11806479192865622130736),(896,224306009833544),(897,9298212981918739431504),(898,2744448),(899,3514703),(900,6641625096038930120737),(902,8597218681173656813736),(903,3800470680329852936214),(904,1089997566546477078),(906,3383643),(907,9298280542513307254996),(909,626470204061659931628080128173),(910,3514715),(913,8929296118144344219787),(914,1121529914053157037),(915,199018853261410),(918,3383655),(919,3449191),(920,2941056),(921,75264561580639609889218736),(925,3383659),(926,3416427),(927,3481963),(931,222659225526348),(933,100616656707630),(934,74962256293718160435437736),(935,76171182131347190803980458),(936,70374918864922),(938,3416435),(939,3449203),(945,131955691233424),(947,544997684231471129),(948,7084252354570109820987),(949,869295894897623197),(950,1085495068511821997),(951,616563963369134864528970277043),(952,1121530462130905259),(954,1071962825931727008),(955,1139516820946133145),(956,576496490458251296),(957,1035911485299933273),(958,134702456807590),(959,3440768),(960,3473536),(961,28723617905),(962,70375925669968),(963,235861485223958),(965,1080969473349263407),(966,8486322008206566809616),(970,9335151511563211866283),(971,100617193595030),(974,136905573720217),(977,1116992773347090489),(980,1139543211775819936),(985,1425425),(988,1135009371148263485),(990,1139516820207960209),(995,544751652661722347974299893793),(1006,14832836817),(1009,1080959577744744497),(1010,9150449853955188408377),(1031,111225787599529898595065903),(1032,1121518363744641169),(1041,9150666030035837517881),(1043,8634080631479300628646),(1044,576524531696025650),(1045,138555110064257),(1046,562985690770702365),(1047,3449209),(1048,299615645461891771489036132384),(1049,1094503917638443208),(1050,127005875364010),(1051,13872496542763753201752),(1052,576527280542253112),(1053,1139539363484934301),(1054,127005875372078),(1055,3481959),(1056,626472924439766858985140256943),(1057,100617260703894),(1058,74962256289195869042901108),(1059,544999334170386520),(1060,74962256325246109491986630),(1061,134702725243050),(1062,576522881690370096),(1063,37480722275684918531293224),(1064,129205167055014),(1065,11142297321521979711530),(1066,828762948495417479),(1067,11806425149669892284448),(1068,3506304),(1069,128651451269162),(1070,8855301932278463569979),(1071,11806780984074676707384),(1072,316949224232465717916732751889),(1073,1094477525801844870),(1074,11437787536558037327910),(1075,6899906536868590977174),(1076,623996742166720263963106812087),(1077,72846562074686396581355654),(1078,626470808118727855773127647282),(1079,109962371203209),(1080,132502896615594),(1081,132506923163821),(1082,9003105606937009922230),(1083,139104596893867),(1084,9187564047074940698824),(1085,1139547611231568050),(1086,869296444452176025),(1087,1121502420356202632),(1088,1121530462600626337),(1089,7969714099905478328377),(1090,3481935),(1091,1085473625417785504),(1092,133049497845858),(1094,102814874558598),(1095,8892330563606123118745),(1096,76169447916704787734986908),(1097,1004422026868785336),(1098,16980353224),(1099,9298240007366338158752),(1100,1139531664957218976),(1101,106115288629401),(1102,8781690611216795689130),(1103,3481903),(1104,111230473644551595707138096),(1105,71937543406706940905136262),(1106,1139516820342284448),(1107,1040432131183337622),(1108,3416445),(1109,9187573042176412975271),(1110,106114953126063),(1111,1139547611231617208),(1112,9335115454173588635786),(1113,1139516821147631770),(1114,103366643826827),(1115,8781708627814328426662),(1117,1085473625686343855),(1118,1139547611231699122),(1119,15200693639618629533776),(1120,8966203114338980913327),(1121,594257162502703872842423197728),(1122,139104395960529),(1123,3416411),(1124,2842967),(1125,16913465473),(1126,1139543212648104124),(1127,4722659247634904195089),(1128,1071986469458690257),(1129,936845490053587080),(1130,9335137991416534663313),(1131,1139547611231748312),(1132,11142698173774585741350),(1133,1085494517078286505),(1134,126455515504777),(1135,8634080631479166353552),(1136,188024206712854),(1137,1139543209829310624),(1138,73450729886136376067539078),(1139,134156727894228),(1140,1044962120432017583),(1141,15503966383),(1143,1139544311152943261),(1145,128650578813027),(1146,133056611278947),(1147,116560246309013),(1148,1071959527463968907),(1149,74962293218737005958398120),(1150,1135039057157431343),(1151,70376462540888),(1152,842274846687944858),(1153,842274297670213779),(1154,72846562281880571306672304),(1155,3481969),(1156,869298093786661008),(1157,9335146978823103701131),(1158,1071985917487980717),(1159,1135039063399211180),(1160,1116994424628682904),(1161,124524082079554439898988561),(1162,130853629116465),(1163,6494024117452704669832),(1164,76171219038350535755694252),(1165,623994626362167563072124059817),(1166,1116998273120780461),(1168,1670866251771428886),(1169,103366643761203),(1170,102816753819802),(1171,1071959527463968941),(1172,98967926169768),(1173,124524082079556089770410013),(1174,16040878255),(1175,1918659564040838266886),(1176,1071959527262568592),(1177,15200693613227128782880),(1178,8781704123664878059658),(1179,1004399485672038535),(1180,1116998270905163831),(1181,1117025211289878585),(1182,4503229777724428647336817605083270),(1183,83571004350519),(1184,13208332681418425950255),(1185,67404514350054094482522262),(1186,999920077515530287),(1187,1071985919098314891),(1188,113643749955255696299065369),(1189,1139543212648317098),(1190,1085496715766096047),(1191,299615645646426766220542205984),(1192,139102985822269),(1193,1139544862318485724),(1194,105565331071033),(1195,1117027414004408500),(1197,8634098666218775191697),(1198,139104060407989),(1199,63145794043468081231188187460934246448),(1200,130854568714413),(1201,129205167055017),(1202,11585073225236054728730),(1203,1630362445917151279),(1204,139104597278829),(1205,109417121718475983331745839),(1206,70375925579858),(1207,136352328237113),(1208,113648177664733993184927800),(1209,4722848401019082522671),(1210,1085497268072218825),(1211,9335169527061300125869),(1212,1612416766616289350),(1213,9335151513209727836338),(1214,1080943079768596527),(1215,14020088508102268911676),(1216,10200997911),(1217,105562780467247),(1218,76171182126805101088407632),(1219,1139543762404057241),(1220,8855301946026721869968),(1221,74962293218737005958660296),(1222,132504104698009),(1223,16711885004),(1224,13872528070710124806169),(1225,9187577558973267247304),(1226,1121515067424448672),(1227,136903694622889),(1228,70375992811562),(1229,1666395091227172914),(1230,9335137998015013953709),(1231,8486326530506415587462),(1232,106115020226720),(1233,17833685210871661313736710),(1234,1135043461982617789),(1235,128651451138130),(1236,8154415755863763951803),(1237,74960522106096258303393944),(1238,16174973137),(1239,1094477526070509718),(1240,122060287877280),(1241,626472622171621152805172674760),(1242,100617260679225),(1244,1094477526070542490),(1245,626472622208528154501460738222),(1246,869297544030929050),(1247,101166680899713),(1248,122060556279968),(1249,139104060383445),(1251,954875282531164297),(1252,14564253830),(1253,133605831188693),(1254,136905573990569),(1255,1094498968359362743),(1256,999920077314203793),(1257,563016481593032760),(1258,576523980396519453),(1259,1085498366912733360),(1260,378343605217148934),(1261,1071983718934585510),(1262,806214709829066834),(1263,136904768413849),(1264,563016481592770585),(1265,1085497268072095913),(1266,1630371792169033826),(1267,1121528813870252208),(1268,16913399937),(1269,14564294809),(1270,1085498366039498801),(1271,8356949515742184425547805761994777),(1272,76171514199766513923891408),(1273,8523206506205483950226),(1274,1099011914909311159),(1275,702631914640990250),(1276,576491542320398358),(1278,1085494518957400233),(1279,869295894494912657),(1280,106114751733904),(1281,3408000),(1283,70374650331158),(1284,70375657111574),(1285,9335137999664885547188),(1286,576529479565672540),(1287,100616656593031),(1288,8523413677836462317741),(1289,9187577559523492823249),(1290,3514711),(1291,7121285484550198501536),(1292,122059280818321),(1293,576493741612089370),(1294,4722884429266077171738),(1295,4888650031972947701835872627818552),(1296,130853695217681),(1297,106113609965617),(1299,75264524642109965081100456),(1300,109413756493959),(1301,1121523865061089449),(1302,563012083009781840),(1303,1139547611231649965),(1304,16175161566),(1305,576527279736946744),(1306,13208413754460270772294),(1307,13356537211081242460207),(1308,1058442131310518411),(1309,116010826260627),(1310,131951059542065),(1311,15772475614),(1312,9187550532427432263849),(1313,73148793777319922036564137),(1314,579418809022215563668775583880),(1315,131954281414705),(1317,13208386729564038815782),(1318,1071984270166999240),(1319,134702725243034),(1320,1121530463808970968),(1321,1139547611231781084),(1322,1080992019110232231),(1323,1004398935513636999),(1324,4722911482203949424665),(1325,1121529911972389045),(1326,9298276039463033012434),(1327,1121530461929537689),(1328,74962293209729256948105416),(1329,73752592536779443454320793),(1330,1071986469458690252),(1331,1139544312495554773),(1332,139104530301141),(1333,9150584974039846224024),(1334,869297544366366874),(1335,139104597409992),(1336,824258249557745814),(1337,851278747542053002),(1338,1121528814205984976),(1339,96718234826095207838384153),(1340,101167352135815),(1341,8892389114248965783727),(1342,8633923006042299809964),(1345,508942495779250208),(1346,1085473625149415596),(1347,626472622171621152804904214728),(1348,133605831123122),(1349,16175128798),(1350,76171219038350535755956365),(1351,576519582752784426),(1352,9335151511563212128460),(1353,66497229585940075653529739),(1354,1842040971433844776),(1355,4722929492201660964893),(1356,74962256325246109491986503),(1357,1121529914053157077),(1358,378344154905853962),(1359,73148646198845036336513074),(1360,299615645535660739432410349608),(1361,990910679237238929),(1362,1094478076094881962),(1363,1040432681274515591),(1364,195164521971718),(1365,1085489570752209041),(1366,122059549286545),(1367,576496490189815840),(1368,1540279455770402841),(1369,133602609111123),(1370,134156726722611),(1371,264944558653512676857186967592),(1372,936836693155217457),(1374,8597223194669492920498),(1375,1139540462862344379),(1376,563012083009585200),(1377,188030649040918),(1378,76473450479738993235148974),(1379,1094445086584299549),(1380,1139544861982597307),(1382,1121502422503948460),(1383,136902151184556),(1384,576496490458316832),(1385,940939013525417482116043071517),(1386,1085490118025142441),(1387,1139544860908806301),(1390,378343605150040070),(1391,33853797224871843798065196),(1392,3911169165215450349574),(1393,105556874756128),(1394,65288746488181016082055303),(1395,1085497267535347881),(1396,106115221422141),(1397,1085473625619144864),(1398,8892402614600943927465),(1399,940909693458982192140555878460),(1400,940909693458729988909940834361),(1401,562985691509030944),(1402,70730536273674102713475241),(1403,1139543212648267957),(1404,9335169527061367455956),(1405,103366642786331),(1406,3039579),(1407,544757697290793403921059741836),(1408,8781713157805590683853),(1410,37480832969660159670714408),(1411,9335169527061367455961),(1412,113652604392412726822567977),(1413,139102986346675),(1414,1666456664482406450),(1415,1085473625686147217),(1416,76473561182725833286451372),(1417,1085498367919333552),(1418,22951952391),(1419,15772401839),(1420,133605830647955),(1422,1139544311555596466),(1423,183624683593798),(1424,190231215833114),(1425,222108463186019),(1426,990910679237238937),(1427,131945757810735),(1428,1103480874954039442),(1429,1630366294208208938),(1430,1135039059909247105),(1431,1071983720075436198),(1432,819750801304248454),(1433,1139516821147566234),(1434,6490886104587260206783943634550840),(1435,8707921672962651586720),(1436,1139544312159985885),(1437,1089975025887764626),(1438,8929066404872709161106),(1439,1139543212648243404),(1441,1058449279075721355),(1442,1085489570752233625),(1443,96718677800186443045756969),(1444,8781708649256550039720),(1445,188023401283666),(1446,4381525421720729461004257048363161),(1447,14228791343),(1448,7708107968796173888456230609363004),(1449,623994324130717185556325417147),(1450,1139539910891774106),(1451,1058452027854921882),(1452,9003105604188365086901),(1453,9298244509318174605513),(1454,9335137998014745485472),(1455,9335142504913780211913),(1456,1094477526137757862),(1457,71939646596776408078729384),(1459,8929061901822569136274),(1460,136905572950073),(1461,1121528814004502732),(1462,9187550532427432140998),(1463,1071984270166999257),(1464,1121502421899804825),(1465,9298280542513307295960),(1466,76171514204273961841959128),(1467,9298280542513911234761),(1468,132506923630797),(1469,891425033308082321392344514600),(1470,9335124487215729164461),(1471,1139541013624946888),(1472,1121523865061171353),(1473,11806479192865622130720),(1474,11806479192865622065184),(1475,76473745650164369345388712),(1476,1139539913106481325),(1477,1139547609687875765),(1478,8929070911221921120426),(1480,9335174024610325127337),(1481,576524531696156754),(1482,1121529912375042229),(1483,76473745663680669208248497),(1484,129204428857483),(1485,1139539913106366621),(1486,9187550532426760790115),(1487,16040943662),(1488,1071984270166999249),(1489,623997044361407791259610415304),(1490,9335137998014074421417),(1491,1121498024121827481),(1492,1139516821147615377),(1493,9298244509318174482601),(1494,626464157735231702525732356240),(1495,8892393620597372199057),(1496,9298244509318174679241),(1497,139104597278893),(1498,8781492453932971450534),(1499,1094478076094898330),(1500,1121529911972421813),(1501,6494033124652764766344),(1502,9335169527061702738093),(1503,9187559539076595622088),(1504,73450729886136926427529384),(1505,4206335084795594637352),(1506,616567590589369617628396077236),(1507,1612416770911297606),(1510,72541969292404120854429728),(1511,921139219441970303187357958226),(1512,1139544861915488429),(1513,8892389112049942503569),(1514,9335169527061300281544),(1515,139104597401805),(1516,139101174472872),(1517,1842034374364004401),(1518,6368958884011645846577117779017768),(1520,7870515857365493512154195773849632),(1521,297140974715045566830726447156),(1522,1396217601323360294),(1523,8892402627796627038377),(1524,900812295659192457),(1525,851282596369686674),(1526,9298276040561604960416),(1527,8892402614601480773792),(1528,1094477525197996179),(1529,106114214731921),(1530,1085489569477165209),(1531,5050891987012999979377404399992854),(1532,9335169527061703000269),(1533,1121523315305160857),(1534,626472622208523650349258932396),(1535,188024206589974),(1536,188024206590022),(1538,8965964399368870273158),(1539,190770770919446),(1540,563008781253165085),(1541,9335174020214627426473),(1542,1414216049263861810),(1543,1139547609419415733),(1544,1139547609822265504),(1545,9335174031760439369912),(1546,73450877464594764998754476),(1547,1139544312226742453),(1548,132504104632497),(1549,576493741612023834),(1550,9335146978823170875549),(1551,34760011780573319361937433),(1553,106115221495953),(1554,75264192533143952200892568),(1556,623997044361322215168565248160),(1557,98967926202513),(1558,9335173998769788362897),(1559,136904768463029),(1560,1139514622124163105),(1561,1117024664621359281),(1562,37783396502006285545832488),(1563,111611974123661),(1564,1558296054108479517),(1565,626471110792823555704424341674),(1566,16174948399),(1567,116009685147786),(1568,32038674276311596202786826),(1569,1085496717980688557),(1570,1058448728716075162),(1571,128453091245534903689412656),(1573,4868293345967603203093054270570632),(1574,309519165923712737481087778833),(1576,11806479223652350337056),(1577,94016834994283),(1578,1747432393037717551),(1579,14832697501),(1580,96718788228419618550841369),(1581,1819489987075645487),(1582,102816485294234),(1584,139104060350652),(1585,133605831155925),(1586,8781699644807752057007),(1587,9335110969817562489005),(1588,1058449279075868826),(1589,8892389104352958570671),(1590,1121502422503882920),(1591,8892380109250009637039),(1592,14564352146),(1593,114852565058373786924490781),(1594,1121528814138884313),(1595,9335151513212546416811),(1596,1139516820744831129),(1597,106115020071065),(1598,106114483200145),(1601,623997044324487282064853745838),(1602,626472924476781960265416843416),(1603,106115557032093),(1604,8117414157133615882380),(1605,139102986313901),(1606,111225898279994890608189457),(1607,1094503917571219660),(1608,1121529913046163637),(1610,106115557187752),(1611,103366643761299),(1612,14832722058),(1613,11585118287070851620893),(1614,15772475506),(1615,534854175943384603354314457224),(1616,1139543212648317132),(1617,8966135548799832473746),(1618,6125438744705404038538038238920710),(1619,8929066404873044705419),(1620,132502963740842),(1621,1040432681274695830),(1622,71939609680754869359984774),(1623,96718788228419618215272465),(1624,8892267485169968095368),(1626,75264561549111111076741142),(1627,576487143736950822),(1628,11437499272096421175334),(1629,9335169527061367193779),(1630,1085473625619234989),(1631,6369444173129812637842476311650351),(1632,1116998272919207993),(1633,9335174029561348759733),(1634,96718677547955175890878481),(1635,1071955679106121873),(1636,11585118260682304167978),(1637,108208048433055081740124230),(1638,1121502421832769696),(1640,9187564047075276095689),(1641,1139547611231699156),(1642,9335174031210683580598),(1644,1179695),(1648,1121530463808905385),(1650,517967839123357718),(1651,589329282504770922941376807086),(1652,562985691509047338),(1653,1425552),(1654,6826115059173484216454),(1655,8781492451183923945640),(1656,76171182126824894981734459),(1657,12618662923086179336214),(1658,9335169527061300076717),(1659,9335169527061367193780),(1660,824256600088977543),(1661,9298276039463032791218),(1662,129205167063215),(1663,1058470170803527855),(1664,132502963740838),(1665,4381495701185263034733794614706310),(1666,1071959527396843674),(1667,102816283992218),(1668,109420848037343917704527946),(1669,1071983720075149446),(1670,126456722677824),(1671,102816753819818),(1672,73148867591322213893497014),(1673,1071958427885191337),(1674,1042415336883305605417190965270),(1675,9335142475223409205418),(1676,14832787602),(1677,8781487944835316105354),(1678,9335169526511208620205),(1679,76473745573582834983436457),(1680,1139539913509036205),(1681,614092314973483457471097200792),(1682,130854300278953),(1683,130853696225424),(1684,1058470172212412459),(1685,1085498367650988208),(1687,9335137998015349260457),(1688,7627097172625338603273428251639856),(1689,183625623142470),(1690,1058470169796796554),(1691,1058473471284658342),(1692,100065222246447),(1693,73146948904731627220058258),(1695,75264598474125007253766312),(1696,16175194339),(1697,1121515066753458342),(1698,1139547611231781052),(1699,8486321992267675230262),(1700,53199082463666751790989448),(1701,869297544769216672),(1702,9335151511563211866284),(1703,626471413208682846405227020459),(1704,1071953480082858119),(1705,1071983716652630151),(1709,869297544567799968),(1710,76171182131347190804258988),(1711,1058448728514551943),(1712,138553297805468),(1713,1135029165378240668),(1714,1121502421899878560),(1715,131957099831405),(1717,1121528811319795872),(1718,623994626140594960057253593254),(1720,1071983716719779975),(1721,14228791441),(1722,1071953480082710663),(1723,1004399485672153223),(1724,1080934286293073968),(1725,132503232192687),(1726,1058470169796796589),(1727,130857521504425),(1728,1121499123901980838),(1730,1071985915675910289),(1731,134702725259445),(1732,1067475718978773158),(1733,13577348635934797389872),(1734,111225640025577860217970735),(1735,132503232192657),(1737,1139516821147680944),(1738,1135039612953878729),(1739,139104060244156),(1740,1121528814205984944),(1741,8929264559408224190609),(1742,1094484123408851079),(1743,74962293209714411527602344),(1744,9335174003719671251113),(1745,1085489570752692436),(1746,13423403159),(1748,1117024664621359272),(1749,71939572589096243238862982),(1750,133050571571247),(1751,1139544862318485692),(1753,13355929156955920621615),(1755,76171514199768713148104873),(1756,136902151209113),(1757,103915929870504),(1758,71939720365713015237370028),(1759,1139539913106628796),(1760,16174948526),(1761,869297544769044625),(1762,106114953126033),(1763,900812294585450633),(1764,65288783476248604570755208),(1765,1139545409590984885),(1766,5132063721736688653471193010454680),(1767,9298276039463032750258),(1768,73146875099735434166681735),(1769,1121523863517569184),(1770,74960522106096258035064984),(1772,999917878022512785),(1774,13356005721448724783151),(1775,7121253956603625078937),(1776,1139543212648005808),(1778,16175055023),(1779,824257699600760999),(1780,8781474436785414463660),(1781,72846562281881120793821344),(1782,196819561537574),(1783,14027415690),(1785,138553901154375),(1786,74962293209700666021634215),(1787,74962293218737002804281519),(1788,563009333223759931),(1790,9335169526511544410281),(1791,12953329680),(1792,106113677533265),(1794,9298276032309361516649),(1795,134156727894237),(1796,8892267487368991449233),(1797,96718788444595699669467183),(1798,16644964481),(1799,1094506113641406611),(1800,1121523862846480534),(1801,869295894427861149),(1802,134155989352568),(1803,1117024664419311718),(1804,76171182144862937689718954),(1805,13208904651218371756102),(1806,9335147006313444819122),(1807,190231753867290),(1808,75264635336085756714516649),(1809,199018786078762),(1810,132503701938349),(1811,8929061901823307538601),(1812,10201784459),(1813,133605830910133),(1814,1540297597712015382),(1815,1121502421430042769),(1816,130302598029450),(1818,103366643605651),(1820,9335137998014611202235),(1821,73148793799838467915735186),(1822,76171477315281164759933111),(1823,8633913996085943459883),(1824,1139543211641364653),(1825,623996742166819330510323900585),(1827,105563586494497),(1828,106115490054289),(1829,8965964399368870363290),(1830,9298253514860242010160),(1831,1630441619681263714),(1832,8965964399369407144070),(1833,842273747646120104),(1834,1094477526070411414),(1835,1089950282312196177),(1836,626472924476863033858091172009),(1837,842272097640358027),(1838,4722659247634971336729),(1839,106115288629368),(1840,842269349062525062),(1841,1121502422705234089),(1842,914334090999971996),(1844,113643749955257346237980728),(1846,1089995916675768490),(1847,6899906535768945041562),(1848,111834567592453643610619954),(1849,1094478076094898346),(1850,842273747041968275),(1851,842274297670353043),(1853,1094477526137757831),(1854,6899911046515666509959),(1857,1071957328440713351),(1858,1540297600731914262),(1859,139100906021032),(1860,1139514622124433576),(1861,139101174341789),(1862,5132063722038993922395282962063532),(1863,136903225057464),(1864,1121515614361501830),(1865,8892402616801242251433),(1866,8965959894120512315530),(1868,6125540257300004097690147737665578),(1869,85771571175457),(1870,76171182144862937689759914),(1871,131951059410991),(1872,1004403334030155945),(1873,1040432681274720431),(1874,8523238036351483216022),(1875,1121499123834757255),(1876,8781690634856765399174),(1881,235850747658262),(1882,16309346410),(1883,15503081578),(1884,614092313313290003285789638808),(1885,9298280542513239957673),(1886,999917877485445273),(1887,7626495532557135621407211329585192),(1888,106115221553305),(1889,106114684625049),(1890,11437499272096421175318),(1891,8375664084311025746090),(1892,105563586428961),(1893,136901614297260),(1894,1139513522210095258),(1895,1040454121281675399),(1896,824254950418882710),(1897,846779546028318867),(1898,792352656434416219274722344992),(1899,1917003),(1900,544755279439118145865691332752),(1901,1139547611231748280),(1902,102264245534767),(1903,10469466139),(1905,9150620988537844391975),(1907,28455182449),(1908,11806425149670160719904),(1909,11437247068317056942099),(1910,76171182144862937689743530),(1911,8855301948225745174700),(1912,76473745663680668939722921),(1913,594274090083935937877033230476),(1914,4464621008333423632416),(1916,1099011913835569335),(1917,1117027412326547608),(1918,1139547611231699154),(1919,1094478076094898315),(1920,563012083009323025),(1921,4381495706021814894946548746158214),(1922,747805852612901954708832616486),(1923,297140974715081595626671513649),(1925,6863017558368784269427),(1926,222109000056931),(1927,37783396502000237560561704),(1929,13208337187768711438383),(1930,1914089222441812010),(1931,136905573728409),(1932,1085498367919128721),(1933,563013732679901244),(1934,134702859387048),(1935,999917875270754449),(1936,122056328028305),(1937,1657386792259166225),(1938,133605830836370),(1939,1396207697397170198),(1940,1121529914053157073),(1942,1121529912375124149),(1943,999917878760439953),(1944,9187347838004714799261),(1945,534845714274322056791045767302),(1946,544971292731113504),(1948,990910679505698961),(1949,9335174032309187977361),(1951,1121528813266370720),(1952,122060555886737),(1953,1139547611231649980),(1954,4722884429816101527578),(1955,106115490029721),(1956,4612194960923368480800),(1958,1121502422705283232),(1959,1121518366965891229),(1960,61479310120983581885907971940762877992),(1961,9335174031210683621558),(1962,8781492453932971376686),(1963,11142099159290017587238),(1964,950361788171845811),(1965,1139544311153205436),(1967,9335137998013805895860),(1968,139104060145821),(1969,3506368),(1970,136905573802137),(1972,1071985917487882413),(1973,75264524673627467636146349),(1974,9187564047073665196177),(1975,11585037196439035723823),(1976,623997044361407791257462661287),(1977,139104060121269),(1978,130853696258094),(1980,9335174029561348661427),(1981,1139544311555612853),(1983,13429788193594314154028),(1984,508942496047685664),(1985,9335174029561348718773),(1986,544997684231667760),(1987,7261399777570449922909246547361830),(1988,103916131229862),(1989,127005405601927),(1990,136904768495769),(1991,923324245609709713),(1992,139103053684881),(1993,9187564038278176047261),(1996,1121528813870252205),(1997,203417436708914),(1999,130304678666394),(2000,8781690634856765448326),(2001,130853696225326),(2002,15972311079),(2003,96718677764131256539545629),(2004,133604757184693),(2005,1612345298024587311),(2006,1121528813870096557),(2008,869297544769151130),(2009,1049439880529387670),(2010,13872514559911175585817),(2011,76473450466225446849061040),(2012,4722659247634904252433),(2013,13577884581334226894896),(2014,1004403333962997910),(2016,1121530462130831532),(2017,9335174031209408135340),(2018,106115221528729),(2019,1884231),(2020,9150404794861318774800),(2021,6490985146439458115534816635379744),(2022,9150404786065225777184),(2023,105560699969583),(2024,134702188167317),(2025,4464630018281725943833),(2026,65289410679062857111486612),(2027,549710666078516559728883187848),(2028,37783396483980339681173563),(2029,1121528813870317752),(2030,8966158054153451397289),(2031,73148682903179255057121453),(2032,76171182144862937690120267),(2033,7674768860558251925640),(2034,9187523493234663153830),(2035,102815948316811),(2036,7674624745370176069768),(2037,10470252679),(2038,76473745411448850015985837),(2040,8966176069101917806726),(2041,134702188298408),(2042,12483518599),(2043,563013732679901276),(2044,544997684231733304),(2045,1121528812863299737),(2046,4381495706021261492624337325392006),(2047,66498779112442267255906444),(2048,8892402627795620307104),(2049,9335147005211651268781),(2050,6936818046012461826194),(2051,911161652310523858267926855728),(2052,8966135534505979953305),(2053,73450914551757487604048025),(2054,563016481593196636),(2055,1040455773703315625),(2056,129205167005742),(2057,1121529912375025817),(2058,1612345848115945519),(2059,1094478076094881946),(2060,132504104607790),(2061,103916399558813),(2063,126456320024634),(2064,1630361895557357615),(2065,7674768869354546372753),(2066,203417369460786),(2067,1666395090622832695),(2068,76171219038350535755800752),(2070,9003105606937009897652),(2071,224306345377817),(2072,222655064268806),(2073,1297062533420777496),(2074,109417121750045719400374346),(2075,7969817691493806317718),(2076,1121529913448865973),(2077,4722848400468722704410),(2078,990906280922316953),(2079,188029843685398),(2081,106114751733807),(2082,108203104088588605979025455),(2083,132504104607791),(2084,1139543762806513837),(2085,126453501706287),(2086,69823805015474982675021977),(2087,1121524965713928361),(2088,65288156192370657376403591),(2089,76473745663676820716421307),(2090,1089987120515678387),(2091,990906280922259601),(2092,869297544567718041),(2093,1080963428250927248),(2094,1085473625417654417),(2095,828762948696744074),(2096,9335147007963584495797),(2097,869297544030847121),(2098,846779546229506194),(2099,1139543209829400749),(2101,131956831289415),(2102,1139547609419407541),(2105,1121502421430018193),(2106,98967926177959),(2108,465519862336850895076083253388),(2109,1121496924475957398),(2110,76473450479738993033724076),(2111,9298212957725321977899),(2112,999920078052401309),(2114,1103514962096447634),(2116,8781690634857772146863),(2117,8855504605810728960144),(2121,70376462450714),(2123,132503030833169),(2124,7505115550093248009750285254524978),(2126,7674714824509750386828),(2127,122607359090854),(2129,130304208887976),(2130,1053939631262097546),(2131,8560307186325449662528),(2132,190223229730842),(2133,12953329711),(2134,1139547609688113333),(2137,7674696810111240904840),(2138,190771173670934),(2141,139104395559032),(2142,15385431337019995029586),(2143,136901614207129),(2144,702630269467648060),(2145,8929070911222122463402),(2147,130853293572142),(2148,52592258131882136448753690),(2149,235852425560090),(2151,132506050601113),(2153,833236304170287136),(2154,1085494517749383337),(2155,995394484165582994),(2156,869297543829495962),(2157,1080969475833340078),(2158,14832787611),(2159,139103120334993),(2161,3383488),(2162,136902150922301),(2165,132504104591530),(2166,4722911482202137485337),(2168,8486524694388450672815),(2169,106115087212567),(2170,101716906614955),(2171,869298094256513184),(2172,576496490391093277),(2173,9335097457919906816136),(2174,292766414593564689),(2176,3408064),(2178,869297543963803801),(2179,130307833176253),(2180,76473708761184222754242733),(2181,11142342363015744405542),(2183,6936818038314068230282),(2184,1139532765475348633),(2185,76473487305652255388516522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563008 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc4ef8e5d0f5d 0x202410f865305ce 0x1a141638b8c8d0b 0x3468b468582ca) (w 0x8ac1f387fd0d0a 0x80c6a287c303ee 0x322c34084d103fe 0x1d5c0ba8d3887cf)) (q (w 0x1a1622d8c390e32 0x32c13f892102e9 0x180c342879f0f6e 0xb9c19287c90c96) (w 0x1a0464584d10972 0x194c1228257001a 0x20a2342c3e70d02 0x1ed237fc45b04fe))) (q (q (w 0x27523e1cc8b09a2 0x1a1410f87c30972 0x1f32342cc8b07ce 0x1fd23e1c0ff06a2) (w 0x1d5c1d48f9b1246 0x12cc38f87190dea 0x8ac22d87090f86 0x12e40fb816102ca)) (q (w 0x322c325860309a2 0x3410f89df03fe 0x1a06340865305ce 0x80c6a281f71a2d) (w 0x1a1434087cd03fe 0x10f42c343e787ce 0x28d22c3c8070f22 0x2262340c3cd09f2)))) (q (q (q (w 0x2d340b3468582b2 0x418463b834c8f87 0x41923f0c3790526 0x25c07e88f70162) (w 0x3ec15d80f48fdf 0x6e470e857c8ffb 0xcfc13883f90fae 0x12d4229845b1642)) (q (w 0x30e4081835d181a 0x12e43da87cd0f9e 0x31a236fc7150dbe 0x25a126c24d1d0e) (w 0x23412690db1dde 0x2d7c84980ff16aa 0x87c3eb845b134e 0x25c739891c849b))) (q (q (w 0x5941f381ff03ee 0x59c0d587c28e2b 0x204e71a90648f87 0x1f0c3fe83790526) (w 0x12e4126808d0e2a 0x137426d84c909a2 0x21a126c16f09b2 0x3f4055811f00aa)) (q (w 0xb9c59a40558f6a 0x1f34081835d00aa 0x12e43da87cf049a 0x136426e84db09a2) (w 0x438c35286ed043e 0x1b7c3768cae80ab 0x1f3c3da821f0f9a 0x25c15f87ee823f))))) (q (q (q (q (w 0x3fb4195424d81fa 0x6ac15882d902ce 0x1c560d58e891026 0x1ff464f8929192d) (w 0x9340d58e890e2a 0x19e41158789023e 0x136426e84c909a2 0x49c1a7471580aa)) (q (w 0x49e07a87fd11ee 0xb443e481131225 0xb6406d87cb1aea 0x30c71a881304e2) (w 0x1f3c10f8679024e 0x349a089c24d05ce 0x9340898e89034a 0x44e3c48ec90cf2))) (q (q (w 0x4741d280ab1105 0x40c1ae86ed0d4a 0x1f3c08987cd0dbe 0x132425c86790f6a) (w 0x3b2410f84d909ba 0x15638a84d100aa 0x1f3c3e686df1255 0x28f2055c21f0f6a)) (q (w 0x1e2408f822b10d6 0x19e4018802d0052 0x1f3c44a805509a2 0x3b24016816e8227) (w 0x3b4c675411d89a2 0x24016816706fa 0x44c0b780310052 0x3b543ca411f80aa)))) (q (q (q (w 0xea4115886b19d6 0xb9c15e869f0dda 0x2c471a8c9701ee 0x19e4004811f06f2) (w 0x44c10f84d909ba 0xa40168031023a 0xfca058c05502de 0x23dc72982b101b6)) (q (w 0x4760b2837920ca 0x39cc5de8cf50e35 0x13641f9865301b6 0x74c1be90d707ea) (w 0xa4003811d02ce 0xc426484cd09ba 0x154089816f09a2 0x19e43688cea823f))) (q (q (w 0xc40b3837d005a 0x49e02a811302de 0x49c68b88d70655 0x4740b381d3023e) (w 0x132426880b1000e 0x44c26c84dd099a 0x5bc01483f50062 0x33aa014c7cf00aa)) (q (w 0x13a40b388a50f7a 0xa626e8029085e 0xe1c1dc83e71355 0x1f5a02ac00d02ca) (w 0x1b5450d8751156a 0x2b9c3e68e0d1dbe 0xd5c334866b1352 0x26543ec89ab05f2)))))) (q (q (q (q (q (w 0x1f2c3d084b902ce 0x42d461c40b1801a 0x17ec4bd84530f9a 0x1f3485e870a8227) (w 0x1f5c22d86d517fe 0xaf43ec849b0226 0xedc173831d0562 0x1e843e580b10706)) (q (w 0x340c884b90f6a 0x44e4e3808c8163 0x132426880550161 0x136426e84db099a) (w 0x2d543e640558052 0x269c84980ff0206 0x1ed40b387d708b6 0x15410f84d10972))) (q (q (w 0x1f6460587ca8163 0x1f54213830505e2 0x1f5c22d89a7174a 0x12e405887a10f9e) (w 0x391c10f84cd0992 0x2c6268802900aa 0x2ce43e488c30fa1 0x13342648ba50a66)) (q (w 0x1f6418280ab0936 0x391c3d087cf1816 0x19e426880550052 0x269c5598838823b) (w 0xc140558299023a 0x19e460587d90936 0x1344723821f0972 0x1543e780290f42)))) (q (q (q (w 0x17ec3349034823b 0x114c39e82710c02 0x269c1ff8a0313f2 0x235a08fc4b90fa6) (w 0x1f43e841278aae 0x2ac08f8b3903a7 0x4744aa81910f96 0x136433c81270fb2)) (q (w 0xa402a8e47043e 0x82a08ec16f09a2 0x2d540ea8c67083e 0x47e1be86790b32) (w 0x1cf4301903511cd 0x1f4c1ff8a031072 0xc14055837d023e 0x87c26486790936))) (q (q (w 0xa43d084d11c8e 0x2aa08fc0550f9e 0xb9c19485032006 0x235c4578cd30a96) (w 0x4740b3811f0fb2 0x1364264867902de 0x134401480551c8e 0x18644e640b18162)) (q (w 0x47e31087e0823b 0x36bc3108b5f1129 0x109a093c0b109b6 0x1f3c3e587d505e2) (w 0x15472384b90f42 0x49c08f84d10052 0x32da08fc0b106f2 0x5a43e48ef30f16))))) (q (q (q (q (w 0xb940dc81db00ce 0xa2c409834d116a 0x13342688127023e 0x15410f84dd09b6) (w 0x47e058837902ca 0x49e42c871d1c3d 0xb442c189990fd5 0x9c410f8cc11976)) (q (w 0x9344928c0e849b 0x3fc76683510372 0x87c33b86dd024e 0x49a126c19106f2) (w 0x9341458ecd01fe 0xa402a821f09b2 0x2d6208fc11f0162 0x2c41bc811f0c42))) (q (q (w 0x303c17380aa823f 0x15472384d90cf2 0x47c05884d10052 0x1f6418280aa8163) (w 0x2c472387a10f9e 0x13440148055023e 0x12a47ed40298cf2 0x2ae6b9905680ab)) (q (w 0x2882058c44f20ad 0x1e2487e8c1b0456 0xd7476f821f0cf2 0x47e3e787b50f9a) (w 0x1a7c126c49b13dd 0x42ec0588e470f42 0xa433c85f511aa 0x47c22787cf043e)))) (q (q (q (w 0xcae0e18c1a85b3 0x363c3e48af70fa6 0x87c01482d904aa 0x1ed43e6835d1dbe) (w 0x1f5a16cc11f0f9e 0x5b422e80730506 0xb8434680c30d6a 0x30b43ec896f0606)) (q (w 0x6ec1d182e70552 0x1bd439f82710382 0x1e0450d8c1b1c8e 0x3b7c10f8f810cee) (w 0x47c3da87cd06ba 0xb643ea87cf046e 0x17ec3108cc682db 0x3ad41ff84b708a6))) (q (q (w 0x87c42c871d0cf2 0x88c58e8c2a8383 0xd8451a816909ee 0xa0e3e887d50fb2) (w 0x294c20d90ad071d 0x3f1c1418f43145e 0xb6408f86790382 0x1dfc3978859142a)) (q (w 0x306c0dc8a1b04e2 0x1ed43e6835d1dbe 0x5b43e4821f0f9e 0x39b42c0411f8052) (w 0x3d1425b87cb07f2 0x47c3eb8e1f08b6 0x5b438e81b90f92 0x87c33c88591836))))))) (q (q (q (q (q (q (w 0x1ed43e6835d1dbe 0x278c0b3411f8f9e 0x26320b6c59115ee 0x1a740c8833d06ae) (w 0x141c38f87191a2a 0xa4824816d1c3e 0x1f343eb827f08b6 0x38320b6c00d0f96)) (q (w 0x280c0c8833d21ca 0x1c644638d150d3a 0x116c70f85070e3e 0x1f2c3e687d704fe) (w 0x41340b341c1801a 0xa40ac842f0d0a 0xd0424e84b68507 0x64468a86e30e32))) (q (q (w 0x116c00686790506 0x2fdc0b3428384fe 0x165c3018627131e 0x19cc3388b7d0322) (w 0x38341ab83f91b72 0x1c74501833d096e 0x1d6c3ac87550d3a 0x70414184f7204e)) (q (w 0x116c014867902da 0x1f2c3e687d704fe 0x180c609416d801a 0x1d54168817505ce) (w 0x1f64389870b0dba 0x1e840c88fd3091e 0x1f2c3e6827f08b6 0x6b43b180968383)))) (q (q (q (w 0x59c5f983211d86 0x564217868509ea 0x3401481c1130e 0x3b7c0b68fc70fae) (w 0x266a141c11f0f9a 0x1f5c3e98e1f15fa 0xa0c2178a0a85b3 0x1f4428282d90382)) (q (w 0x1f5c13f816d1f8e 0x47c00687cb0cf2 0x3d7a0b6c7cd1dbe 0x164457b8a69135a) (w 0x40543e441c18052 0x1dfc03e872f098a 0x26543ec8e0d0a62 0x138c26f889902ce))) (q (q (w 0x1f54014800d0f96 0x2f5c30188468507 0x124425489eb0fb2 0x1f44014815909ea) (w 0xd060e087d5018a 0x38340b38ef11ac9 0x12442708a091132 0xa0c1a081910052)) (q (w 0x3406287d10382 0x13d46428534871f 0xa41418341071e 0x70406287d1001a) (w 0xd5c57a90c88383 0x19c4816858302ce 0x1f34006866d1766 0x2b9a141c7d30c1e))))) (q (q (q (q (w 0x1d1c58a4341935a 0x2c840af89a3097e 0x1c7413981c7037e 0x216450d8c1b142a) (w 0x59c0cb83411c1a 0x1f341ab83870cce 0x1f643e9800d0f96 0x92c69283b4838f)) (q (w 0x1674749438f8cf2 0x70c4cc8e0d1832 0x1f3433c838f0f92 0xa433985830fa6) (w 0x1a141018dd4871f 0x19cc1c7816707cf 0xa0c30c861f038e 0x183c0e087d307fe))) (q (q (w 0x1ed43e68edf02da 0x47e08f800d0052 0xa4339800d07cd 0x7064c7811c82db) (w 0x1b844b2895102e9 0x13ec5c941c78eaa 0x11b424a88ff0507 0x1a443908729098e)) (q (w 0x12cc1fd84010d12 0x324063845b096e 0xae45c88166871f 0x9c433887d905c2) (w 0x17c438086030c0e 0x1f4427d83cb0bd6 0x87c22d88ff1802 0xcba1f3d02f001a)))) (q (q (q (w 0x19c417082e50572 0x2f3c30182710c6a 0xf3427d85eb0be2 0xef41fd84b1163e) (w 0x1a4c394875f07ce 0x2e6c1c781072062 0x45c01486570fa6 0x30c10f845b023e)) (q (w 0x1c1c3d080c9018e 0x44043aa871d142a 0x42243e4432f801a 0x2c7c20b83c912ce) (w 0x1f2462d83a2871f 0x9e417088a705ce 0x11b44148271066a 0x1f44390838f098e))) (q (q (w 0x41c81884f90d12 0x25b470f85070672 0x1bd4197856107fe 0x440433b873d0eaa) (w 0x47c08b86790cae 0x1f3c10f87d708b6 0x32406380c3001a 0x9e638e87070f42)) (q (w 0x18941e3850716d9 0x59c5d984d51736 0xf247e38b9120da 0x2ffc24787d90922) (w 0x216413c8a151d0a 0x1f5c22d800d043e 0xa433c87cb0f42 0xdb43ec4279823e)))))) (q (q (q (q (q (w 0x2ecc5178603065f 0x180c30c832e8673 0x27f47e3848e865f 0x239c2fb8a6708a6) (w 0x1f4c1ff856709ee 0x160c00691010e7a 0x1f621b6c0290cda 0x3140e08fc71c5a)) (q (w 0x25221b6c36d17ae 0x1f540e087d9060a 0x3144a98bd70fa2 0x259c3e4438f8052) (w 0x1e5c1c787d31bd2 0x19b42c1836d0186 0x20bc19c8167065e 0x1cf442c877f142a))) (q (q (w 0x34880821f0f9e 0x23bc33c87cb0f42 0x9e6014811f04f2 0x3d0c00683891355) (w 0xa4477838902a6 0x1eac4c8881c865f 0x5a46c487c912ce 0x1cf436e882f05a6)) (q (w 0x440433b877f0b06 0xe3430189390ce6 0xa45d98a2f1736 0xcbc10f82791302) (w 0x26443ec4339823e 0x24e43bf882f0f42 0x102c1df436d843e 0x18542a4875d1522)))) (q (q (q (w 0xf241ed846b0a56 0x140c229848f0916 0xdb4301902d0bf6 0xb4c138827302d2) (w 0x19e432b893913f2 0x19dc36e85e3058e 0x260410f8859142a 0x15341e48e5886db)) (q (w 0x40b42488503091a 0x28541b68619139a 0x2604163867910b2 0x165c0e0436d843e) (w 0x2e921c7c02914a6 0x74a1dec59114d2 0xdb41c787d9043e 0x23bc19c8167058e))) (q (q (w 0x9e408f832f0052 0xce40b3836d018a 0x47c01488ef065e 0x9fc3eb41d384f2) (w 0x24e4197c21f13f2 0xce60e982791302 0x54c1db8eb90ce1 0x47c01483390712)) (q (w 0x13d219cc279058e 0x6ac636436d8dd6 0xe240a983b9076e 0xb9c197438f9d16) (w 0xbc43d743bf9302 0x1d540ba87d687b7 0xe3c0e982792202 0xf9e301811f0672))))) (q (q (q (q (w 0x28546798bff07b5 0x193c2488859065e 0xe3c10f83e7077e 0x9e44c081d30672) (w 0x1a3a0e9c7cd023e 0x74c3bb8e8b085e 0xac0b34279823e 0x27c104806501ea)) (q (w 0x4440998139000e 0x18bc4ab83c50172 0x2eb403080aa865f 0x74c0a680290272) (w 0x276c4224339823e 0x3c427a8423078e 0x6cc0d28d2b0672 0x19e40b083150356))) (q (q (w 0x87c08f81d3029a 0x187c301867304f2 0x33aa078c0290ce2 0x89407683bf810a) (w 0x428c10182090272 0xcbc33c80f102ce 0x47c0e9814d0ce6 0x33aa076c0290ce2)) (q (w 0x80c0fe82250156 0x47c0e9867909aa 0xa4338861f0ce6 0x10ac7fa813481e3) (w 0x14ac2d484a707aa 0x1bac0d7824f09ea 0x33643e4817f044e 0x47c0e9814d0cf2)))) (q (q (q (w 0x328a1edc0290ce6 0x118c1ed85012016 0x74c0a68bad015e 0xa4338861f023e) (w 0x37a4075836c87b7 0x328c67586791da2 0x2eb405784630a06 0x3c40b383db0c3e)) (q (w 0x5343398671065e 0x3ae014811f03a6 0x30dc03280490b01 0xd821b6c6cb026a) (w 0xfce16f83e782d2 0xc7fa80650269 0xc41f980fb01b6 0xdb42f989eb078e))) (q (q (w 0x1cbc07585910b2e 0x9e410f86790efe 0xf6c5d680af0c3e 0xcbc07680f102ce) (w 0x74c0a686730ce2 0x21a075c029023e 0xdb621180ed8856 0x59c075802b0156)) (q (w 0x19c4197861f01e2 0x74c0a680290ce6 0x2c42d440eb823e 0xe340a6802906da) (w 0x3c60e9802b023e 0x29a40558d731fc5 0x47c0a6802901e2 0x21a078c1d30056)))))))) (q (q (q (q (q (q (q (w 0x47c0a68061088a 0x9b2197c1d30056 0x1f643ea87d11f8e 0x20cc3e483bd0f96) (w 0x6ac0d980db1aea 0x30c05182e7062a 0x2e407a848301fa 0x2ac4f583c30c3e)) (q (w 0x19e401580f1065e 0x47c0e9814d0052 0x1e0421e8c4681e3 0x1f543c487d1147a) (w 0x9b610f87cf0fb2 0x255429788e90f91 0xe8c7dd83c900de 0x1c1c37a8907086a))) (q (q (w 0x19dc3c0843d07fe 0x1e2475a8a3d10b2 0x9b43e787d90faa 0xe8a197c279043e) (w 0x25bc7e6807780ee 0x87c03787c915aa 0x1e2433b86f50f9e 0x3c419783db843e)) (q (w 0xe341ab827902ce 0xf6a078c11f01d6 0xcbe075835704f2 0xcbc015844f1961) (w 0x59c08f81d3029a 0xcbe08f80eb071a 0x6cc0d28da51a6d 0xf0c05c80fd01ea)))) (q (q (q (w 0x60c0c28f3287b7 0xf6c5ea89db034a 0xa44c384f50cf2 0x61608f81d3029a) (w 0xfbc015876317a9 0x120c051846487e7 0x9b21fac0b901ea 0x234433383f51ae6)) (q (w 0x13d41f981850a0a 0x5340148679130e 0xcbc075811f03a6 0x4c20c2c0f104f2) (w 0x29615280a50136 0x28543218a99140d 0x1824497426d90b2 0x26640df8175019e))) (q (q (w 0x1f4c3e58105020e 0x1f343eb87d91c3e 0x29413680c31086 0x108c21584f50922) (w 0x2be454885830782 0x53401486790c5e 0xcbc10f811f03a6 0x9e48808755118e)) (q (w 0x3c40c28507032e 0xc548078844814b 0x180c228802b01fa 0x128405c8a9109ea) (w 0x141c05283c3078a 0x74c0a68029030a 0x3c413c821f023e 0x3ac1c68167065e))))) (q (q (q (q (w 0x18ac19c40a5823e 0x5941c580b70ce2 0x3ae08f81d30052 0x108c1e38ba706d5) (w 0x53425484f50ce6 0x19c4312811f03a6 0x3c607580a50052 0x440407f88c71c3d)) (q (w 0x2e6c1048135020b 0x9e43398f4301e2 0x53401480eb014a 0x3f02078c11f03a6) (w 0x2fec1ca41858cce 0x59c25484f5064e 0x87c0c2877f0e5e 0x3ac05284a904f2))) (q (q (w 0xe340e9814d0052 0x1e4a052c11f01e2 0xf34686906b1e46 0x2084791879881d7) (w 0x14543e840f19012 0x116c414848f059a 0x3cec05680eb01e2 0x360450a872f120e)) (q (w 0x6a442c877f0f02 0x194c301821f0a5e 0x2fec7fd89cd1a3e 0x3ae01480a5064e) (w 0xec18b8fb30ca5 0x1f5a01dc34d171a 0x180c88087551f36 0x49a078c271139a)))) (q (q (q (w 0x29466c87c903b6 0x54479c411f843e 0x3c41a780ff023e 0x3f0c1bf838f0076) (w 0x2e2c0b389cd0c4a 0x49a01dc029014a 0x36fc65a40f196fe 0x47e3128667078e)) (q (w 0x1f3c7e383b10749 0x19cc1ab87a10fae 0x64450a86f5023e 0x6a46c088590cee) (w 0xa40d9854d0aae 0x47e723821f014a 0x1f5c0c2cfc70ce9 0x116c5ce85ea83a7))) (q (q (w 0x1d5450a87d703a6 0x180c33c910110b2 0x28ac0c8821f139a 0x59c07589cd023e) (w 0xa40528b8b1f86 0xc8c68f403b8076 0x47e3c3885881d7 0x9b63e4878b15c5)) (q (w 0x47c0e0836d044e 0x19c467081911862 0x6ac0d881a50cda 0x19e41738647062e) (w 0x294075821f0052 0x47e25484e10922 0x3b6c60990530a05 0x706052861919a6)))))) (q (q (q (q (q (w 0x21640c88a150c85 0x9e62a681a91b02 0x216450a8fc70835 0xa9605280eb043e) (w 0x29344c785970a0d 0x9e42528679054a 0x12a408f849f0382 0x294075821f0922)) (q (w 0xb3627b8888854b 0x12a413c84a5149a 0x15e410d432f8922 0x64483d82710686) (w 0x216450a86430186 0xa94339832f0a0a 0x19e413c864d0c06 0x294075821f0052))) (q (q (w 0x47c0e084a90922 0x59c075803b093e 0xee05280291716 0xf6c2e18fd112d1) (w 0x415c0ab843701fa 0x336425083c50052 0x3a9416f8bd51c52 0x14bc0d9854f036a)) (q (w 0x60c01d821f014a 0xd5c77487ce81d7 0x18bc27a86710276 0xf544e483c307c6) (w 0x87c34f86ed0052 0x3ac73b8008823f 0x2940c18d370366 0xfb4044878a81d7)))) (q (q (q (w 0x6bc0da85590b8a 0xfda0e0c21f0a5e 0xbe017808709c2 0x1e2c76487790b0d) (w 0x9e610f869f0e92 0x120a017c44b005d 0x415c77980bb09c2 0x10d411b8d0c8177)) (q (w 0x2f5405d84370b8e 0x199c0e08279005e 0x11941a8835706fe 0x1c4a383f90096) (w 0x107408485810b06 0x47c07585050af2 0x1f247b187070cf2 0x87c34f874912c6))) (q (q (w 0xa405281670076 0x87c7e785c681d7 0x2340a880668383 0x409472b42798112) (w 0x210c3cb827104f2 0x10dc00180170036 0x171413c878a854b 0x34dc29781af036a)) (q (w 0x160c0e08437054a 0x87c33c84070afa 0x13dc0c091010eaa 0xa9600181090a0a) (w 0xa941e083c517a9 0x59c4b187c901d6 0x87c34f8749014a 0x3fac59e40eb8076))))) (q (q (q (q (w 0xbc66c42a5800a 0x70219cc54f065f 0x2f5466c80bb086e 0x160c2cb86670672) (w 0x11c4a387230a0a 0x19e42328b3d021e 0x47c10f869f0e92 0x3ac889837f054a)) (q (w 0xa40b389630f92 0x3bca023c03b014a 0x199c24184df09c2 0xf1420380670afa) (w 0x2941bf80290cf2 0x38c42a7802e8177 0x2ee05d8af917aa 0xa404c80a719b2))) (q (q (w 0xdfc01d89630f92 0x1c0848505014a 0x258c01480ba8673 0x1414052837f0076) (w 0x40946d640bb8212 0x9c4054809b0176 0x42427b833906aa 0xa9408f8047000e)) (q (w 0x1d54075911306fe 0x59c4b187c92202 0x1f5401d80a50052 0x341ba9112808f) (w 0x29401480470177 0x6bc21b8278808f 0x293468581c1002e 0x1a7c3a486791092)))) (q (q (q (w 0x36343e84017843e 0x47e77187cf01d7 0x5c3e780eb0fb1 0x1a7c3a488d902d2) (w 0x87c33b86cd19b2 0x15c431783c30faa 0x19cc33885830b2e 0x59c4b187c903be)) (q (w 0x11c0dc80a50052 0xb7c4b740178076 0x87c11b83a305ce 0x1f5446c81690f9e) (w 0x1b3400b83570686 0x1a7c33b87c90dda 0xec0b38963043e 0x5e02381b9014a))) (q (q (w 0x5c1ba843f21ed 0x2940b38963008e 0xedc0ad8268802f 0x47a023c0a51b26) (w 0x23640b4855f05be 0x1f243a486cd0faa 0x11c10f869f0cee 0xaf40dc81db0ae2)) (q (w 0xde42c18671069a 0x5c0b1895d1616 0xec05280290cf2 0x6e410f885a802f) (w 0x19c45fe85831096 0x1a1c3e840478ce6 0x1bb43ea8fcd11ea 0x403c3e8411f8d3e))))))) (q (q (q (q (q (q (w 0xac21b80fd0f0a 0x4ec7238ec909ea 0x47c3e741c1843e 0x87c28381c1023f) (w 0x1f4c71187d306ae 0x49a0e0d1010e7a 0x4141aa4269843e 0x388a0e0c1c10372)) (q (w 0x3fc1aa81b9023e 0x440439e821f024e 0x1204548411f86ae 0x70427a8d73088a) (w 0x47c764813b0052 0x706052837f0fa6 0x137c58380ed13d5 0x391c764802b0382))) (q (q (w 0x59c3e9811f0276 0x294023837f06f2 0x3b601d80170052 0x3cc52680c30e21) (w 0xac04781ab035e 0x111c3e740f38a0e 0x23dc0798ec9023f 0xf041e2842b095a)) (q (w 0x137c2708b070b52 0xde40b386790922 0x294023835706fe 0xec00b821f0052) (w 0x87c08f40f381da 0x74a0e0cec9023f 0x1f3c3ea8fcd0d0e 0x216450a869f0dda)))) (q (q (q (w 0x3e043e74279843e 0x6444a187c90faa 0x55c13c80c3054b 0x30c415243398276) (w 0x3d2152c0c306ae 0xa9606182a50056 0x3f405083151675 0x9e21b5c02b01ea)) (q (w 0x1204152836b1862 0x13d46b984451522 0xd0c07981c10672 0xde41bf816701da) (w 0x5c052804706ae 0x3c2023c0290076 0x2c2c76680ff1c1a 0x34445fe83c1078a))) (q (q (w 0x11c0068abf06ea 0xec0528029002e 0x22ec1298d22802f 0x11e006867914fa) (w 0x43dc1da84e315d9 0x19e40eb8b0b04be 0x226c02340ed8052 0x2ec0768a7d1176)) (q (w 0x19c401d8017014a 0x27f410d40478052 0xd345c6816704e2 0x180c28380a51096) (w 0x5c02380290ce2 0x1f4c339858318a6 0x11e023821f0052 0x2c672380b11d91))))) (q (q (q (q (w 0x3f1c3e88fa507a1 0x2c47e6877913fa 0x19e43eb87cf0fa6 0x59c10f83570a0e) (w 0x11c1bc837506fe 0xa400b8bf9014a 0x8ac0ae40478076 0xd5c1bf80b11a5e)) (q (w 0x87c33981670a0a 0x38e42c88ca115ee 0xa400b8bf9008e 0x3f3200bc03b014a) (w 0x8ac749861f13ea 0x2c410f83570ef2 0x5c1bc81670cf2 0x2941ba837f0076))) (q (q (w 0x2941ba87cf0052 0x1f247ee8fca808f 0x4354173844f1b7a 0x1de437a822b074a) (w 0x11c3e785030cee 0xec33c83bd0162 0x59c1bf8357002e 0xdd410f802906f2)) (q (w 0x16741a04047814a 0xde40b38047078a 0x36741ea4047814a 0x2d840d9852a8163) (w 0x1cb41b040bb8306 0x1bb477487d481db 0x5a40bd87c901da 0x2c405d90d305be)))) (q (q (q (w 0x2c61e086790532 0x1f240ab88f91a91 0x33041218ee91f92 0x19e41d283a71046) (w 0x87c1bf83570076 0x68c0d3804706ea 0x2ee052837902ce 0x87c1d28ee91045)) (q (w 0x255473487d081e3 0x1bc441787d90faa 0x3f32079c21f01e2 0xdd410f80470162) (w 0x5c1ab837902ce 0x25ba058c0a50076 0x1f6441c82e71fba 0x20dc3e841c1843e))) (q (q (w 0x1dfc41787d90faa 0x13d4248821f0382 0x2c409d8ec91ae6 0x59c1bf80170076) (w 0x11c052837506f2 0xa43368603078a 0x2c605283750f9e 0x1e0439f87271d69)) (q (w 0x199c47384f70a06 0xf1405885830b2e 0x2941ba821f002e 0x3b43f189328163) (w 0x69c07e813b02ae 0x35418a8b6102d2 0x26e42318feb08ea 0x14042b8846f0146)))))) (q (q (q (q (q (w 0x27d429988431df2 0x3ad407540ed8532 0x1bcc48387d90faa 0x3f1c70d40eb81e2) (w 0x69e3ea87d901e3 0x15842c180eb2021 0x199c05885a901da 0x59c1ba821f008e)) (q (w 0x5c1ab837f06f2 0x17ea075c0a50076 0x88c43180fb187e 0x76c47c8a571a26) (w 0x171a0e0c02b0cf2 0x7043e441d78d32 0x25bc0eb822b046e 0x27ac82b84370faa))) (q (q (w 0x3ac09d8e471d92 0x160c33385a901da 0xdfc1ab80170076 0x87c014837902ce) (w 0x2c402380a506ea 0x391c0558ec881d7 0x33044f58fd481db 0xb9c051809d1476)) (q (w 0x417c05d81b68383 0x1de411583c70062 0x19dc37a83a505ce 0xd5c10f837902ce) (w 0x5c0758a6901da 0x2941ba837f0162 0x3f743d140bb8052 0x1804281854f0176)))) (q (q (q (w 0xf1c43180090382 0x19dc37a83a505ce 0x87c01d837902ce 0x3ac53480ed06ae) (w 0xdd41bf80b1002e 0x210a05dc029014a 0x6de3d18e290532 0x2f3407c890b01b5)) (q (w 0x6dc4f580ab0062 0xf1c05d80070182 0x19dc37a83a505ce 0x11c01d837902ce) (w 0x29a40768357043e 0xdfc058801701d6 0xc601480a506ea 0xb9c0188e7b1f99))) (q (q (w 0x87c33b86f5074a 0x3ac0588a6901da 0x2941bf802906ea 0xc601d801706ae) (w 0x367405dc1b3065d 0x31143e480f31cf6 0x3060018feb00ce 0x6a4362802f0fc5)) (q (w 0x6e405d8b6102d2 0x3547148e7500ce 0x87c29988430f92 0xbc0799010805f) (w 0x33aa017c0c107ae 0x17cc01780ab12c6 0xf1c0188a650a02 0x19b4534860301da))))) (q (q (q (q (w 0x5c01d867901d6 0xde40b3837f06ae 0x11c05283750052 0xdd43e7402f8162) (w 0x2ea2017c02f014a 0x43b2018c0a504ba 0x126c69580479c1a 0x3b0c1da87a10366)) (q (w 0xec33c8a010fb2 0x59c018861f0c06 0x5c01786710c42 0xc600687cb0052) (w 0xb9c4b78e95176d 0x3ad43ea87d1129e 0x204c42140678fb2 0x2d3c18840b18532))) (q (q (w 0x19c3e882370276 0x1f243ec8eb50faa 0x15842c881df03b6 0x19c430f80310f9e) (w 0x5c01786730b06 0x19e01480a50076 0x2ee1a685f30881 0xbc33880a500ce)) (q (w 0x12da033c0170052 0x20e44fc88c7090a 0x25543e583ff2202 0x3063e9821f0fb2) (w 0xd4407f834d04e2 0xa401786710c06 0x29401d803100ce 0x3ae21e8c8c8077)))) (q (q (q (w 0x19cc10f858310b5 0x6e401880670052 0x35d2018c02f0076 0x2c460e8e510356) (w 0xc414c8843182a 0x19c4310816700ce 0xa433c8017005e 0xa644364017814a)) (q (w 0x29400b851f04e2 0x5b4060402f8052 0x180c2d18d111e86 0x9c45c48e411766) (w 0x19cc7cf80ff0a3e 0x29400b802906fa 0x341344017805e 0x7f41a880ff1712))) (q (q (w 0x171a014c37d0ce6 0x2bec414402f846e 0xdf4018c45b2126 0x180c006821f0972) (w 0x3fc849403b8052 0xdf401d887706a2 0xa4006821f0972 0x7f445840298fae)) (q (w 0x39cc77f8bb71c1e 0x5c1be80290cf6 0x804043826a8053 0x19e18c8aa68077) (w 0x29610281fb1ce5 0x116c5ff88c91871 0x1ec486f879a8163 0x2dda060c13f0282))))))))) (q (q (q (q (q (q (q (q (w 0xa4c87b40ed8bc6 0x352a079c34f06a2 0x3d5c34640f9863a 0x4fe17482ef18aa) (w 0x144a0a0c0cd1dd5 0x22ba0b6c1a10336 0x3d6a0cdcf430b42 0xb2437e41a189a6)) (q (w 0x1a7c4b98cb70dda 0x193a0dbc35f0386 0x13e43fb41c190ea 0x351c3f542438ff2) (w 0x66e517819a84d3 0x16bc2c88b011941 0x28cc24382d284f3 0x13fc39582ed054b))) (q (q (w 0x1b743c0883f0a26 0xdbc80b42ed8cee 0xcbe1b78aa48623 0xcbc0b38ef11b41) (w 0xd067f084b08673 0x37da1b5c02520a1 0xafc09a436d8b66 0xe2e8528a44857f)) (q (w 0x1f4a1c7c1c512e1 0xec63e883a79336 0xb8c17281b31ca5 0xc147fc87d487af) (w 0x193c24083c687b7 0x285424543f39d1e 0xfde0028dd087eb 0x3c9405380a31ca9)))) (q (q (q (w 0xa5a1fdc299139e 0x5c86f4297843e 0x106e0b18988882f 0x197a20ec7b915a1) (w 0x1c0220fc3a30b7e 0x35f470c4427897a 0x1f6c51687d48857 0x1f5462687ce885f)) (q (w 0x154c5f38652887f 0x1ca430582828883 0x10041ff869113b2 0x10062dc90888507) (w 0x22b4776832f0a09 0x76c2db8cfd04a6 0x2bac0d98166888f 0x32a222ec3bb1342))) (q (q (w 0x1d84309446b839a 0x33a45ed85e5090b 0x1cfc2c28cc90ad2 0x3c6c33b869d1dce) (w 0x2f6c242448786be 0x17945f185c4890b 0x33242b48ce9090e 0x1a74773873f120e)) (q (w 0xd7c78d846d0cee 0x121e2c28df90826 0x104c24383df156d 0x1bf456085c505de) (w 0x19dc37a8ee7120e 0x37e41af8f1b08da 0xdfc73943df8b0a 0x11ec02f8b10890f))))) (q (q (q (q (w 0x13c45568d7302fa 0x3c3a0bec4d1002e 0x11544b641bf837e 0x16dc21544558976) (w 0x27444c7442b83b6 0x3d3487b447b89de 0xeec0d88d48893b 0x8c41808aae8943)) (q (w 0x12fe6f584f0895b 0x213a263c12b01f9 0xbe416944d3882a 0x343c425864c89ab) (w 0x126c558451383b6 0x14ce0ed884a8a3f 0x2c5a29acb131b2d 0xa468b4549802e))) (q (q (w 0xac4453454f839a 0xbfe0ac82fe8ab3 0x2b422afc3c1150d 0x15e61cb821f0c6e) (w 0x1eea2c0c00d0f9d 0x11642f845878206 0x1d0c34486bf04f6 0x16fc2c78b050e82)) (q (w 0x10400781f3033e 0x20fc5258cb707ba 0x104450187550f02 0x1ba2007c4f9151e) (w 0x3c6a020c11b0232 0x16cc3e441198c0a 0x9ee3828d328237 0xf760cd847311ad)))) (q (q (q (w 0x2e0a22cc4d109dd 0x140a239c35f15e2 0x18647e181c117a2 0x706796800d07ba) (w 0x1f222c7c6d71d89 0x33543eb4599a1d6 0x16a600b867a8b43 0x25ea2f2ce8d1a99)) (q (w 0x6941a481670c42 0xf9411282271202 0x1f22fac375076a 0x343ec87d11c1a) (w 0xed46a686191136 0x16e42d98cfd06ea 0x3d0c86e8efc8c0f 0x18240ac89108c13))) (q (q (w 0x24b430381cd137a 0xdd41dc83b5001a 0x18846a745f58bea 0x92c1228167065e) (w 0x9161ba85f504a6 0x94c1ba85491a99 0x9147068126865f 0x3fc313853304a6)) (q (w 0x59c19782b7069e 0x3792093c3750496 0x76c2f2832f802e 0x49c1da88412186) (w 0x49e1228375001a 0x91409381cd1a2d 0x301c2594127801a 0x3fac01990fb0792)))))) (q (q (q (q (q (w 0x40fa122c4b901fe 0xcc3ac90fb142a 0x34ec13880050bde 0x64422d82451166) (w 0x1914192815302b6 0x180c55f8cf7076a 0x21dc0fe90f703ee 0xdd400687d71a2e)) (q (w 0x3752019c16102ca 0x3443b81f70c32 0x11c3e5424586ea 0x1f6424d87a10fb2) (w 0x11e30186190f42 0x373477e83dd0a05 0x118c00684e7008e 0x9141ba8c9714ce))) (q (q (w 0x3fb44d540478066 0xdd400683b70772 0x422c6ea44b382ca 0xdd40068abf1e86) (w 0x56c023853382c2 0x11e09380330966 0x48c0238e651875 0xd34259815b0a66)) (q (w 0x49c1ba8245137a 0xfbc7eb40478066 0x36c17f889513d6 0x43dc2688c971fd6) (w 0x340ac80f31132 0x5c019816506ea 0x244465e40338b46 0x3401980470b9e)))) (q (q (q (w 0x33542b883388067 0x18646a28d4d1ea6 0x173c0198375001a 0x6ac2738652808f) (w 0xcc0b38da1035e 0x11c0068b8d21ee 0x3ce313804786ea 0x364c1db815b2115)) (q (w 0x49c02381630562 0x173c1ba80f31592 0x11fc04c80bc808f 0x91618e82c4817b) (w 0x6ac0d784e70ca9 0x2f412281671b42 0xd3c1a6849d0246 0xcc1ba80f3008e))) (q (q (w 0x368412e8cea808f 0x49c0238b8b02ce 0x49c67540478066 0x35342b7867a817b) (w 0x26ac15e8f731a1e 0x2f40ad8b0f076e 0xcc1ba800d002e 0x5546754047808e)) (q (w 0xdd4019889b076e 0x223a019c047024e 0x11e5fa87a9112a 0x2f600b827709e1) (w 0x3b7458782631f6d 0x2f444a84e507e2 0x87c00b85730f52 0x3b7205ec7d30386))))) (q (q (q (q (w 0x3b72079c4c91ae6 0x2f460880f308f6 0x5c3e981c3043e 0x87a05ec21f0066) (w 0x306410f40f39ab6 0x59c12e88fc8247 0x1b6441f8faa824f 0x87c575816682ab)) (q (w 0x59c83188fc848b 0x3cc4658323048a 0x9160dc80bd043e 0x59a13bc127043d) (w 0x2f407982771ad6 0x9141dd89bf0372 0x2a144154277843e 0x9141dd89bf04ee))) (q (q (w 0x2f40dc821f01e6 0x6f4035878e81e7 0xbac17a8281075e 0x55416982d505ce) (w 0x5cc0e1821f0196 0xc9482e8edc80d7 0xe410f806b0f4a 0x90c0e187f7060e)) (q (w 0xe42f185071906 0x41fc183867f0ff6 0x3405e80f31c7e 0x1f4c0e1820d043e) (w 0x1fb434187f080d7 0x1aa05ec21f001a 0x1b24822406b8cca 0x411c10f40f390a6)))) (q (q (q (w 0x1fcc33e87f082ab 0x91635e88ca837b 0xedc596825711f9 0x23f213bc155043e) (w 0x55410f827702b6 0xc74724905a84ef 0x87c0068b970542 0x9dc0aa820d1c1a)) (q (w 0x55613b821f0066 0x3d0c27380330381 0x9de85583b88383 0x5560aa82c5843e) (w 0xbae76d904f1df9 0xa841d682f59c1a 0xdd45f580a90566 0xc1e10f800d02aa))) (q (q (w 0x59c1838d651c19 0xacc10f89e9070e 0xbd40b3430782aa 0xdd45f582a10152) (w 0x87c1d582b3001a 0x49c0aa830703fe 0xacc10f830703fe 0x35ac64a412782aa)) (q (w 0x1af401c85e30542 0x554159821f001a 0x340de42f5824e 0xbd446541bd843e) (w 0x87c334894485eb 0x140c2fb8c3d002e 0x48c0b38c3d21aa 0xe1c5f582a10152))))))) (q (q (q (q (q (q (w 0x3409382f506ea 0x48e0aa82b3043e 0x1b5c4298a231971 0xcec37286e3113e) (w 0x49e0b9821f04fe 0x49c0aaccfb0fad 0x140c091806b037a 0x30243db41238a12)) (q (w 0x1f4c09387f3190e 0x3409180390646 0x87c1d6835700d6 0x91410f83bb1dba) (w 0xdbc1b88acc8247 0x87c12281230776 0x320c3e841239196 0x3401c85e30a0e))) (q (q (w 0x232c1068123043e 0x35ac36081668247 0x87c0ad89a11196 0xee2091c123089e) (w 0x48e091821f048a 0x141c641806f0f19 0x83400680390bc6 0x49e10f812304c6)) (q (w 0x343f582691c45 0x87a0dec039043e 0x3cc29781671ba6 0x6f43e9904b0072) (w 0x49c10b86c70e7a 0xe42f185071906 0x96412f820d001a 0x48c131822b048a)))) (q (q (q (w 0x1f5a035c06b043e 0x1ac46540f38c02 0x48e0ac832c80d7 0x49e10f90470589) (w 0x49a0decedf1641 0x49e10f806b17b2 0x441c44a89ad0aa9 0x1ac093825f0992)) (q (w 0x37fc2784245843e 0x5c10f806f187a 0x97c13b806b048a 0x3ca035c21f024e) (w 0x49e22984f70bd2 0x87a122c06b1c19 0x42ac1dd4269a086 0x91410f832304d2))) (q (q (w 0x87c661816684d3 0x27a4134824500d6 0x1ef466c424580d6 0x27a410f90ab043e) (w 0x11ea035c06b048a 0x5c0ad8c111f22 0x18647108166848b 0x2f6410f4269917a)) (q (w 0xa862808e9c84ef 0x3362159c5010ab5 0xb164f4821f048a 0x14140b38595166d) (w 0x136c6148b75063a 0x35ac2e78a3109b2 0xbd601c85e3043e 0xc1e12c85950e65))))) (q (q (q (q (w 0x30bc2a285d303c1 0xc744d083b706de 0x16bc106830702ce 0x178c10f8d6b00d6) (w 0xbd479f40398072 0x42ac03582c50072 0x5c4654039843e 0x232a162c03903c3)) (q (w 0x378470642f58072 0x87c1c1803900d6 0x14144d68974860f 0x2bdc60b8c61112a) (w 0xcc3d6907d0b22 0xe410687b10d06 0x87c1c1806b02ca 0x22544d68b5e865b))) (q (q (w 0x164457b8c1718c2 0xbd410f838300d6 0xeae22983f48673 0xac416985ff0db6) (w 0xeb610f83b705ce 0x385c1d684f70e1d 0x2c43eb8621191e 0x124401980cb0ae6)) (q (w 0x134444a830f1bb2 0x1ac16284b9099a 0xe405e832d0706 0x83419c905b02b6) (w 0xc3e10f82f5060e 0x13bc4e08efb0ce1 0xe0c1628039061e 0x83419c905b02b6)))) (q (q (q (w 0xc1e10f82f5060e 0xc3e10f82631e31 0x98e131844f097d 0xcb603582c5147d) (w 0x2f40b98a3f1c2d 0xce403582c5060e 0xe470640bd8072 0x9641c38de0858b)) (q (w 0x1ac10f82c502ce 0x2f601c88cb017a 0x26ea0e3c4b9038d 0x37f46f083bd06ea) (w 0xbd419682c504be 0x83410f8039017a 0x5c51f403980d6 0x5645a240bd80d6))) (q (q (w 0x3af42ea82dc84b3 0x27ac10f815905fe 0x97e12f8ec2858b 0x24f205ec0bd1195) (w 0xc6c07b80fd0026 0x11fc10f815902ce 0x9644f583c7061e 0x5645fa825f058a)) (q (w 0x15745bc9001043e 0x1ac2d7815917ea 0xe4706825f017a 0x3c72035c1e1043e) (w 0x36e42548f65132a 0x5640358325137e 0x1f5a01cc21f0072 0xcbc3e4406b90f6)))))) (q (q (q (q (q (w 0x2ffa05ece0d0072 0x70405e41e18922 0x3b7c16c41c1843e 0x153c3e6827f02a6) (w 0x343e581c10fae 0x19ec2dc88a50fa2 0xe43e4821f002e 0x398c7c181668383)) (q (w 0xe43e480bd0b9e 0x1f2205ec1c1043e 0x2f40e0c0390a92 0x1f241258276817b) (w 0x96610f80bd0072 0x9de10f8bd90179 0x3804162cfc70869 0x259437287d5110a))) (q (q (w 0x3b5c10f80bd06ae 0x16e41c487d71dbe 0x16a405e85cf0382 0x1f2413b82591aca) (w 0x2faa12cc21f0072 0x96417582690152 0xe1c00682770646 0x87c05e83750706)) (q (w 0x379470640a98382 0xe43e480170152 0x1f3410f800d0f96 0x2a610f80bd06ea) (w 0x2f61dc845d2051 0x27a20e0c0a91195 0x87c01c87c904a6 0x2a44f442598152)))) (q (q (q (w 0x1f2412c8ca90153 0x7e456742598072 0x9640e083bb0772 0xe43e4821f04a6) (w 0xe60e080a90d7a 0x19645c940a98cee 0x1e0439f856712da 0x1f5a0e0c03907fe)) (q (w 0x28f4571421f97e2 0x9a64b782598f9e 0x3b2420b8ac71019 0x9de01c87bb1c8e) (w 0x1dcc37088c715a5 0x20343eb869f1406 0x1eec7238ec9082e 0x34fa13bc2770072))) (q (q (w 0x358405542d99f32 0x180c4c983c10786 0x1dcc63986611d6a 0x1f6c1b484c10d3e) (w 0x1ed43e787d5082e 0xe47648e470952 0xb762908ba08157 0x10ec2e4839f1465)) (q (w 0x2d4429d849705d7 0x1a7c37687490ee6 0x105c3ed84c106d2 0x1ed43e787d50fb2) (w 0xe40558e471d92 0x1d2429d82ea8157 0x257a175c0390d3e 0xe8c17e83030b16))))) (q (q (q (q (w 0x1c045ed82f58072 0x2fd40b78f40860f 0x2d8428e8bc0861f 0xb9c4b7825507f6) (w 0x287c78c85d90f9a 0x198c2c18ae7158e 0x1304227869f0ee6 0x1ed420b87db06d2)) (q (w 0x391c055830f0cf2 0xc6e01c813b1d92 0xb9c3b984a915dd 0x19e450f869f0636) (w 0x1f6c2608369061e 0x3b2409d87b5082e 0x1f3c01c80ab1c8e 0x140c7948fcc8157))) (q (q (w 0x180c2ee85f71df2 0x198c33087d50b06 0x1dcc115845312fe 0x1a7c3bc896d0f9a) (w 0x1f4c1b484c1158e 0x19e405587b50fb6 0xc6e01c80170f9e 0x144429785791c29)) (q (w 0x198435a860309fe 0x1bb43b982e717c2 0x1dfc34f8ad10e5e 0xda426087d11f8e) (w 0x178c3da87db018a 0x158400b87cf0156 0x1d3a062c0390636 0x35940b3432d83a2)))) (q (q (q (w 0xcbe33c88ad0eea 0x12dc34583ff1031 0x120c32584530a5e 0x10dc0928d730c36) (w 0x49607f844f09b6 0x3224105804d0011 0x2dc488088c7024a 0x136c254869f0e92)) (q (w 0x35ca092c03900be 0x2f144c983398c36 0xe0e225844f0cf2 0x12c6b9804f1ffd) (w 0x1f221c3c445080e 0x81c4b08035024a 0x13ac08880f503fe 0x59c18d8fe70172))) (q (q (w 0x1e744e68f6501b6 0x136c33c861b2026 0xc00b84e309be 0x4c2092c3c3000e) (w 0x136c02b80b9020a 0x1f6a082c4e316e2 0x180c3e986b9101e 0x1d24345852f0c96)) (q (w 0x137c21b869f0faa 0x59a1d6c039002e 0x42fc0158f170c52 0x1f2411281cf122e) (w 0x19e45b88105075a 0x4166b9844f09c6 0xebe18f86291e2d 0x1f242278dc50759)))))))) (q (q (q (q (w 0x7fc77743bd9856 0x2e443f813901fa 0x20c0408c2b077a 0x113c26f84e309b6) (w 0x35cc08283bd875e 0x1f244938702820b 0x10dc33c8c3d02ce 0x7ec09c4407802e)) (q (w 0x59c33c822512c2 0x11fe05c8ceb0877 0x19e42838879080e 0x3fec1d783c309b6) (w 0x12ce27184df0ec6 0x136c259847f0635 0x137c3b18ffb075e 0x33aa23fc4e316e2))) (q (q (w 0x11fc0b384b390e6 0x137c3b18ffb075e 0x33ac438816688ff 0x1d8c7fd847f1252) (w 0x1f2a23fc4df075e 0x1b5c4988169059e 0x180465182710efe 0x1f32273c0390cf2)) (q (w 0x14063e787db0dfa 0x148601c869f0dda 0x5c27385f3069a 0x8040ff8c8908c6) (w 0xb9c193892902ce 0x194c3259013018a 0x5c4ef87171702 0x8ac26f84e309b6)))) (q (w 0x24c414f44e788fe 0x19e447385fb0a3a 0x2e34290429f88c6 0x340a14fc017053e) (w 0xa7c002809f0132 0xfb42ad84e309be 0x133 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(6,1581239),(7,21270163236108662985882585866734747686),(8,76171182126845784897667119),(10,102816082436129),(11,2072799),(16,46524764912514075155380629188968103953),(17,96719378794449253836382240),(20,139100771770541),(23,111225898279994890608189487),(24,6936818015221639438428),(25,16980123835),(27,53198934889711963091337350),(28,129),(29,594274090083949449776299507848),(32,114852565094406978030247963),(35,1139543211775361177),(41,1080995317913796655),(42,1121528813870055577),(44,6494033124652429222027),(46,869290946961080477),(51,1121523313090437255),(53,1139547609016713330),(59,96718788228420168507990033),(61,129205569708205),(62,819738703656067175),(73,9298240005715526909999),(75,534854176828936409132123234440),(76,822377115323418565539425303667242222305875786015544468021413553831984),(82,1094477526070567053),(84,432),(85,133603548954657),(86,111230030706492458335535158),(88,4243165516501386240022),(93,74055672627484380389400746),(94,623994626362167567470908801184),(96,76473708675550947574030365),(98,133605629624476),(107,12215058583),(108,1657393389933232205),(115,9187564047074940698841),(116,8633913964753821999162),(117,13577380161132188672017),(118,9298280541962477576307),(119,4462667441652123926058495919726737),(120,1612415118556930146),(121,124258908258418),(124,1121502422638174368),(130,616567288210286706087041310859),(132,1058470172212674698),(136,66497856892333821558685842),(137,64080743203941101782433937),(140,4612231017211802509372),(141,16175194158),(142,1139547611231617193),(143,1080969473349353504),(145,74960522092585459421348001),(146,616567590441741611947116404875),(147,97863179329587),(150,66801121396443998319747208),(158,1441187618913386528),(159,960732746783178471124440047654),(160,1396148323769171987),(164,76473413563730096953622561),(165,106114617417881),(170,9298276030114432434290),(174,864761501226237984),(175,222104838832168),(182,1612345298024603689),(183,1810632),(186,1666395641519497271),(188,74962256293718163119792294),(190,76473413581726353521352849),(194,188031924330518),(200,12215058455),(201,76171514118675878886400139),(205,1139547611231650008),(208,1139544310683238557),(211,1612425022148493410),(219,316950432936816305724792897583),(222,1558374124400377915),(223,2535600817310994151401200980156456),(224,563013182521360466),(226,138555109056627),(227,126039851265291476894408730),(228,6368939076971017257972522568499240),(233,188032730578966),(235,316946806196318507277968932912),(236,1085494518756008105),(240,188031051915286),(245,136349642924089),(269,8929278100444950724658),(270,16644243545),(271,842266599142613106),(281,8929061902373466005673),(284,76171514199764861837574320),(289,8634112156672665083962),(290,139104932602001),(294,1020135438933372122257709858841),(296,596759036515835473191528243345),(300,1080969473349320736),(303,132504104542361),(304,8892371075658583056529),(305,8892402622298062061713),(308,9150666030035837780000),(309,1080969475564880016),(310,8855301942176215662624),(315,864776894657552417),(316,1139543212648317149),(317,70375925481542),(321,2596457949037615978382004429406214),(323,34456378341592113233592338),(324,34456525915544702910005271),(326,824258249356419210),(331,76171181937653912711847968),(336,623995230898882388571540824234),(338,767561514447743917806426972198),(341,16040910894),(345,73451099037218123720229032),(351,66497598520821549844570252),(354,183633877532746),(357,1378133375638200343),(358,133056141721716),(364,75264598474125007254061224),(366,74962256325246109492060328),(373,4464621020979015458849),(374,21270102386403065147255378061581189158),(378,517290348698313165347014244998052143661104),(379,16242155720),(383,999913480177328281),(387,4237642536536581450522740695042061408007585844),(388,1666468209958477874),(391,1085489566725644433),(392,1094480824873951386),(393,8892402629447102603444),(397,1094503367278330012),(405,4722848401019082498074),(406,76171182131347190803980461),(407,9187482957539213435040),(411,563012083009683515),(412,1121531013698822289),(416,7018337717187608683871306410328146),(421,70620349037576934583176254514847678534),(432,1612425022148493350),(437,65288156192370657376477319),(438,9150670557824788332719),(448,1121502422235349149),(449,5050921701200978753485237053194385),(451,66498631732146111025193105),(453,70729835076710823032340616),(455,931007081019862647212843343928),(458,59488003715743514473248544606077059200),(464,1139532766012219537),(467,1666460512705896498),(469,235859404849174),(470,616566683747376898775071293487),(471,136903493329049),(472,1666460520423514162),(473,869298093518168209),(478,616564869952774071212418736273),(479,792729202667389064),(488,4722884455657577693222),(489,190223229878298),(491,8597025012095827361942),(493,8854982147566251548697),(494,1139547611231740120),(495,21270183530898875956055283809779089456),(498,1071962826737049773),(499,1612425022148493479),(501,1135044011537080521),(505,9187451441139525550229),(506,235851150409750),(507,8929061901823173116039),(509,133605830910135),(512,1040455772025577647),(513,797207507151290400),(514,15705284811),(515,4888640139939900947189282335162524),(518,76473708765679023805595805),(519,1630361895557636173),(523,16979796113),(525,1080969475833340048),(526,76169189527148972936200224),(527,63144820487807105766540395606845128760),(528,792352656434204515457015595040),(531,1837537373685710920),(533,9298240006267967332527),(535,1135039054674198608),(536,66498004475290311619412001),(540,224307956056145),(541,4523522089639763996655755780661396),(543,594269251908491981723906867217),(544,9187564047073933918377),(547,9298217485518836818095),(554,70377133662293),(556,1139532766012244125),(558,8892380088356604084384),(559,1121528813870399654),(564,921139219441970303187357696050),(565,1085470326346080429),(567,14564352151),(568,1139516820342177945),(569,63144820787416098778774548763889852448),(572,1135043461982658740),(573,9187478468783865331857),(575,9187482968536275689616),(578,21270183530899178409064774434367635505),(579,9335146978823103660189),(590,1121502422705201312),(592,477898054246660987459260784778),(593,136903761952921),(597,1121523314298642585),(598,4722659242686699274265),(601,132506923147408),(607,8892402622299068825760),(610,869290946692645017),(611,547234786147519752868272906376),(617,37480722275687667310362664),(618,11437526291493953937430),(627,75264192564678495105654928),(628,9335047902928896786585),(629,5111711971772808855189187672096916),(640,11807051219845809373232),(649,9187537022175688433839),(655,1540297597712261145),(656,1135012671696338992),(666,9335137999664952344752),(667,188031924109334),(668,8670987650767372263562),(672,36271648864106050285371436),(673,59822521210098784730594229708680224808),(675,1139543212379840688),(680,139104932765880),(684,8523229028602338467990),(687,76473708761184222754504909),(689,7708172342585058639872488351555610),(693,7708226831593123118503808989888592),(698,842273747645841542),(699,864793393505894432),(701,71939757254717906410414250),(703,1090000867967975594),(704,1499200),(707,864776894657552411),(710,60486364449180741304786930597185806368),(711,15532676456459941634070),(716,132504104550446),(717,8781708637711677890730),(720,9335174026812032729202),(723,1103450635766685788),(724,2072814),(725,5111781311226268831380319266767016),(726,138554573168781),(733,1085497267535085729),(741,139104932995244),(742,1139547611231822045),(743,139104932995265),(766,8966135554847280685234),(774,916146356987535491015058538524),(779,132504104575133),(785,8670974116328251973800),(796,73450729886136926427529366),(800,85772108693537),(808,1121530463204868153),(826,188024206442518),(832,13208413755560453562471),(835,96722588789153246367678496),(836,213856219643910),(837,7464550728467797665528642026471471),(838,213308745809960),(840,222652312666118),(842,224853617901608),(843,1896072624640409638),(845,2810167),(846,3547451),(847,3383424),(848,3514649),(849,1071984267951915110),(853,3318049),(854,3350817),(855,216057524879400),(856,1058470172212961421),(857,220455571390504),(858,3187043),(859,6125540256393235927987932551790632),(861,164380478373928),(863,218258695880776),(865,164378196393990),(870,3547439),(871,3186995),(873,3449175),(875,3449143),(878,3547447),(880,3416379),(883,1139547610761625714),(887,76171181937663815028244536),(890,3547457),(891,576527276448301081),(892,3099395317538511470598),(893,222656742391880),(894,11806479192865622130736),(895,576524531695837239),(896,224306009833544),(899,3514703),(900,6641625096038930120737),(902,8597218681173656813736),(907,9298280542513307254996),(910,3514715),(914,1121529914053157037),(919,3449191),(920,2941056),(921,75264561580639609889218736),(925,3383659),(926,3416427),(927,3481963),(931,222659225526348),(933,100616656707630),(934,74962256293718160435437736),(935,76171182131347190803980458),(938,3416435),(939,3449203),(945,131955691233424),(947,544997684231471129),(948,7084252354570109820987),(949,869295894897623197),(950,1085495068511821997),(951,616563963369134864528970277043),(952,1121530462130905259),(956,576496490458251296),(957,1035911485299933273),(958,134702456807590),(959,3440768),(960,3473536),(961,28723617905),(962,70375925669968),(965,1080969473349263407),(971,100617193595030),(974,136905573720217),(980,1139543211775819936),(985,1425425),(988,1135009371148263485),(995,544751652661722347974299893793),(1006,14832836817),(1009,1080959577744744497),(1010,9150449853955188408377),(1032,1121518363744641169),(1043,8634080631479300628646),(1044,576524531696025650),(1046,562985690770702365),(1047,3449209),(1048,299615645461891771489036132384),(1050,127005875364010),(1051,13872496542763753201752),(1052,576527280542253112),(1053,1139539363484934301),(1054,127005875372078),(1055,3481959),(1057,100617260703894),(1060,74962256325246109491986630),(1062,576522881690370096),(1064,129205167055014),(1065,11142297321521979711530),(1066,828762948495417479),(1067,11806425149669892284448),(1068,3506304),(1070,8855301932278463569979),(1071,11806780984074676707384),(1072,316949224232465717916732751889),(1073,1094477525801844870),(1074,11437787536558037327910),(1075,6899906536868590977174),(1076,623996742166720263963106812087),(1079,109962371203209),(1080,132502896615594),(1081,132506923163821),(1082,9003105606937009922230),(1084,9187564047074940698824),(1086,869296444452176025),(1088,1121530462600626337),(1091,1085473625417785504),(1092,133049497845858),(1094,102814874558598),(1096,76169447916704787734986908),(1097,1004422026868785336),(1098,16980353224),(1099,9298240007366338158752),(1102,8781690611216795689130),(1103,3481903),(1104,111230473644551595707138096),(1105,71937543406706940905136262),(1108,3416445),(1109,9187573042176412975271),(1110,106114953126063),(1111,1139547611231617208),(1115,8781708627814328426662),(1117,1085473625686343855),(1118,1139547611231699122),(1119,15200693639618629533776),(1120,8966203114338980913327),(1122,139104395960529),(1123,3416411),(1126,1139543212648104124),(1127,4722659247634904195089),(1128,1071986469458690257),(1129,936845490053587080),(1131,1139547611231748312),(1132,11142698173774585741350),(1133,1085494517078286505),(1134,126455515504777),(1135,8634080631479166353552),(1136,188024206712854),(1137,1139543209829310624),(1138,73450729886136376067539078),(1139,134156727894228),(1140,1044962120432017583),(1141,15503966383),(1143,1139544311152943261),(1145,128650578813027),(1146,133056611278947),(1149,74962293218737005958398120),(1151,70376462540888),(1152,842274846687944858),(1153,842274297670213779),(1154,72846562281880571306672304),(1155,3481969),(1156,869298093786661008),(1158,1071985917487980717),(1159,1135039063399211180),(1162,130853629116465),(1164,76171219038350535755694252),(1165,623994626362167563072124059817),(1170,102816753819802),(1171,1071959527463968941),(1172,98967926169768),(1174,16040878255),(1175,1918659564040838266886),(1178,8781704123664878059658),(1179,1004399485672038535),(1180,1116998270905163831),(1181,1117025211289878585),(1183,83571004350519),(1184,13208332681418425950255),(1187,1071985919098314891),(1189,1139543212648317098),(1190,1085496715766096047),(1195,1117027414004408500),(1197,8634098666218775191697),(1199,63145794043468081231188187460934246448),(1200,130854568714413),(1201,129205167055017),(1202,11585073225236054728730),(1205,109417121718475983331745839),(1206,70375925579858),(1207,136352328237113),(1208,113648177664733993184927800),(1209,4722848401019082522671),(1210,1085497268072218825),(1211,9335169527061300125869),(1212,1612416766616289350),(1214,1080943079768596527),(1215,14020088508102268911676),(1217,105562780467247),(1218,76171182126805101088407632),(1219,1139543762404057241),(1221,74962293218737005958660296),(1223,16711885004),(1224,13872528070710124806169),(1225,9187577558973267247304),(1226,1121515067424448672),(1227,136903694622889),(1228,70375992811562),(1230,9335137998015013953709),(1231,8486326530506415587462),(1232,106115020226720),(1234,1135043461982617789),(1235,128651451138130),(1237,74960522106096258303393944),(1238,16174973137),(1239,1094477526070509718),(1240,122060287877280),(1241,626472622171621152805172674760),(1242,100617260679225),(1244,1094477526070542490),(1246,869297544030929050),(1248,122060556279968),(1249,139104060383445),(1252,14564253830),(1253,133605831188693),(1254,136905573990569),(1257,563016481593032760),(1259,1085498366912733360),(1260,378343605217148934),(1261,1071983718934585510),(1262,806214709829066834),(1263,136904768413849),(1264,563016481592770585),(1266,1630371792169033826),(1267,1121528813870252208),(1269,14564294809),(1270,1085498366039498801),(1272,76171514199766513923891408),(1273,8523206506205483950226),(1274,1099011914909311159),(1275,702631914640990250),(1276,576491542320398358),(1279,869295894494912657),(1281,3408000),(1284,70375657111574),(1285,9335137999664885547188),(1286,576529479565672540),(1287,100616656593031),(1288,8523413677836462317741),(1289,9187577559523492823249),(1290,3514711),(1291,7121285484550198501536),(1292,122059280818321),(1293,576493741612089370),(1294,4722884429266077171738),(1299,75264524642109965081100456),(1300,109413756493959),(1301,1121523865061089449),(1303,1139547611231649965),(1304,16175161566),(1305,576527279736946744),(1307,13356537211081242460207),(1308,1058442131310518411),(1309,116010826260627),(1310,131951059542065),(1311,15772475614),(1312,9187550532427432263849),(1313,73148793777319922036564137),(1315,131954281414705),(1317,13208386729564038815782),(1318,1071984270166999240),(1319,134702725243034),(1320,1121530463808970968),(1322,1080992019110232231),(1324,4722911482203949424665),(1325,1121529911972389045),(1326,9298276039463033012434),(1327,1121530461929537689),(1328,74962293209729256948105416),(1329,73752592536779443454320793),(1330,1071986469458690252),(1331,1139544312495554773),(1332,139104530301141),(1333,9150584974039846224024),(1334,869297544366366874),(1335,139104597409992),(1336,824258249557745814),(1337,851278747542053002),(1338,1121528814205984976),(1339,96718234826095207838384153),(1340,101167352135815),(1341,8892389114248965783727),(1342,8633923006042299809964),(1345,508942495779250208),(1348,133605831123122),(1349,16175128798),(1350,76171219038350535755956365),(1351,576519582752784426),(1353,66497229585940075653529739),(1354,1842040971433844776),(1355,4722929492201660964893),(1357,1121529914053157077),(1358,378344154905853962),(1359,73148646198845036336513074),(1360,299615645535660739432410349608),(1361,990910679237238929),(1363,1040432681274515591),(1364,195164521971718),(1365,1085489570752209041),(1366,122059549286545),(1367,576496490189815840),(1372,936836693155217457),(1374,8597223194669492920498),(1376,563012083009585200),(1377,188030649040918),(1378,76473450479738993235148974),(1379,1094445086584299549),(1383,136902151184556),(1384,576496490458316832),(1385,940939013525417482116043071517),(1387,1139544860908806301),(1390,378343605150040070),(1391,33853797224871843798065196),(1392,3911169165215450349574),(1394,65288746488181016082055303),(1396,106115221422141),(1397,1085473625619144864),(1401,562985691509030944),(1403,1139543212648267957),(1407,544757697290793403921059741836),(1410,37480832969660159670714408),(1412,113652604392412726822567977),(1414,1666456664482406450),(1417,1085498367919333552),(1418,22951952391),(1419,15772401839),(1420,133605830647955),(1423,183624683593798),(1424,190231215833114),(1425,222108463186019),(1426,990910679237238937),(1427,131945757810735),(1428,1103480874954039442),(1429,1630366294208208938),(1431,1071983720075436198),(1432,819750801304248454),(1433,1139516821147566234),(1435,8707921672962651586720),(1437,1089975025887764626),(1439,1139543212648243404),(1441,1058449279075721355),(1443,96718677800186443045756969),(1444,8781708649256550039720),(1445,188023401283666),(1449,623994324130717185556325417147),(1451,1058452027854921882),(1452,9003105604188365086901),(1453,9298244509318174605513),(1454,9335137998014745485472),(1456,1094477526137757862),(1457,71939646596776408078729384),(1459,8929061901822569136274),(1460,136905572950073),(1461,1121528814004502732),(1463,1071984270166999257),(1464,1121502421899804825),(1465,9298280542513307295960),(1466,76171514204273961841959128),(1469,891425033308082321392344514600),(1473,11806479192865622130720),(1474,11806479192865622065184),(1475,76473745650164369345388712),(1478,8929070911221921120426),(1481,576524531696156754),(1482,1121529912375042229),(1484,129204428857483),(1487,16040943662),(1488,1071984270166999249),(1489,623997044361407791259610415304),(1493,9298244509318174482601),(1495,8892393620597372199057),(1496,9298244509318174679241),(1497,139104597278893),(1498,8781492453932971450534),(1499,1094478076094898330),(1500,1121529911972421813),(1501,6494033124652764766344),(1502,9335169527061702738093),(1503,9187559539076595622088),(1504,73450729886136926427529384),(1505,4206335084795594637352),(1507,1612416770911297606),(1513,8892389112049942503569),(1515,139104597401805),(1517,1842034374364004401),(1518,6368958884011645846577117779017768),(1520,7870515857365493512154195773849632),(1522,1396217601323360294),(1524,900812295659192457),(1526,9298276040561604960416),(1527,8892402614601480773792),(1529,106114214731921),(1533,1121523315305160857),(1534,626472622208523650349258932396),(1535,188024206589974),(1536,188024206590022),(1538,8965964399368870273158),(1542,1414216049263861810),(1544,1139547609822265504),(1548,132504104632497),(1549,576493741612023834),(1551,34760011780573319361937433),(1553,106115221495953),(1554,75264192533143952200892568),(1557,98967926202513),(1560,1139514622124163105),(1561,1117024664621359281),(1562,37783396502006285545832488),(1566,16174948399),(1568,32038674276311596202786826),(1569,1085496717980688557),(1573,4868293345967603203093054270570632),(1576,11806479223652350337056),(1578,1747432393037717551),(1579,14832697501),(1580,96718788228419618550841369),(1581,1819489987075645487),(1582,102816485294234),(1585,133605831155925),(1586,8781699644807752057007),(1589,8892389104352958570671),(1591,8892380109250009637039),(1592,14564352146),(1594,1121528814138884313),(1596,1139516820744831129),(1597,106115020071065),(1598,106114483200145),(1601,623997044324487282064853745838),(1603,106115557032093),(1604,8117414157133615882380),(1608,1121529913046163637),(1610,106115557187752),(1612,14832722058),(1613,11585118287070851620893),(1614,15772475506),(1616,1139543212648317132),(1617,8966135548799832473746),(1618,6125438744705404038538038238920710),(1619,8929066404873044705419),(1621,1040432681274695830),(1622,71939609680754869359984774),(1627,576487143736950822),(1628,11437499272096421175334),(1631,6369444173129812637842476311650351),(1632,1116998272919207993),(1634,96718677547955175890878481),(1637,108208048433055081740124230),(1638,1121502421832769696),(1640,9187564047075276095689),(1641,1139547611231699156),(1644,1179695),(1650,517967839123357718),(1651,589329282504770922941376807086),(1652,562985691509047338),(1653,1425552),(1654,6826115059173484216454),(1655,8781492451183923945640),(1656,76171182126824894981734459),(1659,9335169527061367193780),(1660,824256600088977543),(1663,1058470170803527855),(1664,132502963740838),(1666,1071959527396843674),(1667,102816283992218),(1668,109420848037343917704527946),(1669,1071983720075149446),(1670,126456722677824),(1676,14832787602),(1677,8781487944835316105354),(1678,9335169526511208620205),(1680,1139539913509036205),(1683,130853696225424),(1684,1058470172212412459),(1688,7627097172625338603273428251639856),(1689,183625623142470),(1690,1058470169796796554),(1696,16175194339),(1697,1121515066753458342),(1700,53199082463666751790989448),(1702,9335151511563211866284),(1704,1071953480082858119),(1705,1071983716652630151),(1710,76171182131347190804258988),(1711,1058448728514551943),(1712,138553297805468),(1713,1135029165378240668),(1714,1121502421899878560),(1715,131957099831405),(1717,1121528811319795872),(1718,623994626140594960057253593254),(1720,1071983716719779975),(1721,14228791441),(1722,1071953480082710663),(1723,1004399485672153223),(1724,1080934286293073968),(1725,132503232192687),(1727,130857521504425),(1728,1121499123901980838),(1730,1071985915675910289),(1731,134702725259445),(1733,13577348635934797389872),(1734,111225640025577860217970735),(1735,132503232192657),(1738,1135039612953878729),(1740,1121528814205984944),(1741,8929264559408224190609),(1743,74962293209714411527602344),(1745,1085489570752692436),(1748,1117024664621359272),(1749,71939572589096243238862982),(1753,13355929156955920621615),(1755,76171514199768713148104873),(1756,136902151209113),(1757,103915929870504),(1760,16174948526),(1761,869297544769044625),(1763,900812294585450633),(1764,65288783476248604570755208),(1765,1139545409590984885),(1767,9298276039463032750258),(1774,13356005721448724783151),(1775,7121253956603625078937),(1776,1139543212648005808),(1778,16175055023),(1779,824257699600760999),(1780,8781474436785414463660),(1782,196819561537574),(1783,14027415690),(1785,138553901154375),(1786,74962293209700666021634215),(1788,563009333223759931),(1791,12953329680),(1792,106113677533265),(1794,9298276032309361516649),(1795,134156727894237),(1796,8892267487368991449233),(1797,96718788444595699669467183),(1799,1094506113641406611),(1800,1121523862846480534),(1801,869295894427861149),(1807,190231753867290),(1809,199018786078762),(1810,132503701938349),(1811,8929061901823307538601),(1812,10201784459),(1813,133605830910133),(1815,1121502421430042769),(1821,73148793799838467915735186),(1822,76171477315281164759933111),(1825,623996742166819330510323900585),(1827,105563586494497),(1829,8965964399368870363290),(1830,9298253514860242010160),(1831,1630441619681263714),(1832,8965964399369407144070),(1833,842273747646120104),(1834,1094477526070411414),(1837,842272097640358027),(1839,106115288629368),(1840,842269349062525062),(1841,1121502422705234089),(1847,6899906535768945041562),(1848,111834567592453643610619954),(1849,1094478076094898346),(1853,1094477526137757831),(1854,6899911046515666509959),(1857,1071957328440713351),(1859,139100906021032),(1863,136903225057464),(1864,1121515614361501830),(1866,8965959894120512315530),(1868,6125540257300004097690147737665578),(1869,85771571175457),(1870,76171182144862937689759914),(1871,131951059410991),(1872,1004403334030155945),(1873,1040432681274720431),(1874,8523238036351483216022),(1875,1121499123834757255),(1876,8781690634856765399174),(1881,235850747658262),(1882,16309346410),(1883,15503081578),(1885,9298280542513239957673),(1887,7626495532557135621407211329585192),(1888,106115221553305),(1890,11437499272096421175318),(1891,8375664084311025746090),(1892,105563586428961),(1893,136901614297260),(1895,1040454121281675399),(1898,792352656434416219274722344992),(1899,1917003),(1900,544755279439118145865691332752),(1901,1139547611231748280),(1903,10469466139),(1907,28455182449),(1908,11806425149670160719904),(1911,8855301948225745174700),(1914,4464621008333423632416),(1916,1099011913835569335),(1918,1139547611231699154),(1920,563012083009323025),(1921,4381495706021814894946548746158214),(1922,747805852612901954708832616486),(1923,297140974715081595626671513649),(1925,6863017558368784269427),(1926,222109000056931),(1927,37783396502000237560561704),(1929,13208337187768711438383),(1930,1914089222441812010),(1931,136905573728409),(1933,563013732679901244),(1934,134702859387048),(1935,999917875270754449),(1936,122056328028305),(1937,1657386792259166225),(1938,133605830836370),(1939,1396207697397170198),(1940,1121529914053157073),(1942,1121529912375124149),(1943,999917878760439953),(1944,9187347838004714799261),(1945,534845714274322056791045767302),(1946,544971292731113504),(1948,990910679505698961),(1951,1121528813266370720),(1952,122060555886737),(1954,4722884429816101527578),(1955,106115490029721),(1956,4612194960923368480800),(1959,1121518366965891229),(1960,61479310120983581885907971940762877992),(1962,8781492453932971376686),(1964,950361788171845811),(1968,139104060145821),(1969,3506368),(1970,136905573802137),(1972,1071985917487882413),(1973,75264524673627467636146349),(1974,9187564047073665196177),(1975,11585037196439035723823),(1976,623997044361407791257462661287),(1978,130853696258094),(1980,9335174029561348661427),(1981,1139544311555612853),(1983,13429788193594314154028),(1984,508942496047685664),(1985,9335174029561348718773),(1986,544997684231667760),(1987,7261399777570449922909246547361830),(1988,103916131229862),(1989,127005405601927),(1990,136904768495769),(1991,923324245609709713),(1993,9187564038278176047261),(1996,1121528813870252205),(1999,130304678666394),(2000,8781690634856765448326),(2001,130853696225326),(2002,15972311079),(2003,96718677764131256539545629),(2004,133604757184693),(2005,1612345298024587311),(2006,1121528813870096557),(2008,869297544769151130),(2010,13872514559911175585817),(2012,4722659247634904252433),(2013,13577884581334226894896),(2014,1004403333962997910),(2018,106115221528729),(2019,1884231),(2022,9150404786065225777184),(2023,105560699969583),(2028,37783396483980339681173563),(2029,1121528813870317752),(2031,73148682903179255057121453),(2033,7674768860558251925640),(2034,9187523493234663153830),(2035,102815948316811),(2036,7674624745370176069768),(2037,10470252679),(2040,8966176069101917806726),(2041,134702188298408),(2042,12483518599),(2043,563013732679901276),(2044,544997684231733304),(2046,4381495706021261492624337325392006),(2049,9335147005211651268781),(2050,6936818046012461826194),(2051,911161652310523858267926855728),(2052,8966135534505979953305),(2054,563016481593196636),(2055,1040455773703315625),(2057,1121529912375025817),(2058,1612345848115945519),(2060,132504104607790),(2061,103916399558813),(2063,126456320024634),(2064,1630361895557357615),(2065,7674768869354546372753),(2066,203417369460786),(2067,1666395090622832695),(2070,9003105606937009897652),(2072,222655064268806),(2073,1297062533420777496),(2075,7969817691493806317718),(2076,1121529913448865973),(2077,4722848400468722704410),(2078,990906280922316953),(2082,108203104088588605979025455),(2086,69823805015474982675021977),(2090,1089987120515678387),(2091,990906280922259601),(2092,869297544567718041),(2095,828762948696744074),(2097,869297544030847121),(2098,846779546229506194),(2099,1139543209829400749),(2101,131956831289415),(2105,1121502421430018193),(2106,98967926177959),(2108,465519862336850895076083253388),(2109,1121496924475957398),(2110,76473450479738993033724076),(2112,999920078052401309),(2114,1103514962096447634),(2121,70376462450714),(2123,132503030833169),(2124,7505115550093248009750285254524978),(2126,7674714824509750386828),(2127,122607359090854),(2129,130304208887976),(2130,1053939631262097546),(2131,8560307186325449662528),(2132,190223229730842),(2137,7674696810111240904840),(2141,139104395559032),(2144,702630269467648060),(2145,8929070911222122463402),(2147,130853293572142),(2149,235852425560090),(2151,132506050601113),(2156,869297543829495962),(2158,14832787611),(2166,4722911482202137485337),(2168,8486524694388450672815),(2169,106115087212567),(2170,101716906614955),(2171,869298094256513184),(2172,576496490391093277),(2176,3408064),(2178,869297543963803801),(2180,76473708761184222754242733),(2181,11142342363015744405542),(2183,6936818038314068230282),(2184,1139532765475348633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563008 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d41a88ec90aed 0x24a413781ff0132 0x136c18f83250c8a 0x10940d7822b09c6) (w 0x26b427383ed08a2 0x1474413409988fe 0x354c602429f9946 0x3146448463053e)) (q (w 0x24a431881ff1ed2 0x19e4135841b04de 0x156c27184db002e 0x11442128419035e) (w 0x3f1478e426f87da 0x26b478b826f1b72 0x9be27381af08fe 0x26613782e70131))) (q (q (w 0x3a8c31885f30801 0x2a9c135841b07aa 0x264006879d0632 0x139c0d783ed0ab6) (w 0x26623f8017135a 0x14b2135c5f31579 0x118c135860105b6 0x2a9c1ea8f0301a2)) (q (w 0xfb427184df0cf2 0x156c7508cea84d7 0x11fc00b863104d6 0xfb418c879d0132) (w 0x29e47fe426b93be 0x9be0b182b70586 0xfb413789ad04d5 0x138c4ef879d0632)))) (q (q (q (w 0x33aa135c47f09be 0x2bc06d826f9aea 0x3140da80fd01f6 0x5c33c8ba30ab6) (w 0x3a3c271809916e2 0x9ac26f8653135a 0x19e413740db88fe 0x3ec49b8cea836b)) (q (w 0x137c2718099036a 0x6d401a8f32836b 0x138c04c8b71018a 0x36c5fd8e8f04d6) (w 0x371c07e403589be 0xd431882c301ee 0x3c5c74780db17f6 0x11fc27184df002e))) (q (q (w 0x9fc0e687cc806b 0x1d2436b80ad059e 0x8940b4869f0efe 0x1f5c33c8167044e) (w 0x14bc4d68ceb0072 0x11fc26f80170e2e 0x9ac271809916e2 0xd4193831f05ce)) (q (w 0x239c28e8d26815b 0x27ca06dc6790c8a 0x8944b081b59912 0xf0421283d50a56) (w 0x59c06284e309b6 0x7ec0da426f8cf2 0xf1c4ed822512c2 0x31427184db04de))))) (q (q (q (q (w 0xf520dac67902ce 0x6d40c7852b13b6 0x19e469341b58cf2 0x9bc0c58cea84df) (w 0x11fc05680db036a 0x9ac271809916e2 0x2b601a8327063e 0x140e684631945)) (q (w 0x33643e48dab044a 0x33aa06dc6790a06 0x36e0b380db0c46 0x36c1f589ad1745) (w 0xd418f8327015a 0x5c23f809904d6 0x10ec3dc403589be 0x2b4459387c9124e))) (q (q (w 0x136c00b8679155e 0x65204cc03909c6 0xfe416240ad86d6 0x36e21b86791692) (w 0x1f6c3ea8d67005d 0x1f220cac0390f9e 0x36c0ca83bd213e 0x10dc1938325015a)) (q (w 0x12041d7850509c6 0x137c2258ba31326 0x2164383869f0e92 0xe400b8035089e) (w 0x3f4015855a815b 0xc6405640db8ca6 0x2e8c4c9848101b6 0x113c27184df002e)))) (q (q (q (w 0x2222056c0350896 0x2e8406dc4f70072 0x2b433c86030c8a 0x6d613b87f4832b) (w 0x1f5414b884d046e 0x9ae01c852f0f92 0x27dc2e180e91001 0xe40da87b90faa)) (q (w 0x26467887f481d3 0x6e434f874901d2 0x20c1358d85044a 0x59c68380f509d6) (w 0x119482a80a70146 0x65432584830a5e 0x136c21b80170cf2 0x2fec01a844f09c6))) (q (q (w 0xc7c17384df015a 0x20e01c8319064a 0xeb43e48ecf0011 0x2e41928105077a) (w 0x2b41e380830166 0xd42258445089e 0x339c1018b988133 0x19e45a488d11bde)) (q (w 0x28e0b384450896 0x419468382071c75 0x28c28e8d9b04d6 0x192c151809902ce) (w 0x20c05c84810166 0xc6418f8325078e 0x10dc00b867905ce 0xd422784450896)))))) (q (q (q (q (q (w 0x20e26f80ad17f6 0x160c34f88bf0fa9 0x10dc33c80db11a2 0x194c2978603089e) (w 0xd404184df1e2e 0x4c44c240998072 0x2640828009013e 0x3dc07e802500fe)) (q (w 0x10dc00b86310902 0xd422784e309b6 0x194c2978f170c06 0x35ca04cc4df0106) (w 0x20c78b80990c52 0xce478b4083806a 0x45204cc083006a 0x4e4230837b024a))) (q (q (w 0x186c05c84830262 0xe1c02f83831ae6 0xc9c1928167018a 0xd404190130132) (w 0xd626f84e309b6 0x147411180930f91 0x418c1dc902d0ee2 0x19e4194825718fa)) (q (w 0x192c00b803509c6 0x59c227844b1326 0x2272041c4df139a 0xe470540998cf2) (w 0x359c11b81d6813f 0x1f243e787db0faa 0xd5c0ff87710132 0x3426f8437002e)))) (q (q (q (w 0x1bd428040a38072 0x3400b868b0ea6 0x228c11587c90faa 0x4d408a8ff500b2) (w 0x10dc33c80a31912 0x264c01a84e309b6 0x192c297844f0896 0x34062805f09be)) (q (w 0x3be423a81388147 0x31402f80a306f6 0x27340b38083001a 0x137c27184db0c36) (w 0xda041cd7305ce 0x186c4e689930542 0x12c1e3800300a2 0x111404183831bde))) (q (q (w 0x5c33c844f0896 0x12e01a84df09c6 0x59c02584b30ec5 0xaca028c4df139a) (w 0xfb402888e7135a 0x14626f864b139a 0x20e27189090189 0x8046f7804f0269)) (q (w 0x138c26d86791ed2 0x13c02d81348147 0x8242be404f9bde 0x20c0278aff03f6) (w 0x13e27184db0cf2 0x24346f78b9919d5 0x13e33c804f03fe 0x16e1bd83710189))))) (q (q (q (q (w 0x13a041c1d50176 0x2fa027c61b006a 0x109476c8065000e 0x2144675406595fe) (w 0xd40328391034a 0x2654062801709b6 0x12c027816709c6 0x13e26f80510c36)) (q (w 0x59c0d28cd91ea9 0x2bfa028c04b0cf2 0x2942818f290ec6 0x136c062832907f6) (w 0x13c025803509c6 0x2424028805b02c2 0x12c271805100b6 0xee41008afe80a3))) (q (q (w 0xcbc3e440a5870a 0x26b405280ad8126 0xd400b84e309b6 0x2a6c2818874814b) (w 0x3405287630c36 0x296028804f0096 0x140c54482d711bd 0x13c02587631536)) (q (w 0x584052832900a2 0x50c21f40b3806a 0x1f3c3ed87890f9a 0x2cc4d687d30f42) (w 0x12c01a8437014a 0x13e0288017009e 0x3141c8861b00c9 0x13c0b38995139a)))) (q (q (q (w 0x136c00b804b00a2 0x12e01a84df09c6 0x9aa027ca1119d5 0x166c48681d115fe) (w 0x10940b3804f0a0e 0x264c19484510832 0x1c5c31881b3135a 0x138c26d84370cf2)) (q (w 0xfac173803509be 0x452027c04b002e 0x73c0fd8135016a 0x1f2438689610876) (w 0x138c26d8679187a 0x1ccc20385d702c2 0x192c5288a130bae 0x13c3b1804b09be))) (q (q (w 0x1db46e0405182c2 0x13c3b180510c8a 0x5c20e87ce80a3 0x120476c86410072) (w 0x1441c88167139a 0x138c26d804f078a 0x5c173803509be 0x1d8c6b68cea809f)) (q (w 0x6cc0d281ab0e2e 0x5c02584df02c2 0x20d45d14051809e 0x137c0e68e250ec6) (w 0x59c675801707d6 0xd402780510652 0x43dc861404f8096 0x1272028c00d06e2))))))) (q (q (q (q (q (q (w 0x163c3e6406583f2 0x14401c877f0f96 0x64427187d705ce 0x12c027800d006a) (w 0x137c027899502ce 0x1646f7404f89c6 0x15fc00b80ac814b 0x19412b8c7d014a)) (q (w 0x265444b816700a2 0x12c01a84df09c6 0x146027844f002e 0x4c5b3837b0ddd) (w 0x2144b0800510de 0x19e410281ff006e 0xca417384e3002e 0x228a032c44f02c2))) (q (q (w 0x24a056c6791d06 0x2145dd81fb069a 0x1f24227886f05ae 0x21600b84e3015a) (w 0x4c17283491fe9 0x2eec09a820b006e 0x58427184db00be 0x138c05680850dde)) (q (w 0x111400b85a505ce 0x1940b08329089e 0x5c1f5804f00a2 0x35e201bc0350096) (w 0x1204325852f0072 0x136c21b8aff0272 0x1bbc01a84e309be 0xdc1158081048e)))) (q (q (q (w 0x12c1f582e700ca 0x144027844f002e 0x1c2414b4037806a 0x91c0ff80a30f92) (w 0x5842278035002e 0x20617386ee80cb 0x9c488087552049 0x16408a81d5069a)) (q (w 0x20402f8c89026a 0x113c3eb84db002e 0x2945a484f7121a 0xb9c025805100ca) (w 0x19e401b84e3006a 0x26202cc04f02c2 0x2d24282805903a2 0xca401b8065014a))) (q (q (w 0xd4271867902c2 0x144027804b05ce 0x1dfc36981d2806f 0x180c0c880db1482) (w 0x59c0d989cd1456 0x137c33c804b006e 0x1f5201bc039006a 0x1a7c3a487c90d16)) (q (w 0x1f2a025c039002e 0x35c4685816905a6 0x12c3ea85c90456 0x1a7c3bf87490dae) (w 0xe40c886790a0e 0x29c00f80088097 0x147428d805700fe 0x17e42fd81390266))))) (q (q (q (q (w 0x7e27184db018a 0x1f6a027c0391099 0x4cc34f86ed10be 0x35cc2418465014e) (w 0x5c2278993003e 0xc7417384e309b6 0x35c15c82bb0562 0x192c1f68035061a)) (q (w 0xe426f8037057a 0x357463287c8803f 0x1904062804b052e 0x11444c984250272) (w 0x10dc00b86790836 0x59417384e309b6 0xc3415c82bb063a 0x192c1f6852f006a))) (q (q (w 0x7c26f8037057a 0x146d587c88097 0x120c062846519b2 0x29444d685d71db2) (w 0x192c00f804b0886 0xaf415d82b9061a 0xdc0b18165063a 0x138c26f84db0cf2)) (q (w 0x30f421d87c8803f 0x110c1f984e309b6 0x7c32985530bae 0xb0476c403789be) (w 0x136c01b81650586 0x137c00f864f09c6 0x101a01bc443089e 0x3f6c01b80c50e66)))) (q (q (q (w 0x175c1dd85530ba2 0x26b431484e30ca6 0xde26f801f0c9e 0x12e1c880bf0221) (w 0x1f6a028c58311a1 0x170c2c188d11ace 0x194c29784370cf2 0x1d2401b84df003e)) (q (w 0x1f5401c80170d3e 0x193c30182cd006e 0x16601c84df003e 0x1f243ea8fcf009d) (w 0x36ec1db40658a5e 0x187427183bb132a 0x137c00f864f00b2 0x8040ff8afe8103))) (q (q (w 0x18c02f8450810b 0x7e4112806480c7 0x59c042806315fe 0x138c26d84370cf2) (w 0xdc7478653006a 0x7c327861b0c3a 0x16404080c509be 0x1dfc3978394806b)) (q (w 0x58448784e309b6 0x194c01a854d002e 0xe401b84df003e 0x28f472680f0803f) (w 0x1cbc3e780358fb2 0x13dc21b87d50efe 0x5c31988e7135a 0x3b6201bc039003e)))))) (q (q (q (q (q (w 0xaec15c8139084a 0x1f3451e8af280b3 0x1963e780170fb6 0x2dc1f78dc701ed) (w 0x1e82040c1631b92 0x204049c7890286 0x16403287cf0133 0x137c26d8037135a)) (q (w 0xd201bc0c509c6 0x1f3c01c87d50e62 0x18cc4d688e709ee 0x7c21b803702ca) (w 0x14432f4035802e 0xd7c27b87d31152 0x28f45c98ac12202 0x1f3c3ed87cd0faa))) (q (q (w 0x10dc33c845b038a 0xe400f87d7002e 0x3ad201ac035135a 0x1f6c3ea80f113ca) (w 0x1cbc39f80378fb2 0x239c27b877f0f02 0x7c01a8bed135a 0x14601c801709c6)) (q (w 0x7143e686ff0f95 0xd400680510fae 0xd601c8017003e 0x30f41e484010f91) (w 0x1f4c47a827b0fa2 0xd7c32f858311a2 0x1f2c27b800d0f9e 0x178c0e281751112)))) (q (q (q (w 0x1dcc3ed84370cf2 0x7c3bf87570d3e 0x262028c039002e 0x9246bd8af300b2) (w 0x12bc21a40598456 0x62460d8df91f8e 0xdb411381b90b06 0x1f3c1af8059044a)) (q (w 0x137c26d8679001a 0x1f6c56387b509c6 0x1443eb8c3d0f92 0x7c42c87070f9a) (w 0x5c01a8763086e 0x1dc5c140598072 0xe43e7896f06be 0x89c0d2816680cb))) (q (q (w 0x185c12983bb1342 0x30f43e4805900ca 0x1443eb8ac70f6a 0x138c33c869f0dda) (w 0x5c3ed80350ec6 0xe400f87cd0f12 0x3d45f482e4806b 0x117448c4051a06e)) (q (w 0x19e4575894d04a6 0x5944868fde80b3 0x1c1c21a40658cf2 0xe475a88591f8e) (w 0x1a4260800080ef 0xa0485484b100da 0x116c42c88290e3a 0x1dc3eb81c50072))))) (q (q (q (q (w 0x1f6c00f8331086e 0x3572000c561002e 0x222427b8cff1b82 0x7c3eb8065038a) (w 0xda032c039002e 0x1f246358cff09ee 0x1e04397873f19b2 0x41fc80650efe)) (q (w 0x5c3c4801f006a 0x2e82000c0390f96 0x10bc4f2852f09ee 0x1f6c21b86790faa) (w 0x5a41524065802e 0x19e45d0852d0a5e 0xe41e4877f0dae 0x406c0c58c0480d3))) (q (q (w 0x141c63780c50a56 0x24ec02c88db00d2 0xf2466c87c900ca 0x1e1413d873f0fa2) (w 0x1f2c00087d30f02 0x10dc00b86790fb2 0xe400f803509c6 0x241f78ae48003)) (q (w 0x4cc09c810b00c6 0x5a465b405986f6 0xb943e487e30372 0xe40698cf9069a) (w 0x164057800913ba 0x427184df09b6 0xe401a8fe706f6 0x4cc053846480b3)))) (q (q (q (w 0x26e2031c0b914c6 0x344004888d1526 0x26b405c805101a6 0x138c26f84db0892) (w 0xd414c800d018a 0x118c77c40518002 0x39545db80d1134a 0x118c4344065802e)) (q (w 0x194085810d1d2a 0x5c06280510ec6 0x40068035003e 0x1cfc32d856680a3) (w 0x20e456883ff09ee 0x1f3c75a83fb0f02 0x1082032c039001a 0x1a7c46785030dda))) (q (q (w 0x27843eb83fb00ca 0x1e840f580930936 0x5c3c487db0fb2 0x19601c800d0f9e) (w 0x3b5431e88f515bd 0x218411d83650f92 0x2abc5688fb9092e 0x1d9437687d713a6)) (q (w 0x1f22034c0390d3e 0xd5c0c48779046a 0xb7c061900503a6 0x1a417382e11206) (w 0x222400687cf0fb6 0x20a4138877f0da6 0xe400b87d708b6 0x396c75481d280d3)))))))) (q (q (q (q (q (q (q (w 0xb8482f80810186 0x138c26f867914f2 0x222427b877f0da6 0x3a6c22d882904e2) (w 0x5c3eb81c500d2 0x1f643c4806500a2 0x1f3c21b8035003e 0x1b601c8001001a)) (q (w 0x59c03189ad00b1 0xc2c18a862d2036 0x116c0348e9b00da 0x19402887d7038a) (w 0x343ec87890f9e 0x10dc00b80350002 0x7c27184df09b6 0xc5416e838e806b))) (q (q (w 0x1d943ea867905ce 0x71444484f70d3e 0xd4227801f0fae 0x74a028c039002e) (w 0xb841ea80c31092 0x112c33c805114f2 0x1d5c18482710da6 0x222427b87db0efe)) (q (w 0x113c00f87d7038a 0x14601c8017006a 0x170c25e81f11541 0x3afc806865f0b8e) (w 0x2c2402887cb04ea 0x10dc3eb81c50612 0x119c3ea87db0fb2 0x1dcc3b287491ae6)))) (q (q (q (w 0x113c3bf87570d3e 0xe400b801f006a 0x160c4688d6680a3 0x1f6c01a844f0cf2) (w 0x14bc8534059802e 0x122431d81eb001a 0x126c4c887cb09ee 0x116c3d08a591112)) (q (w 0x1f643eb8051038a 0x1dfc369869f0eca 0x14601c8017003e 0x3e942978ba106c1) (w 0x13dc02c85c70b86 0x1cbc39f8051006e 0x1a7c3bf87810e92 0x10dc00b86790faa))) (q (q (w 0xe401a844f003e 0x116c3028b92803f 0x162450640358072 0x72201bc039097a) (w 0x1460ce827f05d2 0x1f2c13f8ae91435 0x3418e80f90f9a 0x1f341c08edf0072)) (q (w 0x33643eb815b01f2 0x18e14787d680b3 0x1f5a032c2930fad 0x18743eb4069852a) (w 0x1de2fc87d680db 0x1f5a040c5f70fad 0x218c3eb40998bf6 0x2962f185068147))))) (q (q (q (q (w 0xea2053c5f30fad 0xe41d140ad8072 0x2d62f182a28167 0x1f5a05dc6190fad) (w 0xe431f40bf8c3e 0x36e01c863a81af 0x171a074c0390c79 0xe42e140fd8072)) (q (w 0x42e01c865c820b 0x1712086c0390cc5 0xe432f41158072 0x4c601c8660824b) (w 0x1f5a09cc2990fad 0xa743eb41438c36 0x65614d87d68317 0x17220d9c0390749))) (q (q (w 0x22ac3eb41b58072 0x73e2f185048393 0x1c5a0e8c5e312ad 0x29743eb41d38bc6) (w 0x7c601c89f883af 0x1bda103c9af0fad 0x296c3eb420b8072 0x8ee53487d6844b)) (q (w 0x1a7a12bca670fad 0xe441c426b8072 0x9de01c877e84df 0x216213dc0391405) (w 0xe43c0428f8072 0xa5601c896c8527 0x1f5a14bc9cb0fad 0xe456942999512)))) (q (q (q (w 0xa7601c8a968537 0x1f5a14fc5e316e9 0x2e543eb42a191ce 0xa965e087d68547) (w 0x1f5a159c03911fd 0xe462c42b998c6 0xb0e2f18b668577 0x329a162cc910fad)) (q (w 0x178c5b942cd8bc6 0xb7601c83d085b7 0x1f5a18fc0391725 0x38f43eb432f917a) (w 0xdae6e787d68673 0x1f5a1b6c5e31779 0x27d43eb43819cf6 0xe1673987d68707))) (q (q (w 0x1f5a1c3cb610fad 0x178c67b43959c86 0xe962f18bfc8747 0x1f5a1d4c5e31d75) (w 0x3b6c3eb43ad9df2 0xef65dc87d6875f 0x158a1e2cca30fad 0xe44b943d18072)) (q (w 0xfae01c877887ab 0x1f5a1f9c8af0fad 0x3c943eb43f99ef6 0x10062f18f7087ff) (w 0x3f32203c039196d 0xe460d44198072 0x10762f18b8c8837 0x3d12210d0090fad)))))) (q (q (q (q (q (w 0x178c4bb44258072 0x10ee2f19098886b 0x8ca21fc0391465 0xe47dc42338bc6) (w 0x112e47287d6888b 0x290a206c5e30819 0x2c643eb445d8bc6 0x119660287d688c3)) (q (w 0x1f5a233ce510fad 0x400c3eb44759c96 0x12062f18b3a88ff 0x2b1a241c039134d) (w 0x424a257c7d70072 0x26e43eb44b38072 0x137e2f18e2689b7 0x2aba271cff10fad))) (q (q (w 0x334c3eb44e78072 0x141677e87d689d7 0x1f5a283c8d70fad 0x3cb43eb451b8b9a) (w 0x14ce01c88ce8a3b 0x28722a4ce2b0fad 0xe4504454f8072 0x158e81c87d68aab)) (q (w 0x1f5a2b7c039151d 0x17f43eb457396b2 0x15e601c89988aef 0x3b522becfa90fad) (w 0x178c70f457f8072 0x163e01c87848b17 0x1f5a2cdc5e31ce1 0x178c54f45a39c0e)))) (q (q (q (w 0x170e39287d68b4b 0x22822e2c0391f75 0x178c4c345c78072 0x86e2f1821a8b93) (w 0x20a22e6ce0f0fad 0x28bc3eb45d18072 0x175651b87d68ba7 0x43e22ebc8ef0fad)) (q (w 0xe456845e58072 0x1f601c807c8bd3 0x40ea075c03901d5 0xe44b845ef8072) (w 0x17d601c90ec8be7 0x1f5a0aec03902b9 0x178c17b411d823a 0x17de31c87d685ef))) (q (q (w 0xc22fcc03917c1 0xe44fb40318072 0x100e01c84028bf7 0x12b20d0c1a10fad) (w 0x121c3eb44ad8072 0xc4618887d6890f 0xf7a195c0390655 0x178c1fb43df8072)) (q (w 0xe3e01c838e87ef 0x1f5a20fc039083d 0xe4017419b8336 0xa0e01c8282805f) (w 0x6da2fec5e32109 0xe424241b78072 0xfee1fd87d6890b 0xbb222ac03908a9))))) (q (q (q (q (w 0x23043eb42ed8072 0x3e01c800e8bff 0x1f5a300c03912bd 0xe423943dd87ba) (w 0xb6616c87d68073 0x1f5a239d0130fad 0xc6c3eb40ab8156 0x31606287d68637)) (q (w 0x1f5a02dc05b0fad 0x178c02c40838106 0x13bc00084f480b3 0x178e42e87fa8003) (w 0x173c12982391175 0x16cc12980bc8473 0x181e0b0891a817b 0xa3a304c26b0ee5))) (q (q (w 0x9ea305c4c12196 0x114c25b860f918e 0x185617885e88c27 0x13041b183d1067d) (w 0x180c098433f8206 0x185e13f81f087a3 0x19cc338859d1b95 0xa4c27c8f148c33)) (q (w 0x187613586ec8c37 0x1f443e988f31b65 0x3f42a081148c3f 0x18860b18b868a83) (w 0x16963f3827f0b49 0x9ba2f7c27f0bdd 0x1552311c0990c06 0x12a40c846258322)))) (q (q (q (w 0x46608c87ec8c4f 0x18ae5ff86d304ed 0x18b682b801f1e81 0x13d2317c61d0165) (w 0x3ce2263c9eb098e 0x40f205cc0b90256 0xb462b806100fe 0x1840d584c6805b)) (q (w 0xae0158087011a 0x1844f580b901e9 0x2e6254847280ff 0x20207ac2710131) (w 0x174612408188a6 0x152c0e78b528257 0x3c7a16dc2db01da 0xd7c2f4447382a2))) (q (q (w 0x19cc2cb89ea898f 0xe24840883b1356 0xe26268801702a6 0xdfc88884230ce5) (w 0x5c4754597802e 0x18e641f82928c63 0x1f12226c44d175d 0x1ea2060c80b0182)) (q (w 0x7fc1b6463b8276 0x13341e383f10bc2 0x2ecc2cf87dd08ee 0x7460b2863b03a2) (w 0x11de0b2837d0745 0x13ca0e8c01703a1 0x18ee6cf85e107e2 0x26b4279849104dd))))))) (q (q (q (q (q (q (w 0x2fc47184d10182 0x167c339866f0c06 0x2fe0e880170276 0x58411d89ad0c75) (w 0x2fc0ff813b0b3e 0x11a05fc1d1002e 0x4ec4718939002e 0x23146084047817e)) (q (w 0x11c00b813b1e7e 0x36641248a26808f 0x116c2e840bf82c2 0x113429790148183) (w 0x18ee789880283a3 0xe362cf838d1ec1 0x5840b2812320cd 0x48e16388e30b9e))) (q (q (w 0x11a231eccb90f99 0x1a543ae87390a86 0x150e17482ef0d66 0x16cc3e482111c45) (w 0x139c2f483570a6a 0x16f43fc85430806 0x11c2cf81e90cae 0x1cfc13b87570e5e)) (q (w 0x8c47c345358526 0x100c23587c902e6 0x1cbc0f485bd09ce 0x17b413a854304ee) (w 0x14d41be866f0c06 0x167c0f486570b7a 0x9dc3ab872f008e 0x14d64ce8ca088d7)))) (q (q (q (w 0x19bc25c86030061 0x11ac121837d0ce6 0x73c29a86350b3e 0x388c0dc841c8063) (w 0x20141be84f9100a 0xb1c29a80310fea 0xa4c39f81cf02ca 0x17a43fa40318246)) (q (w 0xdb423b87e506ae 0xc43e842438b3e 0x48c02382c70486 0xd7408189648063) (w 0x90e01880a90d3a 0x252c33786030b49 0x153c21281b906ae 0x167c16382430206))) (q (q (w 0x90e01881cf0246 0x18321bec4f90f7d 0x167c33786030a6a 0xbcc1be854288d7) (w 0xd5c0fc85e91296 0x1f4412187bb08d6 0x9fc13b872f0eae 0x195c2de81cf0062)) (q (w 0x48c1c6804703d2 0x180c58680be8063 0x90e2cf866f06da 0x180c07482f30b0d) (w 0x14bc3ec88951766 0x7fc4b285db1626 0x9fc12183571f5a 0x16c41c6859f058e))))) (q (q (q (q (w 0x20bc054869d0062 0x90e09182770eae 0x3eb405284491199 0x2fe2cf80bf14ea) (w 0x3a430185470cd9 0x1fd40d986f1105e 0x176c29787ff0fca 0xd5c0ff82430b62)) (q (w 0xc405f836d08ee 0x48c023859f058e 0x2fe28d85d28063 0x14bc39790150fa1) (w 0x34742f087c904ee 0x167c11d8547135a 0x1e42121c031017e 0x8ac02383eb212e))) (q (q (w 0x90e091824304b6 0x368c6cf83f10bc1 0x90c33981ff135a 0x167c11d801702c2) (w 0x1e6a11dc031017e 0x202c40a81d1088a 0x260a0e8c2770e5e 0x14bc22685e10806)) (q (w 0x9dc41781d101d2 0x34743e48603008e 0x11f44d6889512ea 0xd5c37386730cde) (w 0x48c018859f0476 0x1b9c09182c712de 0x167c11d83570062 0x11e1ce8cbe8063)))) (q (q (q (w 0x2c2091c4d11c8d 0x40c0658c1f01ca 0x1e843da80330f9a 0x343e584d10972) (w 0x29429440b18246 0x1b7431e843502d2 0xcc05482e7064a 0xfb41f183ef012e)) (q (w 0x22544f582ff0292 0x2c409d816511c6 0x1f2c26684c9002e 0x4b204bcec9001a) (w 0x4ec27483ef10fa 0x139404b8ec90162 0x1334764889505fe 0x5ba04bc0b1002e))) (q (q (w 0x25c05880171432 0x2c630180f4812f 0x59a07ac4f71995 0x32c31541039afe) (w 0x52628980a48247 0x2468581dd0149 0x8ee17981b283a3 0x3b2121ceb3051d)) (q (w 0x74a073c87901ce 0x224212dc3c30a96 0x203217fc3b70582 0xf4a1bec7b90ed2) (w 0x18244bf438d8982 0xf4e2c2861a873b 0x1fd21f1c1ef0395 0x1fd21f8c7fb1506)))))) (q (q (q (q (q (w 0x264a1bec37d0f72 0x25bc54144038176 0x1f3a21ac7d50f9e 0xc8444344458832) (w 0x2de05b812e8893 0x1352189c5af0625 0xdd405e444d8196 0x16aa05ec2530772)) (q (w 0x11b478343758c0e 0x3c6c1ce85e907d6 0x122c229806a873b 0xa3c0f88a1504e2) (w 0x14bc351406b8196 0x10fc0b483c90a1e 0x1e8417c844d0a3e 0xa3c50a80a90dba))) (q (q (w 0x1f3c523813c88d7 0x18d410e846a88ef 0x132663d8dde88d7 0x162a266c0ff0c25) (w 0x3b5c26683bd0c1e 0x39f46c044cd81fe 0x2e1226ac165061a 0x1461af8b8300a2)) (q (w 0x8ec11583571bc1 0x3102272c2f3015a 0x3b1c19c44e983da 0x143e15c82a08673) (w 0x144e37a89150159 0x135428dcea702cd 0x13c4867845089ab 0x5c4e084170b2e)))) (q (q (q (w 0x534594452989a2 0xe4209ac135026e 0x2cc20fcc2c103f2 0xb060f381e307f6) (w 0x32b40c789c91481 0x315c25590788723 0x7e4062813509ba 0x19ec1c8800d07f6)) (q (w 0x118c15b81d713e6 0x1c026804907fe 0x79a024c2a10006 0x31209ac3fb0312) (w 0x3ec421681e798ae 0x2d8c2a58645078e 0x78c0b081fd03f6 0x327409a801f0542))) (q (q (w 0x7e40bf847483f3 0x75c1e283490686 0x19ec20483ff08c6 0x7e664e8049026a) (w 0x15240c58d0702cd 0xed406243ff88c2 0x2934216864518ae 0x135a216c01f078e)) (q (w 0x90a097c4dd025e 0x409b80c521e6 0x276229809d025e 0x31487981f10f95) (w 0x26c0978001026e 0x22404e80f304e2 0x194c1e483e905ce 0xf04252854b0a4a))))) (q (q (q (q (w 0x7ec4b08633085a 0xffc0f2816503fa 0x1184160817f0432 0x7c09a81f9000a) (w 0x327402484090cf6 0x152c61240018542 0xf140c680088093 0x3dc1008cec8137)) (q (w 0x136426e80af025e 0x152c09584cf000a 0x2840ca818f078e 0x29047f9809b000a) (w 0x136426e80f303ae 0x120a04dc351099e 0x1914526409d8972 0x3146b082ff17da))) (q (q (w 0x2862d184dd0cf2 0x27664e84530139 0x28400089610135 0x6540c58d0b0722) (w 0x59c002800708c2 0x29042d180f3056e 0x19e414b809d03ae 0x2cbc216409b89b2)) (q (w 0x3e7c000892903f6 0x59c02d867906a2 0x342c62b8fea8003 0xedc06240a1965e) (w 0x19e45268c570c8a 0x28a057c5a309ba 0x152c72d8525003a 0x16c05080af1ac2)))) (q (q (q (w 0x29042d182b702ce 0xf1400084d90cf2 0x168c07982b7080a 0x75c26c86791482) (w 0x26c64e8297013a 0x343b781e68003 0x27407981d70002 0x2da2000c29709b2)) (q (w 0x17440f8862b0c06 0x22c0ff8266803b 0x6ac0d883be8137 0xe0428d81670672) (w 0x4a41bb837b111a 0x2761c284870242 0x258c6828c5d02cd 0x22da050c5b703b6))) (q (q (w 0x31d422040a38cf2 0x2be2a98679003e 0x194c27a855718ad 0x3de19380c50952) (w 0xeec12e8ccd19d5 0x1f3a090c13b0646 0x3f8c4c741298126 0x6b4094801f0276)) (q (w 0x133c089412b932e 0x7c4e684f50286 0x44c811898e8227 0x7c06281290256) (w 0x3da089c1210276 0x44c09d8995003e 0x3da089c1130952 0x6bc76080c5029a))))))))) (q (q (q (q (q (q (q (q (w 0xc9c00f84a90ca6 0x30c171819081ef 0x4ae52385c48243 0x155c62b84f502a2) (w 0x31400f86530a5e 0x1f7a097c26b0e92 0x41ac1e68a830a26 0x3cc22982431a1a)) (q (w 0x6443e582d104e2 0x140c1738317034a 0x19e413b86d70152 0x6541fd804a826b) (w 0x58c06181911086 0x12e062801702c2 0x12c09bc5550fa1 0x124415c84e109b2))) (q (q (w 0x44c2818135025e 0x1cf4727413581ee 0x3f94295417f84f6 0x153433c83170306) (w 0x63e27b817e8317 0x5c6db812f16de 0x393a097c54d0cf2 0x1cf4097900f09ee)) (q (w 0x19e46db813504f6 0x38044c2412f802e 0x194c301852f0faa 0xeec0a984e11102) (w 0x5c6db812f0646 0x443e4412f8cf2 0x4d412e8ccd0aaa 0x3dc0d18121002e)))) (q (q (q (w 0x6bc32984e10922 0x149a008c12f0356 0x19e400b8011031e 0x4609781af0346) (w 0x31457f835702b9 0x127c0088d6b151a 0x6bc32984e109b2 0x19e4097822b0356)) (q (w 0x5c07b811302c6 0x124409b4011803e 0x6ac0d781210ca6 0x4464e80f70346) (w 0x89c046826c825f 0x194c17381a50362 0x110427a8c570aae 0x14da09ac01f0cf2))) (q (q (w 0x9dc36981350922 0x127c053804a826b 0x6a40e4864d09b2 0x64483d83170242) (w 0x3dc0b081350186 0x4464e812f018a 0x14bc095404b8226 0x962053c26b0e92)) (q (w 0x1104053865305ce 0x19e402584e102a2 0x12e08980c5003e 0x13841c981c90145) (w 0x92c6668e6302a6 0xc8c00b816102c6 0x12c1918c2319d6 0xbc426340118022))))) (q (q (q (q (w 0x8dc1188b048097 0x1c434440a383e6 0x9e457b407380e6 0x21c485185dc814f) (w 0x1be207bc6790492 0x12c425b803d163e 0x116c24b849313b2 0x48680d84668227)) (q (w 0x2a445486f50071 0x34d44a382cc825f 0x6a46c041358cf2 0x282a0b0c3171456) (w 0x75420e40a7814e 0x178c2f4418f86f6 0x6745ee41a3900e 0x1bd434e813d0366))) (q (q (w 0x67639c853e827b 0x11a016c02d00fd 0x5cc2264047873e 0x6962e6867a80ff) (w 0x136a0d4c6890bf1 0x2c40f8409d813a 0x5c1d040b184de 0x6be00b89c0835b)) (q (w 0x30420e4c01716b9 0x3487941d7802e 0x2160b2808483cb 0x63a0f3cf931e7d) (w 0x5c206418f82ca 0x7e653d850283e7 0x2bca0fdc18d0585 0x1e243e687db046a)))) (q (q (q (w 0x1ed2124c7c90433 0x92e3e787db1f4e 0x31c2016c02d010d 0x89418682679476) (w 0x18e4525426d8546 0xade1ab85e884f3 0x7c414785e707e9 0xae617c80cb0bea)) (q (w 0x17c0a890b320f1 0xb0e10e8ff88583 0xb463ea87d90fa2 0xea016c1510059) (w 0x55c0468167048e 0x340128a0f0616 0x3a0c3e44025803e 0x34290822b046e))) (q (q (w 0x1e9c3b3880a8077 0x343ea803b1006 0xbfe52385008077 0x34173803b004a) (w 0x5c13586ed0cf2 0x34c1f382e2804b 0xb460f582d08077 0x94149883f0076)) (q (w 0x3272012c00d0f9e 0x5e449a84f7006a 0x2a9c0f5403b8cf2 0x1bb43e4809f05ce) (w 0x1f541af826b0076 0x16043ed87cd0fb2 0x5c0018025031a 0x3dc7b787c8804b)))))) (q (q (q (q (q (w 0xb940b38eb704e2 0x2a9c069830b03f6 0x63400f8005141e 0x10fc4f686fc8077) (w 0xec07bc21d03d6 0x9ac13d86ed0dc2 0x9400f86790fb2 0x5c2c087db06be)) (q (w 0x3dc3ec403b8f9a 0xa8207bc26b0dda 0xf0c301860509ee 0x14bc2ae81250a22) (w 0x1dcc47d85df0b06 0x496149883f04d6 0x1f24606802d19b1 0xb8c42a827111ba))) (q (q (w 0x8ac28082e714f2 0x3dc50780d3024a 0x9ac13d86ed0dc2 0x3f1c3ec87d106be) (w 0x19e400687db0f9e 0xec0128017003e 0xd9c181868c804b 0x1bb462883eb09ce)) (q (w 0x943e6402d84d6 0x3140a680fa804b 0xb8c42a85fd11ba 0x1e7406984a914f2) (w 0x14006831900ce 0x4a4011403b804a 0x14bc70881670582 0x1f6c7e387d10a2a)))) (q (q (q (w 0x947fa801f000a 0xa4c41f826b0dda 0x5c00681690302 0x34a420d40238076) (w 0xdf476f81cf0b16 0x1f3438e8003018a 0x3ee00b800d1ec6 0x3ec3e688dd0045)) (q (w 0x382409440238f92 0x27c5c187d50276 0x59c0bcc7db06be 0xb8c1738317061a) (w 0x1bb43e680fb0046 0x7c00687c904d6 0x8e01d8025002e 0xfdc172806302cd))) (q (q (w 0xc0c38d1b1f7a 0x5e43e643278cf2 0xb9c765826b0dda 0x6340fd82e3018a) (w 0x3419387c90046 0x9400b801f000a 0x39431540238076 0x1e842ea850115e6)) (q (w 0x1f343ea82370fb6 0x9ac14986ed0e7e 0xec00b800d0f92 0x151429684f70186) (w 0x6400d86790a56 0x33920bcc0250046 0x350c53c849104e2 0x346c0818c9d1d96))))) (q (q (q (q (w 0x14ac27b8179126a 0x9433c80030a5a 0x8c00c801b0186 0x10c41be815c8207) (w 0x29e426c82b50222 0x1df41868d431102 0x5c002800d1f12 0x44601d80251fea)) (q (w 0x4440b384df0021 0xc68d8d770456 0x44600c80250cf2 0x59c00883171e15) (w 0xad4099415d804a 0x350c4408a7909b2 0x3fd47c4877d061a 0x4a41244025804a))) (q (q (w 0x3ec012815d0582 0x4c00c81030222 0x7c002800d0046 0x8e01d8ff5002e) (w 0x54402f809b20f1 0x1f3a012c165000a 0x302011c00d0046 0x9c400b803b838a)) (q (w 0x63403380d305ca 0x13540a88fe880cf 0x14cc42f87d90f12 0xb9417380131f6a) (w 0x8c00f800d05be 0x5c2c087db031a 0x1e8413587650dda 0x192455187888137)))) (q (q (q (w 0x149c299885f18ae 0x360427b82e7165e 0x26c138803b0be2 0x9dc37687570f42) (w 0x7c33c800d04d6 0x1f6c22d818d0046 0xee00b858100ce 0x19e6af80a50a59)) (q (w 0x26e0c68cab1452 0x6e0c6801b00cd 0x6c172828b1769 0x19e401d87c90136) (w 0x15b200dc18d0046 0x1bb439d87d31dae 0x11bc27a813b015a 0x3e243be80990ae6))) (q (q (w 0x19e46bb8bb50456 0x327409c8581003e 0x6341c382e7040e 0x2740dc83fb09ee) (w 0x3400d80c50046 0x1f241c58cd88077 0x327404e80130076 0x63400d8207018a)) (q (w 0x8c00f8003001a 0xa3c50a81848037 0x19e28183fb0077 0x26201dc0c30075) (w 0x29843be83c308c6 0x3477781ab1252 0x234c66c409b803e 0x15c426a809b01a7))))))) (q (q (q (q (q (q (w 0xfec062809d03aa 0x19c01d83870272 0x3406180130032 0x834011801f000a) (w 0x17743ea40138036 0x101c366822b11b2 0x140c0dc85710152 0xfec062809d02d2)) (q (w 0x7c33c800d040e 0x66009801b0046 0x3446e81811895 0x23c0a886ee8077) (w 0x3bbc72981b1141e 0xec17182e505ce 0xf04358898b19b2 0x5c33c800d14ca))) (q (q (w 0x4c1068023003e 0xee00d8019039e 0x33642d6815120f1 0x1e5c50785df0dde) (w 0xa2c7298a730692 0xb8c17283d705ce 0x19e40028003001a 0x834011801f002e)) (q (w 0x8ac06940678026 0x39f44808217021e 0xec033816911ba 0x1400181090372) (w 0x73c1068023003e 0x6c00c80a90d9a 0xdd41c7843a8077 0x210c171827105ce)))) (q (q (q (w 0x78c43387970302 0x5c33c80030076 0x1d94009820d0046 0x6c13b875704d6) (w 0x9c41d8403b8032 0x1d5c00982e500cf 0x6c00c808f84ee 0x43c0a880868137)) (q (w 0x7fc100835119b2 0x7c0028003214a 0x443a043c20d0046 0x34e04488d3040a) (w 0xc10b81b919b2 0x1b34011801f000a 0x8242dd40fb8152 0x1f3c044808d164e))) (q (q (w 0x34a044c01f19b2 0x8c00f80050006 0x21c04480fa800b 0x3404d816911ba) (w 0x14e401d801b041a 0x73c01180030076 0xe2a01dc01b0032 0x1bba044c00311ba)) (q (w 0xb9c18c8349004a 0x336404482e305ca 0x3485281fd0bba 0x83400f80170cf2) (w 0x135429c8ea70026 0x6c00c81cf0076 0xec2009c0030046 0x9613882770eae))))) (q (q (q (q (w 0xec26a8539011d 0x8c00d8019039e 0x14bc6f640898006 0x3ec002878b0bbe) (w 0x2240b488dd010e 0x135429c87d10026 0x73c149883f0076 0xc006820d0032)) (q (w 0x6c011801f0cf2 0xb9413883a68007 0x1f240c388e10186 0xa3c50a87d10006) (w 0x140c1fd82770eae 0x61c42880230036 0xe01180030f92 0x162db8e9d0445))) (q (q (w 0x20dc5a586030101 0xcec021833c8027 0x3b141cd833a8033 0x9dc05486d70d3a) (w 0x3c30d401b84fe 0x8e28685ec801f 0xb3a01dc5591955 0xcb2021c2e702d2)) (q (w 0x3fc68340819a42 0x2260dc8e6e810f 0x2361158c5b1079 0x262047d0731c25) (w 0x23a034c06900da 0x262047cc7d159e 0x3e3a04dc2bd0562 0x8a2030c061057e)))) (q (q (q (w 0x1092069c22721ea 0xe6c30b40fb9dbe 0x8843e44103884a 0x1f22087c22b0213) (w 0x107c074411184aa 0xbb434b82768267 0x6ec164833a82bb 0xe6c039868d027e)) (q (w 0x4fe36682ef05d2 0x5e6325862903a5 0x15d20c0c27f0181 0x361c32741878326) (w 0x7343e4418d861a 0xe434a84268327 0x1bb43b9830105f6 0x1f220d5c26b0bd2))) (q (q (w 0x13dc4bc41b19a0a 0x74e50b8166839b 0x15141af86870fa9 0x1f6c3e781850f9a) (w 0x3fcc17080c3031a 0x5940bc830d0c9e 0x87400b849102c6 0x1bb41478a15001a)) (q (w 0x1bec046416384d6 0xe407184bd030a 0x1f345798b830576 0x5c24887db0f9e) (w 0xa3c50a800d043a 0x126413587730dda 0x406c1a64039892a 0x162c1c681d50f6a)))))) (q (q (q (q (q (w 0x59c0c38d0701fe 0x58c01c81610fb6 0xc10e80170922 0xe63d0828f0e3a) (w 0x1f2c22d827f0039 0xe40c8821d0f9a 0x2494527864e81c7 0xf3c1408adc82c3)) (q (w 0x116c8548243003a 0x58e147871d0f96 0xd5c1d486150f9d 0x9c4683834f02ce) (w 0x1f2c0c2845b003a 0x38c0b180ff02c2 0x87400b8491092a 0xe41478a150322))) (q (q (w 0x96c0b7401d8f42 0x13d400b80e1030a 0x2854248801f0276 0x1e8410e801d051e) (w 0xe60758788803b 0x59c1af81e90355 0x4400682a30f9e 0x38e3e680170fb6)) (q (w 0x13f425e86fb0e51 0x3adc3ea8e4f066e 0x1f6c28482d9193a 0x23c02e8cea82c3) (w 0x1f3c28e815302ce 0x1f2c25787b50096 0x12443ed87cd01c6 0x4424a8499002e)))) (q (q (q (w 0x341a047c01d043a 0x4e40628167111a 0x4400680030546 0xd4407f8b2081c7) (w 0x59c37d805b097a 0x13f40dc85490e52 0x359c727857909ee 0x142416c8c9d1d6e)) (q (w 0x5c3ed8011003e 0x49e138812680b7 0x58e0b98fab05aa 0x91c612852f0b89) (w 0x33bc1f28e250456 0xef40b381630f92 0x1f447e3824308a6 0x1cf436e872f00b6))) (q (q (w 0x2a413b871d0e92 0x1f2c147826b04f6 0x125404780e30322 0x19e410e80110932) (w 0x23e3d0801d0922 0x16fc3e88fc70695 0x18bc3e98eb70b82 0x1f5419b82931bf2)) (q (w 0x4a40b3835f1eda 0x19e400682a30f9e 0x7400880e50972 0x1f3400b87db043a) (w 0x4ec27a816f0786 0x5e6248801f011e 0x12d404c833507a1 0x5dc12189d908a6))))) (q (q (q (q (w 0x58416987d11f8e 0x1c743b9873d0dba 0x9ec054827104fa 0x1f2c0f8828f04d6) (w 0x5c3ed87cd02f2 0x7c09d84f50972 0x126407280e10922 0x874008808f092a)) (q (w 0x14740e94161803a 0x1f447e381cc82ef 0x5dc02d8577184a 0x1c7439e872f2036) (w 0x9ec13b8d6104e2 0x1f2c0b781f1051e 0x874008816101c6 0x3840728499092a))) (q (q (w 0x4ec27a801d002e 0x1e84248801f011e 0x28540c88bfe803b 0xd6c74c408f851e) (w 0x1f2427b902081c3 0x38e33c88e90a4a 0x2c2072c4470f91 0xbe4058c28f0756)) (q (w 0x28605087c882c3 0x274a0bbc01d0c55 0x343ed87cf03d6 0x7400b87d90f96) (w 0x6362aa880282f3 0x407a0d5c5550fd1 0x1bb43ed848d1706 0x74147826b142a)))) (q (q (q (w 0x138a0e9c305002e 0x31400181d3056e 0x3274006818d060a 0x327400e81ab003a) (w 0x1f3c12683da831b 0x6443e8800d04d6 0x5e464e87d9031a 0x5e600e801f0cf2)) (q (w 0x1f62091c01d0246 0x5e4065812302c2 0x340474123803a 0x18ac06f89d2811f) (w 0x1f6400b801d0fb6 0x1e5c09087cc82f3 0x14bc3ea85df01ee 0x1f443e7843f1ff2))) (q (q (w 0x1f6c09b80c301be 0x19e400680030156 0x5e464e87d9003e 0x63600e80170246) (w 0x6ae0c8801d026d 0x6340c881610f95 0x7409181790fb2 0x1f3c18289d28247)) (q (w 0x5c04787d90fb6 0xc143e7408f803a 0x5e605887ca82c3 0x1f320b0c1610fb1) (w 0xf2422980e3075a 0x14bc301848d0916 0x10fc1378a150e7a 0x5e43e9828f04f6)))))))) (q (q (q (q (q (q (w 0x1f64047813702c2 0x1f32071c01d0246 0x17a45c1835708ce 0x58613586ed0322) (w 0x37e417584bd060d 0xd7c07b8d670faa 0x1f4c22a801f0cf2 0x9ac3b987490dda)) (q (w 0xc140b0826f0c22 0x1f6c3e781910006 0x743ec831b01c6 0x5e600b8123011e) (w 0x1f3409c88430241 0x30c0c8800302f2 0x23c091831b01c6 0x19e423587ca811f))) (q (q (w 0x1e843ec808f001a 0xa8c1338224811f 0x44071c1671d96 0x15140a480e68247) (w 0x3d243e641498cf2 0x15143e48ea50faa 0x1f6c708803b1d96 0x18ac00b80c30322)) (q (w 0x5960b2808f003a 0x23414190312151 0x31c0c880c90796 0x1f6c60082bb170a) (w 0x1bb422d862b002e 0xa3c1358a150e3a 0x236284801d0f9a 0x61c0b380872151)))) (q (q (q (w 0xf2c001818b0506 0x31c0c880c90fb6 0x5c50a871d0912 0x74147845b0c56) (w 0x234043c509011e 0x1f42046c7cf02ca 0x7404681658566 0x9c4266834e811b)) (q (w 0x12c0f883570f9a 0x1f2c0c882f10c2a 0x5c3ed808f04da 0x9c417881f082f3) (w 0xe141a687cb0322 0xd5c1af81b90f9a 0x1f546b3839d0af2 0x1f6c0bc81670b86))) (q (q (w 0x327475b87cf002e 0x23c04680110c6a 0xa1c00c869082f3 0xd7c15d830102be) (w 0x3240b086ed0dc2 0x9ac13d87cd018e 0xc3ed81210aaa 0x1f3c3e88017018a)) (q (w 0x7a41638179003a 0x23c008826d02ce 0x18943e8408d811a 0x2340bc81aa82c3) (w 0x18404387cc811b 0x13d454e898f020e 0x3fc25c84bd0976 0xf2c14190a90962))))) (q (q (q (q (w 0x231c36987db1802 0x31c064801f002e 0x391c094827b04ee 0x23c00e845b0c56) (w 0x18604685090276 0x193c15a84d90f8d 0x26c2be80690132 0x1b4c2458453077a)) (q (w 0x38c036819104ee 0x23c008801d02ce 0x127c042808a80d3 0x1f52036c05f09ea) (w 0x48475b87cd066e 0x5c3ed80110006 0x136462b80490972 0x7c0348f9900da))) (q (q (w 0x23409d8e470252 0x12604780610022 0x59c280805f1571 0x4413681210dea) (w 0x4dc06f81650152 0x6ac72381290006 0x23c00e801f002e 0x126024808d0276)) (q (w 0x124006819102ed 0xc742be889280bf 0x3c9c29640618a3a 0x5fc33c84f7024e) (w 0x1840b385c30f96 0x123424583c908a6 0x2a413b86dd0da6 0x64400b801d193a)))) (q (q (q (w 0x17c0088049001a 0x12400681ab011e 0x12633c8bee803b 0x34a00ec01d0f41) (w 0x74201dccab0076 0x20d45538cab01a2 0x7433c851305ce 0x62401d405f8312)) (q (w 0x18622e874c8077 0x1a600e83150465 0xc643298bc71a85 0x17c2c0406d803a) (w 0x216675805f8152 0x1ad4016cc550059 0x1f6422d831f09f6 0x21e3e787db038a))) (q (q (w 0x59c153830b00aa 0x740428bd304c2 0x14242b08017003e 0x22042c05f0f92) (w 0xd5c3e689031686 0x3e047a4824b05ce 0x1f3c3ed87d51506 0x1f2413586ed010a)) (q (w 0xc00b801d00be 0x216138830880bf 0x1d5400e8a7100da 0x1f6c13b872f04f6) (w 0x214421406d802e 0x29942ca8167015e 0x30c248806d0626 0x3f1c0c281650fb6)))))) (w 0x73c00b86790fa2 0x9ec3aa828f142a 0x6d80be 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298199468923317624946),(1,14966775943),(2,76171182131347187582714022),(6,1581239),(7,307043890308155370335036063782),(8,136904164319346),(9,931034281038656337069954883672),(10,102816082436129),(11,2072799),(12,1414163272303001611),(13,34759015656392788417978390),(14,1826968),(15,1827025),(16,46524764912514075155380629188968103953),(17,111829918476949987696984103),(18,128658296954995),(20,139100771770541),(21,7674606730971666653329),(22,117270416733608749864181792),(23,13577312604387119996975),(24,139104395567159),(25,16980123835),(26,68727597850722),(27,68727262289997),(28,1657403835293728833),(29,1071983717189542038),(32,114852565094406978030247963),(33,1396217600518053938),(35,6369444173129997105282663248683041),(36,8892335060607070216352),(37,4611978784842451255321),(39,62129386946608),(40,53175488817531951890326901203159859232),(41,1080995317913796655),(42,1121528813870055577),(44,1121502422234980399),(45,60154585139554269985286814167194042440),(46,869290946961080477),(47,71032915302529800128585760),(48,5030631864864080928419142255894643),(49,100617462112370),(50,102816485367922),(51,1666460520424038515),(52,8228085627022210310259),(53,76473745082632742447276057),(54,72846451605904333567057952),(57,26105733138),(59,134155586650226),(61,129205569708205),(62,100065759666279),(63,11437526317883374034969),(64,8855495625552797491373),(65,9039963064638209630322),(67,5111781296412389065527849956794400),(68,6899906534668695191595),(73,83572547919905),(75,1139532212229529633),(76,134154512908402),(78,842273747042017394),(79,11806425149670160793647),(80,129205166882862),(81,37480722140570882396266543),(82,15705333875),(83,1139543212849717474),(84,432),(85,105563586183201),(86,1441187618644951072),(88,4464625524577501896726),(89,1441187618913452080),(90,819754100241612915),(91,56826191963904516446953612),(92,136901345615986),(93,139104933027954),(94,8892384591956231446688),(95,1139547611097047154),(96,7785570354),(98,122608432676978),(107,1693419988130136120),(108,1657393389933232205),(109,1693419988130267224),(112,411078048215947592297046454630857218318378),(114,9298217485518836817966),(115,76171514199768712947187827),(116,1693419988130267192),(117,1657386792527601681),(118,9298280541962477576307),(119,4462667441652123926058495919726737),(120,1612415118556930146),(121,124258908258418),(122,108208048433061136637419590),(123,614091106047767409137254146107),(124,1121502422638174368),(125,702624767815409719),(126,1657386792527724592),(129,34759015656392787813941270),(130,1657386792527921232),(132,96768433111086),(133,1711436585663037532),(134,1711436585126035516),(135,93469628833838),(136,132503030603822),(137,856755456956051000494106230790),(138,1657386792527921200),(140,594266229594006014790428229686),(141,16175194158),(142,1139547609419292786),(143,1080969473349353504),(144,6899906534668695027826),(145,1121518915044081778),(146,2765620476368707398075550139465992251353120828),(148,105563317993505),(149,1657456617153757288),(150,66801121396443998319747208),(151,1032517256365834600309840109600),(152,1711436585662906428),(153,63145956778113885530151118148204986424),(154,71032730835086314187382899),(156,102816619585650),(158,8782565628357388804040473824280608),(159,8783060804373066053655636757192722),(160,1396148323769171987),(161,136905641074802),(164,5111783787106089098160602065789043),(165,106114617417881),(170,9298276030114432434290),(174,299615947804099218073278840870),(175,222104838832168),(176,126456052252760),(177,108210298300751406101291030),(178,15435980888),(182,1612345298024603689),(183,1810632),(186,1666395641519497271),(190,76473413581726353521352849),(192,63779392413751),(194,188031924330518),(199,8670811987840976789619),(200,12215058455),(201,102815948431406),(202,100617327632498),(205,1139547609688113266),(206,15053047625036465766440),(208,1139527816330846322),(209,72542633564357355064721440),(210,999901933895573618),(211,1612425022148493410),(212,63144820480369490011009666832805216262),(214,139102717714577),(215,139102986510496),(216,1071959527262470190),(217,1441187618913452064),(218,1657386792259289136),(219,37782879758955350617096239),(222,1558374124400377915),(223,2535600817310994151401200980156456),(224,563013182521360466),(226,138555109056627),(227,126039851265291476894408730),(228,1139543212648112288),(230,1612416774937829446),(231,15436898419),(235,139104932724896),(236,1085494518756008105),(240,188031051915286),(242,12953329687),(243,1121528813265879197),(245,136349642924089),(248,30790016974870),(249,9335169500119573962867),(252,8892366596250828931247),(259,842273746773524594),(261,66524144877593),(268,9297996761849504587808),(269,8634112159971267207218),(270,16644243545),(271,842266599142613106),(284,9187564043224099520687),(285,11806461178467179749408),(289,5503500310),(290,139104932602001),(292,9297996778347480752160),(293,96723363592960381536296992),(294,1020135438933372122257709858841),(296,596759036515835473191528243345),(299,1139542662825287794),(300,1080969473349320736),(301,9298280536464919437427),(303,132504104542361),(305,8892402622298062061713),(308,9150666030035837780000),(309,413),(311,66528238829624),(315,420),(316,517972787999858726),(317,416),(324,34456525915544702910005271),(326,824258249356419210),(327,428),(329,424),(330,7181402194),(331,124259646742642),(332,124259109585010),(333,114860719424487788795879453),(334,563009332015751197),(335,76171514199764863985320051),(336,134155586928754),(338,69520134538887693346340978),(341,16040910894),(348,544998782736457753),(349,11806208973589042167833),(353,9150269674231335542840),(354,1121520564580032626),(357,1378133375638200343),(358,6899902034917157068915),(360,1117024664419500097),(364,75264524642104469267742834),(365,343046002905470160966308870908114554544243),(366,517972787932479526),(373,4464621020979015458849),(378,517290348698313165347014244998052143661104),(379,14832697459),(383,96723363809152959759122488),(387,4237642536536581450522740695042061408007585844),(391,1085489566725644433),(392,869297544567668850),(399,63779392733266),(405,481918149437284378),(407,1139547610090455154),(415,114860719424487788259008541),(416,7018337717187608683871306410328146),(432,1612425022148493350),(437,9298276030114096889970),(438,9335169526508390031475),(446,1135012671697158205),(448,842274297670066290),(449,1099002566443196530),(451,842274297670320242),(452,9335169500119708369053),(454,1558314198264684570),(455,113648325319807451179917368),(458,623996741834566266351730892914),(462,309521281802300121991927529504),(465,9335169523759611019379),(466,626472622134709627167352127603),(471,1139547610493157490),(472,1666460520423514162),(473,869298093518168209),(478,1121511768487010418),(489,4612203994514123972650),(490,481918149437308975),(494,1139547610426310770),(495,2535598340221989594370845293576240),(497,10994750418568285085706),(498,1071962826737049773),(501,35738154827808),(504,72542633564303475236790304),(505,1139547609419415666),(508,1139534962821079154),(509,124257364795506),(512,623997044287575753677247668339),(513,76473745650164371560136818),(515,26391433527334),(519,1630361895557636173),(523,16979796113),(524,1116992767508578336),(526,6936818044912748806259),(528,8338757084265414074482),(533,9298240006267967332527),(535,1135039054674198608),(538,9150666030035836985376),(540,224307956056145),(541,7505115550093174195750185911320626),(543,66527433523256),(546,1116998272918454304),(548,1085473624411078809),(549,69520134534379144305754226),(554,8389484629),(556,1139532766012244125),(559,1121528813870399654),(560,124255217016946),(562,6936818041062914310258),(564,921139219441970303187357696050),(565,130852085243959),(568,1139516820342177945),(569,122060287484049),(570,6936818041063652671602),(571,11806997176647462387744),(572,1135043461982658740),(573,9187478468783865331857),(575,9335110950026084720754),(576,851280397144834163),(577,15704227922),(578,2535598340524442603861469882122289),(590,1121502422705201312),(592,477898054246660987459260784778),(593,136903761952921),(598,292759817054060569),(599,68727127629853),(601,7718273050),(607,8892402622299068825760),(610,869290946692645017),(611,562985691509096480),(612,7121231436955415453849),(617,37480722275687667310362664),(618,1121499123834781831),(621,842273747041992818),(626,792358098593123057195991621664),(627,35737886392352),(628,32038784983802034270830602),(629,1139547610090733682),(640,11807051219845809373232),(642,1139547610090717298),(643,1139547610493419634),(647,134155586969714),(655,1540297597712261145),(660,1139513520800637081),(665,292764765258981393),(672,7464223873909382567510261274902572),(676,124257364779122),(679,517946396431958042),(680,139104932765880),(687,76473708761184222754504909),(689,1121523863517569138),(693,7708226831593123118503808989888592),(695,58830449360938),(698,842273747645841542),(699,8338923720201010036850),(700,7248633898),(701,71939757254717906410414250),(703,96722736381154319414001696),(704,1499200),(709,190231216021530),(710,60486364449180741304786930597185806368),(711,7181492304),(716,132504104550446),(717,111834272426513169860001842),(720,9335174026812032729202),(721,134155587002482),(723,1103450635766685788),(724,2072814),(725,5111781311226268831380319266767016),(737,1121528813869965426),(738,1657456613932204080),(739,13577938677313427013680),(740,1139539912904876147),(741,139104932995244),(743,139104932995265),(744,63779392602162),(746,13356483143141870551087),(747,1139531664151781490),(754,35738087669789),(756,35738154893344),(759,4243233054552609906714),(761,13873068562588793446456),(763,69520134538887693346193522),(765,85765933981738),(767,8892371076209278574706),(768,7708226811039945284971416212938800),(773,68726657622042),(778,292766964819165209),(780,9335137989766931775669),(781,517973337956999210),(782,321),(783,109416420787241579843117103),(784,9335174029561080242357),(785,7748434218219788238904),(787,136903761772567),(790,120959970517137),(791,35738154893360),(792,16980435119),(797,886434588446978270551398080559),(800,85772108693537),(808,1121530463204868153),(826,188024206442518),(832,13208413755560453562471),(836,213856219643910),(838,213308745809960),(842,224853617901608),(845,2810167),(846,3547451),(848,3514649),(853,3318049),(854,3350817),(855,216057524879400),(858,3187043),(859,6125540256393235927987932551790632),(861,164380478373928),(863,218258695880776),(865,164378196393990),(870,3547439),(871,3186995),(873,3449175),(875,3449143),(878,3547447),(880,3416379),(890,3547457),(896,224306009833544),(899,3514703),(910,3514715),(919,3449191),(926,3416427),(927,3481963),(931,222659225526348),(933,100616656707630),(935,76171182131347190803980458),(938,3416435),(939,3449203),(945,131955691233424),(949,869295894897623197),(957,1035911485299933273),(961,28723617905),(974,136905573720217),(985,1425425),(1032,1121518363744641169),(1046,562985690770702365),(1048,299615645461891771489036132384),(1050,127005875364010),(1051,13872496542763753201752),(1055,3481959),(1065,11142297321521979711530),(1066,828762948495417479),(1067,11806425149669892284448),(1074,11437787536558037327910),(1081,132506923163821),(1094,102814874558598),(1103,3481903),(1108,3416445),(1110,106114953126063),(1117,1085473625686343855),(1123,3416411),(1136,188024206712854),(1141,15503966383),(1145,128650578813027),(1154,72846562281880571306672304),(1155,3481969),(1174,16040878255),(1175,1918659564040838266886),(1178,8781704123664878059658),(1181,1117025211289878585),(1183,83571004350519),(1184,13208332681418425950255),(1187,1071985919098314891),(1189,1139543212648317098),(1197,8634098666218775191697),(1205,109417121718475983331745839),(1207,136352328237113),(1214,1080943079768596527),(1215,14020088508102268911676),(1221,74962293218737005958660296),(1223,16711885004),(1231,8486326530506415587462),(1232,106115020226720),(1234,1135043461982617789),(1240,122060287877280),(1241,626472622171621152805172674760),(1242,100617260679225),(1246,869297544030929050),(1248,122060556279968),(1249,139104060383445),(1257,563016481593032760),(1259,1085498366912733360),(1267,1121528813870252208),(1269,14564294809),(1272,76171514199766513923891408),(1279,869295894494912657),(1290,3514711),(1291,7121285484550198501536),(1292,122059280818321),(1301,1121523865061089449),(1304,16175161566),(1308,1058442131310518411),(1311,15772475614),(1315,131954281414705),(1317,13208386729564038815782),(1318,1071984270166999240),(1322,1080992019110232231),(1327,1121530461929537689),(1333,9150584974039846224024),(1334,869297544366366874),(1335,139104597409992),(1339,96718234826095207838384153),(1342,8633923006042299809964),(1345,508942495779250208),(1349,16175128798),(1354,1842040971433844776),(1364,195164521971718),(1365,1085489570752209041),(1366,122059549286545),(1377,188030649040918),(1378,76473450479738993235148974),(1383,136902151184556),(1387,1139544860908806301),(1392,3911169165215450349574),(1401,562985691509030944),(1410,37480832969660159670714408),(1418,22951952391),(1419,15772401839),(1424,190231215833114),(1425,222108463186019),(1426,990910679237238937),(1429,1630366294208208938),(1433,1139516821147566234),(1435,8707921672962651586720),(1439,1139543212648243404),(1441,1058449279075721355),(1443,96718677800186443045756969),(1449,623994324130717185556325417147),(1451,1058452027854921882),(1453,9298244509318174605513),(1457,71939646596776408078729384),(1461,1121528814004502732),(1463,1071984270166999257),(1469,891425033308082321392344514600),(1473,11806479192865622130720),(1484,129204428857483),(1487,16040943662),(1493,9298244509318174482601),(1496,9298244509318174679241),(1503,9187559539076595622088),(1505,4206335084795594637352),(1515,139104597401805),(1517,1842034374364004401),(1522,1396217601323360294),(1529,106114214731921),(1535,188024206589974),(1548,132504104632497),(1557,98967926202513),(1560,1139514622124163105),(1561,1117024664621359281),(1562,37783396502006285545832488),(1566,16174948399),(1569,1085496717980688557),(1576,11806479223652350337056),(1578,1747432393037717551),(1579,14832697501),(1582,102816485294234),(1596,1139516820744831129),(1597,106115020071065),(1601,623997044324487282064853745838),(1603,106115557032093),(1610,106115557187752),(1612,14832722058),(1613,11585118287070851620893),(1614,15772475506),(1618,6125438744705404038538038238920710),(1628,11437499272096421175334),(1632,1116998272919207993),(1634,96718677547955175890878481),(1638,1121502421832769696),(1640,9187564047075276095689),(1644,1179695),(1652,562985691509047338),(1653,1425552),(1655,8781492451183923945640),(1664,132502963740838),(1667,102816283992218),(1668,109420848037343917704527946),(1669,1071983720075149446),(1676,14832787602),(1688,7627097172625338603273428251639856),(1689,183625623142470),(1690,1058470169796796554),(1696,16175194339),(1700,53199082463666751790989448),(1702,9335151511563211866284),(1704,1071953480082858119),(1713,1135029165378240668),(1714,1121502421899878560),(1715,131957099831405),(1721,14228791441),(1725,132503232192687),(1728,1121499123901980838),(1733,13577348635934797389872),(1734,111225640025577860217970735),(1735,132503232192657),(1738,1135039612953878729),(1745,1085489570752692436),(1748,1117024664621359272),(1755,76171514199768713148104873),(1761,869297544769044625),(1774,13356005721448724783151),(1775,7121253956603625078937),(1776,1139543212648005808),(1778,16175055023),(1779,824257699600760999),(1780,8781474436785414463660),(1785,138553901154375),(1786,74962293209700666021634215),(1788,563009333223759931),(1791,12953329680),(1792,106113677533265),(1794,9298276032309361516649),(1796,8892267487368991449233),(1810,132503701938349),(1812,10201784459),(1815,1121502421430042769),(1827,105563586494497),(1831,1630441619681263714),(1833,842273747646120104),(1837,842272097640358027),(1839,106115288629368),(1840,842269349062525062),(1841,1121502422705234089),(1859,139100906021032),(1863,136903225057464),(1864,1121515614361501830),(1871,131951059410991),(1876,8781690634856765399174),(1883,15503081578),(1892,105563586428961),(1899,1917003),(1903,10469466139),(1907,28455182449),(1908,11806425149670160719904),(1914,4464621008333423632416),(1920,563012083009323025),(1922,747805852612901954708832616486),(1925,6863017558368784269427),(1926,222109000056931),(1927,37783396502000237560561704),(1931,136905573728409),(1933,563013732679901244),(1936,122056328028305),(1937,1657386792259166225),(1943,999917878760439953),(1944,9187347838004714799261),(1946,544971292731113504),(1951,1121528813266370720),(1952,122060555886737),(1955,106115490029721),(1956,4612194960923368480800),(1959,1121518366965891229),(1960,61479310120983581885907971940762877992),(1964,950361788171845811),(1970,136905573802137),(1972,1071985917487882413),(1973,75264524673627467636146349),(1978,130853696258094),(1980,9335174029561348661427),(1983,13429788193594314154028),(1984,508942496047685664),(1985,9335174029561348718773),(1986,544997684231667760),(1988,103916131229862),(1989,127005405601927),(1990,136904768495769),(2000,8781690634856765448326),(2001,130853696225326),(2002,15972311079),(2005,1612345298024587311),(2010,13872514559911175585817),(2018,106115221528729),(2019,1884231),(2028,37783396483980339681173563),(2043,563013732679901276),(2044,544997684231733304),(2051,911161652310523858267926855728),(2054,563016481593196636),(2058,1612345848115945519),(2060,132504104607790),(2061,103916399558813),(2067,1666395090622832695),(2072,222655064268806),(2073,1297062533420777496),(2082,108203104088588605979025455),(2086,69823805015474982675021977),(2092,869297544567718041),(2095,828762948696744074),(2097,869297544030847121),(2101,131956831289415),(2106,98967926177959),(2110,76473450479738993033724076),(2126,7674714824509750386828),(2127,122607359090854),(2132,190223229730842),(2141,139104395559032),(2144,702630269467648060),(2147,130853293572142),(2151,132506050601113),(2156,869297543829495962),(2158,14832787611),(2168,8486524694388450672815),(2171,869298094256513184),(2176,3408064),(2178,869297543963803801),(2180,76473708761184222754242733),(2181,11142342363015744405542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563008 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x774034828d02cd 0x743a7842b0102 0x2d0c2ba4069802e 0x92c1ab87cd133e) (w 0x1f547c08f490186 0x1f243e781850fb6 0x1bb450a806d00d2 0x17c0e7826b051e)) (q (w 0x1ed202fc003002e 0x36c2608491164a 0x7143ec845b052a 0x1d943ed87d302de) (w 0x39c526852f04d6 0x7c00e86791b2a 0x1a602f80a5002e 0x1f6c3e9845b0381))) (q (q (w 0x2063e8806d91e6 0x1a602f801700d2 0x3fc12580890f99 0x1f6c3ea8f492216) (w 0x1c7436687cf0b16 0x9ac14780a90dda 0x3aa40b481890f92 0xc00b86791a16)) (q (w 0x204034805f014a 0x14202fc01700be 0x9ec370826b0dda 0x52449d857e80a3) (w 0x21cc0b380510f9a 0x9ac376820d03b2 0x5c3ed87cb0ac2 0xb9c02a896e80d3)))) (q (q (q (w 0x8ac4f3808680ab 0x1540d980ad06ca 0x1f3c3ed80690f92 0x5c00f801d0ac2) (w 0x142402f826b0dda 0x1540e280e880d3 0x39c52687d90a5e 0x19e403480a51b2a)) (q (w 0x9ac3b28017003a 0x4040d4405580be 0x1ed41c684c106d2 0x3b40b784f5029a) (w 0x33c24881130fb2 0x6140b287db019a 0x1543e787cb1f8e 0x1bb400b801f003a))) (q (q (w 0x2854383826b0ee6 0x15602f828f0e3a 0x3c5a034cf4900a1 0xb9c4b785eb0c06) (w 0x74215857f09ee 0x21622d87cf002e 0x5bc64c84cf05b5 0x12a40a68b4309ea)) (q (w 0x3e0421a824b06ae 0x1a43e680850f92 0x7c00e86790ac2 0x9ec3aa826b0dda) (w 0x1f6c02f87cb0f9e 0x17e02a87d5002e 0x3bc2548c3316dd 0x1e240a6862d09ea))))) (q (q (q (q (w 0x3fc3e880eb0f6a 0x1b46b384b90982 0x17c05284830b16 0x1f3c3ed87d508b6) (w 0xa3c3a4871d00aa 0x7c00e867904d6 0xa7c27a4055802e 0x1041c6405f8952)) (q (w 0x342c0c487b28083 0x992034c6790006 0x63c09a85df032e 0x1f3424b852f0a7e) (w 0x25bc0ba89d301d2 0x51403a80690f96 0x1aac39a80410f6a 0x13dc27d87290d6a))) (q (q (w 0x17c3ec81c5006a 0x7406e86790a12 0x1dcc3b2813b003e 0x1d54147871d04d6) (w 0x5c3ed805504f6 0x1f6202fc5bd0ac2 0x5bc2c180ed201a 0x124427a8b370972)) (q (w 0x7c02f81cf02ca 0x5c3ed80550276 0x1ca4355814480bf 0x10427b84fb00d2) (w 0x1dcc00e80dd006a 0x1f6c147871d04d6 0x13d2020c509002e 0x74254825b02de)))) (q (q (q (w 0x274a034c017003e 0x13ec4b787290e8e 0x71401a8041006e 0x4ec28480690fb2) (w 0x158400b87db00aa 0xd0201ac05f0faa 0x59424884f50972 0x19e402f8035039e)) (q (w 0x1c7409d8017003e 0xd602a845b051e 0x1f640e2852f01b5 0x13d4034849116de) (w 0x120c03684b90fa2 0x1d9422d8035014a 0x19e402a813b04d6 0x3e8201ac017003e))) (q (q (w 0x441201bc6790006 0x59a020c67907ca 0x74024c25f0092 0x3d940e24055803e) (w 0x5c01a801d0c06 0x340c087ca80bf 0x33aa034c05f006a 0x59c19084c513fe)) (q (w 0x41642e88271142e 0x116c02f80690f9a 0xd600e803502b2 0x624185806305bd) (w 0xe7202fc035003a 0xddc878406986be 0x1b601a854900ca 0x6240b38247213d)))))) (q (q (q (q (q (w 0x2161af841880eb 0x417a043c48507bd 0xd451c8009032a 0x17fa044c01d10aa) (w 0xd7c2f4811f05ce 0xd400b87cd0fb6 0x256c03a408b8b02 0x327401b805f0116)) (q (w 0x2143ed4037806a 0x5c3e687cf00eb 0x4f201bc037010b 0x70c054808b845a) (w 0x1f3475b835f15e6 0x1f3c00b82c70fb6 0x21401a80370f92 0x1f6c6b3810a806f))) (q (q (w 0x192c30191011152 0x132c26783c70a96 0x4427a82d90972 0x7c64e80370952) (w 0xd4062814d002e 0x2aa427f4037803a 0x2241468de6811b 0x8ac1738b99213e)) (q (w 0x22600e8af31706 0x427c23b817b0249 0x1f6400f86790112 0x8ac05486f50fa2) (w 0x5c3ed835f15e6 0x94409240898f9e 0x1f241248f490faa 0xd7c579822b0112)))) (q (q (q (w 0x1f643e88fc70fb6 0x7c33c87cd0f9e 0xdc00e80c5029a 0x1082044c035002e) (w 0x5c01a801d02aa 0x70c1158f74811f 0x1f4c6748af30372 0x9c43e687cf0fb6)) (q (w 0x19e40448503011e 0xde0428017006e 0x1f3c3ed812f2201 0x12a427a84b90f9a) (w 0x74062814d006e 0xde00b801f006a 0x15475b8ddd0fa9 0x1f6c00e8159006a))) (q (q (w 0x30642ef4055802e 0xd82042c01f0cf2 0x14bc04280899f1a 0x1543e8901502e6) (w 0x1ed463d814b0f92 0x1f343e587db095e 0x9ec13b873d0e5e 0xd400e8037001a)) (q (w 0xc541ca4037802e 0x223468381210246 0x5c00e80030272 0x417a042c035193a) (w 0x140c0ef8121062a 0xc1fd8139013a 0x59a001c035003a 0x7c71281f9049e))))) (q (q (q (q (w 0x56426280408137 0x7c0244041803a 0xa024c01d02b2 0x1b404d4003810a) (w 0x8ac7c58464810b 0x1f6420c8f3506ae 0x31400187cb0f9e 0x5ba04dc035006e)) (q (w 0x12a427a805b07b2 0x74062814d003e 0x1154880873d118e 0x1f6c01b80351d6e) (w 0x34242ee409d802e 0x8ac62a84350d6a 0x26c79a8c510f92 0x3adc76b809d0fb2))) (q (q (w 0x7c33c8509193a 0x31400187cb0f9e 0x2a437a91010e7a 0xd400b80370fb6) (w 0x11946a88cee8137 0x106479a83570456 0x1f2c3e786790fb2 0xd4062806d0006)) (q (w 0x2c8204ec09b006e 0x12e464c80ff1ed2 0x11d467781671cb6 0x12a400884f52036) (w 0x7c33c806d013a 0x231c00e80c5029a 0x26c01a80372202 0x1f64432836a80db)))) (q (q (q (w 0x15da04ec017006a 0x13d4329901b17ca 0x152404e84a90022 0x5cc7d5852f09ee) (w 0x1f4403687c9202a 0x1f2c36e872f0136 0x53400180a904ee 0x7c00e80c50f9e)) (q (w 0x36a2036c035006e 0x413427a8b630952 0x327472784f70002 0x124020801f0cf2) (w 0xdc00e815920b2 0x1b4006827b0e7a 0x22204dc035002e 0x1f4480a81730a5e))) (q (q (w 0x9dc024872f0136 0x1043e590590f92 0xdc036800d02b2 0x164c4c54037803a) (w 0x129c4f5801f0cf2 0x18cc2d1406d803a 0x22600b80350996 0x22427a84790a1d)) (q (w 0xd404780630113 0xdc09d8017003e 0xd42a4808880c7 0xdc09d8017003e) (w 0x140402f896e8113 0x2a437a822b1af6 0x25bc21f405f802e 0x177c680852f0312))))))) (q (q (q (q (q (q (w 0x12443ec867900be 0x5c5ad816f09ea 0x4ec00f8035193a 0x40c4786405f806e) (w 0x17c3e4832b0baa 0x5bc27a8491162a 0xdc09d801f16b6 0xa3c50a91010e7a)) (q (w 0x5c3ed87cd06be 0x327475b85090f9e 0x6fc2bc405f806a 0x393c6b38b471e36) (w 0x327475b805f0faa 0x440439e87d90a12 0xd7c01a80a90dea 0x1f3c00b87db0f9a))) (q (q (w 0x2cdc0e685d880bf 0x13d425c8df90b06 0x4ec00f867900da 0x9dc39787cf0fb6) (w 0x3f1c3e887cd002e 0x16aa036c03700be 0x1e24115802b1c12 0x163c4b780790a02)) (q (w 0x1b428187d300c6 0x4ec00f801d0cf2 0x2a437a80c5006e 0x17c3e88017006a) (w 0x125c35687008057 0x3c8c00981450926 0x69c29884f701b2 0x17c3e8802b0faa)))) (q (q (q (w 0x45c01b801d01ba 0x1f643e787db018a 0x1d943a4828f142a 0xd413b872f04d6) (w 0x124421f4013802e 0x5bc2ec84f50a5e 0x393c2b38b5b0b06 0x19e464e8eb71dae)) (q (w 0xd401b813b003e 0x2143e4402b802e 0xac3e881a71f56 0x2243e5896f09ee) (w 0x1cf439780130006 0x3143ec910104ee 0x359c6fc4003806a 0x1f6c01a8c9d13e2))) (q (q (w 0x13d425c87cf002e 0x7c00e80030952 0xa82009c0370276 0x1cbc098860301ea) (w 0x3f1c88082771152 0x1f6c1af80130fa2 0x132c25c87cf002e 0x7400184a909ea)) (q (w 0x31401b813b003e 0x115402d4013806a 0x5bc1ec87db1d6e 0x7400184a909ea) (w 0x231c01b813b003e 0x4c3e691010e7a 0x3342015c035002e 0x59c33c8f6b0406))))) (q (q (q (q (w 0x31426580110172 0x12a427a816f006a 0x4ec00f801d0006 0x20c07a405b806e) (w 0x133c0b3867916a6 0x2e40088e5b1932 0x7400184a909ea 0x9dc397813b003e)) (q (w 0xd406280130f9a 0xac7e387d1002e 0x168a009c05b006e 0x4c28187d30b4e) (w 0x12e4015805b0faa 0x1f6c00184a909ea 0x5c00f8035003a 0x3c2001c0370276))) (q (q (w 0x1f5402a8ddd09fe 0x1a9c02487c90d6a 0x1ed40a38c7b0296 0x1f6c3ec87cd095e) (w 0x9ec13b873d0e5e 0x5c01a801d01ba 0x4e01b8003072e 0x41345b18da909e9)) (q (w 0x327472784f70002 0x10400f80350cf2 0x7400990590092 0x5c13d873d0276) (w 0x601b8003001a 0x43e8817306c1 0x1f2402482770e5e 0x74009804120b2)))) (q (q (q (w 0xc00687cb0276 0x3f140b34001806e 0x400883250172 0x600e80350006) (w 0x458b40039516 0x4e0008de48023 0x451840178f92 0x7e0008a3e803b)) (q (w 0xae054808b15e5 0x23aa01ac5b90075 0x3e2405b40378002 0x30ac02680571c52) (w 0x89c49a8835006a 0x1f2201ac1890b72 0x433d403b8022 0x12603087c88083))) (q (q (w 0x1f62026c0370f91 0x16bc053405585e6 0x16e30e84e480af 0xccc2b48f7f0add) (w 0x1a543a2876108d2 0x9dc3ab835906b6 0x67c0cc827880bf 0x13e42f484e700be)) (q (w 0x24141e1861880c3 0x42ce84d10b66 0x1b60008aaa80c7 0x362c0da81f509a5) (w 0x14c417e83030732 0x2160a8817c8107 0x5446b981af14d5 0x22600084d1082e)))))) (q (q (q (q (q (w 0x412045c8e11029 0x125c175408f8826 0xbf430881328137 0x1e9420b8800813b) (w 0xe7c0da40a78f1e 0x13c424884371ff2 0x14c409d84d108b2 0x90405640af8002)) (q (w 0x7dc6f040b785de 0x2e6562894b20fa 0x1142062c14314bd 0x31e00084f11382) (w 0x3426885d70711 0x34645d87c88193 0x33aa069c00104c5 0x2b8481340d98022))) (q (q (w 0x40c459140db819e 0x2b3c1dd40dfa04e 0x302071c07b04a6 0x377a073c27f0c0a) (w 0x58c12140eb80f6 0x1c40a0808d019e 0x15840b983cd1f56 0x9dc39780a90dba)) (q (w 0x1fc34d851e80e3 0x9e0138d48811b 0x1f42248c7902cd 0x173c00687d90fa2) (w 0x1f242db8fa481db 0xcbc7ac850481df 0x3d600084f281e3 0x13ba080c00109d9)))) (q (q (q (w 0x427841058002 0x42e00089b0820f 0x368a089c0011559 0x46b1411f8002) (w 0x48e0008f408243 0x3c82092c0011e9d 0x453541278002 0x4ce0008a18825f)) (q (w 0x3cba09ac001219d 0x440841378002 0x50e000847a827b 0xc3a0a3c0011e7d) (w 0x425f41498002 0x5d600081e682ab 0x6920bbc00108e5 0x422c41798002))) (q (q (w 0x117c02182388003 0x34052827f1906 0x32e401180e88087 0x1f22011c27f0c0a) (w 0x105c3c4806f08e2 0x5ee00687d100fa 0x5643d082f90585 0x1f543e887d902f6)) (q (w 0x5f624d82b882f7 0x12ca06cc24501b1 0x10f42c7417f838e 0x1f443e982450f12) (w 0x5ec0c0c0d90faa 0x1ed41b185fa82f7 0x1ec00284c90372 0x5640b484f70f92))))) (q (q (q (q (w 0x1f41b081a7202a 0x1f647738531107e 0x1f343ea87d10fb6 0x1f2002c17b001a) (w 0x41c07a816f094e 0x14c421784371c02 0x1f543e887d90fa6 0x5ec0028187801a)) (q (w 0x5bc1f7812c800b 0x12a419280f5020a 0x4b607d84ae81eb 0x1f2403d8acf0ed5) (w 0xa6c3da813d19b2 0x1c43e4407b8fb6 0x1c743e6807b0022 0x2a434e87db0f06))) (q (q (w 0x1f543e8826b0ee6 0x1ed41b1812c8023 0x1f6c008815300f7 0x42740b340118f9a) (w 0x35cc26b85630852 0x38bc0908bbf0ab6 0x82096c13d0286 0x102c248846d0322)) (q (w 0x31c0828f1b0f6a 0x12e41738357190e 0x15ac1dd83b91aca 0x3c0421e822b047e) (w 0x1e843ea800d0f12 0x50c25c81bc8043 0x1f4c07a8021027a 0xcfc3da40218fb6)))) (q (q (q (w 0x1f6c3e9802102a6 0xa3c38e86a10f9a 0x1dcc3a480a90d3a 0x14008c01104d6) (w 0x56403e400582f6 0x1f443ec80ed0043 0xc6002800d0062 0x94c4d080eb00f9)) (q (w 0x34c67587d1001a 0x1f443ec80210b5e 0x1f2010c005001a 0x1dcc19f87b5026a) (w 0x2a4135871d0d3a 0x1f6c3ec87d3051e 0x8400687cd0fa2 0x5ba010c031000a))) (q (q (w 0xc60ba81470242 0x3f1c12181630f91 0x1b7439781910026 0xc4054827702b2) (w 0x4e2e7800d0fa2 0x3b7a002c0050042 0x11ac0bf85c90002 0x16d43ec87cd04f6)) (q (w 0x39c3ed4021993a 0x32743ec87cd0042 0x327413f820a8043 0x840ac87a10f9a) (w 0x7ca010c0050fb2 0x82c76f87a118f6 0x1c743ec827f0b16 0x25ac19540e7851e)))))))) (q (q (q (q (q (q (q (w 0x6f476f87c90972 0x1cf407380c9006e 0x1f4c147871d04f6 0x52c23540378f9a) (w 0xcfc3e487b50b72 0x1f3401b87db1bba 0x1c743e987d90faa 0x1dcc054869d051e)) (q (w 0xde13d873d04d6 0xda064c63119d5 0x1f2201bc0050042 0x6243e440e783b6) (w 0x3b649687c881d7 0x1f220a3c20d0549 0x22b43e4414b859a 0x56669a87c882a7))) (q (q (w 0x1f220bdce630f91 0x1743e4417f9bea 0x626106844a80bb 0x320a05cc20d0171) (w 0x83453e418b841a 0x63e6f487c8831b 0x17da00ac0150f91 0x39843e44195841a)) (q (w 0x66671287c8832f 0x1f2205ec0bd0f91 0x38c3e4406380c6 0xd601a87c881c7) (w 0x820cfcccd0f91 0x4c00840d981b2 0x8606c8021003e 0x160028003006d)))) (q (q (q (w 0x1412280c90301 0x67c02e8f30806f 0x1ed409e878900de 0x1f6c6b38ed7053a) (w 0x37fc037804c80bb 0x4401087cd00ba 0x59a008c005006e 0xde2a285c30ac6)) (q (w 0x2a436e80430f99 0x4c2e78bab006e 0x1f2c00280210022 0x8ac7d14005801a) (w 0x6ec11782168023 0x14c4054815d0d9a 0x6b43da401382e6 0x3fe412c835d0922))) (q (q (w 0x16c3e787d50bd2 0xb1c4b787cf0fa2 0x143e787cd00ea 0x25c0554021858e) (w 0x609d8001020a 0x2cfc4e184431365 0x3fe43ea85910392 0x4ec3e880010922)) (q (w 0x30d40478306806f 0x9047ec85f3013a 0x241c45486ed0eca 0x9ac3178493092e) (w 0x14c47fc8ee72202 0x10e3e7835f0fa2 0x2ac22781350125 0x1b74115802302aa))))) (q (q (q (q (w 0x2a431787550eca 0xd7c09d910104d6 0x1f6c02187d50047 0x25bc3e787d1006e) (w 0x1f340108b9f058e 0x4d43ea4037800a 0x32e40c880130156 0xb1c05486dd05a6)) (q (w 0x25bc01b802102e6 0x158416387cd0fa2 0x3292009c7d9000a 0x5cc16a8141019e) (w 0x214c01f84e88043 0x847a840378fee 0xab401b827f06b6 0x8dc7c080b71506))) (q (q (w 0x1b74366826b0dda 0x8613b87570152 0x143fa80711005 0x72c04886c280b7) (w 0xb4c01f800b03da 0x5cc4298cb9059e 0xd640b58f5080bb 0x1fdc13f835b1972)) (q (w 0x1c611b809f00ba 0x27a03ac0050f9d 0x41202ec23700ba 0x1e84268814d0952) (w 0x44c723408f8f6a 0x4254898f0252 0x18d42b080208123 0x1f3c3ea80130cae)))) (q (q (q (w 0xda064c03b000a 0x8dc7c080b705d2 0x143fa87fb07e2 0x2a4366826b0dda) (w 0xb540058688806f 0x3d4434681730282 0xba400c833b0376 0x9fc038839b05de)) (q (w 0x1404880c88017 0x2a0c31d40198026 0xfb40eb813b0346 0x141c17384d10a5e) (w 0x263c1f9819b0806 0x2ec2d08bd709ee 0xec13b872f0032 0x6600982c7000a))) (q (q (w 0x1c63ea8f490fb5 0x8631a8f490041 0x1f6a064c1510279 0x642b087cd00a2) (w 0xfb4328405180ea 0x4140b782ff0c06 0x4943b1857b0182 0x9ac3768005027a)) (q (w 0xd7c67480fb0372 0x643e6827f0fb6 0x1d45cf8013039e 0x1f52028c0510276) (w 0x14401b80750042 0x612010c5610026 0xd7c317813f019a 0x1f343e7800b046e)))))) (q (q (q (q (q (w 0x18d42b080050faa 0x1b74366826b0dda 0xa3c50a80a90d3a 0x4c02882770eae) (w 0x49c3d0400b8042 0x1ec1af804b08ee 0x1bb43e687cf0fb6 0x8600c800504d6)) (q (w 0xea01bc0710f9d 0xbfa028c00b00b6 0x41462b8e8f05ce 0x4f409280930952) (w 0x1bb409d80050156 0x2c00c805104d6 0x194a005c0130042 0x4e25180c516d6))) (q (q (w 0x1e82005c01d0015 0x7c0054019826a 0x33c0b882d48017 0x14611b81148043) (w 0x16e3ed835f08ed 0x9dc3ab827f0761 0x21203dc00b0f9a 0x13403d409386ae)) (q (w 0x3342b280da8183 0x153c08190a9008a 0x1d5c813828f0e3a 0x1421a404584ee) (w 0x29dc1ae808e819f 0x1f5413586ed1f02 0x1d416380cf0f9a 0x1c43e6408f8182)))) (q (q (q (w 0x1c60608075011e 0x23e2c283670a81 0x12e406581e10209 0x1bc22d8295014e) (w 0x4ec1478a150ff2 0x304005865700e2 0x3340b5892e814f 0x6c885835906b6)) (q (w 0x70c2f783d5007a 0x1d5c06f80448037 0x84366801b04ee 0x1f5405486dd04fe) (w 0x1ec2848075014e 0x1f4a00dc0710182 0x6dc3ed40218016 0x1f3403a801b0042))) (q (q (w 0x1d43e680470182 0x2a436e869d00e2 0x3de4078401b8182 0x6c00582c7065e) (w 0x8407680408043 0x840268502807b 0xd9c3a48540808b 0x2a0c7c0826b05d2)) (q (w 0x1ed2023cef5046e 0x9a420c808906ba 0x95c03a87cd000a 0x114163800b0036) (w 0x131c3ed40458016 0x11402ac05500e3 0x1f4a053c7cd00ea 0x1a63ed87d500d2))))) (q (q (q (q (w 0x1d402280a70c6a 0x116005801b0f9a 0x29e02282c7019d 0xebc173806b0f41) (w 0xf7428c84910952 0x6c2d480210a06 0x1401b80a70016 0x29ba01bc0450f9a)) (q (w 0x41c06386030846 0x1344044826f035e 0x2ac4b787d90922 0x95c01b813b0002) (w 0xf4163800b0036 0x14ec21f4001800a 0x3c3c20787470e02 0x3c6c5ed815f08da))) (q (q (w 0x2744bf8509047a 0x10c2808b4706be 0x1f3c3ea87d30fb6 0x1f34163896f0fb2) (w 0x1488088a90e7a 0x2c13587650dda 0x41431381f0807b 0x21c25c82af04e6)) (q (w 0xd7c2c2810d1e36 0x1f543e787db0fa6 0x4404454803d0c6a 0x1f3400d82c7000a) (w 0x2c00080370276 0x95c04480aa8003 0xdc002801b19b2 0x29ba021c0010016)))) (q (q (q (w 0xf7401784a50b06 0x2ec0eb8503086e 0x4ec00d80430042 0xdc135874900ea) (w 0x6e3ea800b0002 0x6dc3e94021807a 0x6c3e682370fb6 0xf603a80010016)) (q (w 0x25f409e8c9b0f81 0xf44128819036e 0x6c054869d0042 0xdc09d800100ea) (w 0x5c000c00b0f9a 0x1ed4268806c8037 0x70c2f2806f0f12 0x400587cd0fa6))) (q (q (w 0x1ca00dc01b00ea 0xfac1ea8c5504fa 0x8c4144402185d2 0x139c16782d306ca) (w 0x1b7413586ed0366 0x6c02a40378152 0x3144eb811e807b 0x8ac17384a90026)) (q (w 0x12c5798b830f42 0x1ec03a803d0fb6 0x1f3400d826b0dda 0x1f6a009c0010236) (w 0x843e9403d8036 0x1d401e835f1706 0x1f34005826b0dda 0x8c3e8400b8026))))))) (q (q (q (q (q (q (w 0x144b787d90fb6 0x408d801b058e 0x5d400587cd00ea 0x4ec03d80050156) (w 0x552009c0010016 0x8608d844f0222 0x1f643e8807f0031 0x4c05486dd0002)) (q (w 0x1ec002800b0156 0x4ec00d80010062 0x4d4764400b8016 0x6654a819c8027) (w 0x600580030001 0x3b2452380af0b8d 0x2e3ea85310f9e 0x1f6a00dc0a50091))) (q (q (w 0x10542c6402381ee 0x17b431b8051009e 0xccc395874509f6 0x1b343ab86b70d2a) (w 0xd6c18186ed0e92 0x9ac054827706b2 0xf611b8f811506 0x2a0c366835901c1)) (q (w 0x10e11b80a91f02 0x3c2a022c2ad011d 0xd7c015404982d2 0xfac04184e68057) (w 0x15841b080ef15e6 0x1d243ea87cf0fb2 0x143e687d104d6 0x1f4a025c293107e)))) (q (q (q (w 0x1f443ec804b0d02 0x12e149883f0faa 0xf34045877b17fd 0x43e5404f8cea) (w 0x1884173804880a3 0x16c12c8fc705ba 0x2a437a80050fa6 0x3b7c01d858a8093)) (q (w 0x12c147871d0192 0x1f3c01d804880ab 0x14400287cd00aa 0xb0a024c7d10096) (w 0x48a025c7d903d6 0x12c028c13302de 0x241c791878900ab 0x1f3c3ea82930a62))) (q (q (w 0x13aa02dc0050fb2 0x1a43e6406b84ae 0x140c03580750c6a 0x1f44024805b0076) (w 0x16e0648cd88093 0x7ac034c0510f11 0x1f5403dca8300de 0x1fe02480050f9e)) (q (w 0x3e041ae805b0f69 0x1fc03a87cd0faa 0x15446b940498092 0x2a0c1be82e703ae) (w 0x1fe06480051f02 0x3ada043c04d0091 0x142402181c3007a 0x43ec87cd0f9e))))) (q (q (q (q (w 0x1f540248087000a 0x1fc0ab879e807b 0x1fe2568cd90192 0xccc03f8f511d6d) (w 0xd641ae835b0386 0x1f347c08af30086 0x14240008075046e 0x9dc3ab86350092)) (q (w 0xf63ea8087007a 0x143e880550f9d 0x10c3a4812a8087 0x1f643e8853104d6) (w 0x12600f8043800a 0xaac00d80350155 0xf400087cb0276 0x24c280401b800a))) (q (q (w 0x1f3c72381eb0166 0x1401e826b0dda 0x359c1af8600806b 0xd420b87db0a02) (w 0x22a4376801b046e 0xa4c13d826b120e 0x1f3c3e687d90092 0x13200dc043000a)) (q (w 0x1f54021801b19b2 0x48c23e81368037 0x4f472384a90f3a 0x3a3c08583c6806b) (w 0x49425483190ec6 0x4ec0028ec90252 0x401e87cb0036 0x6c09d8005006a)))) (q (q (q (w 0x6e000803d0f96 0x13440384035826a 0x1f3c3e6801b00da 0x1f3c01a81eb000a) (w 0x18c0bf403d800a 0x1f6c8848fa3031e 0x17a45c1822b06ae 0x1bb401a81eb09ce)) (q (w 0x1f2c00d811b04d6 0x143e787cd0002 0x2b2021c03d19b2 0x16c400287cf0022) (w 0x43e580eb0036 0x1f3c01a81eb0c3a 0xf466c80050086 0xd60ab81488023))) (q (q (w 0x1e2201ec0170035 0x6c1f58235006a 0x143e687cf06ba 0x1ed41ae85e903d6) (w 0xf43e687cf0022 0xd40094011800a 0x10e00880050036 0x3dc3018d410541)) (q (w 0x13440b287db04de 0x874036844f0996 0x10c0948e4703d6 0x1f3c3e687d90036) (w 0x8a024c0050022 0x391c036844f09a2 0x1242d880430252 0x143e687cf0022)))))) (q (q (q (q (q (w 0xaa458240118036 0x15b402f83fd07aa 0x187c0e1806102da 0x2e40f487d311e6) (w 0x6c2de86570b96 0x1f443e787cd0c6a 0x20fc00291010e7a 0x1ed2011c1cf0526)) (q (w 0x33143c480c90536 0x1f3c3e680230fb6 0x1a7413587730dda 0x1488088c70152) (w 0x172a011c03d0022 0x2f0c28b4043817e 0x8c40e1820f0576 0x2bcc01587a1045a))) (q (q (w 0x10c10c87db006a 0x1bb441f803d0046 0x1f447e3826b0526 0x400287cd0f9e) (w 0x6c00180110036 0x1404880308003 0x409d80110036 0x1617e80a28003)) (q (w 0x2008c3310001 0xcc000401b8142 0xae1e987da8047 0x2018c28b0001) (w 0x19400040338522 0x1261b78000807b 0x202ac3790001 0x77c000405f83aa)))) (q (q (q (w 0x18e073800080c3 0x2032c3450001 0xd34000406d86e6 0x1d61a8800080e3) (w 0x203fc3530001 0xdfc0004087869e 0x23e1aa80008117 0x2048c0110509)) (q (w 0x64c00040938272 0x2861b88000813b 0x2051c3430001 0x26f400040a7868e) (w 0x2be1038000815b 0x2059c1470001 0x87c00040b996ae 0x3061628000817f))) (q (q (w 0x2062c14b0001 0x56400040c79666 0x33e00882ca8197 0x206cc1b10001) (w 0xe0c00040db9ca6 0x3861c3800081bf 0x3c12073cc950001 0xef400040eb8022)) (q (w 0x3c6831800081df 0x207bcdc30001 0x136c00040fb8312 0x42e20e80008207) (w 0x2086d0d90001 0x634000411194da 0x45674380008227 0x208fcd810001))))) (q (q (q (q (w 0x5400041239886 0xa60148000802b 0x2092cc310001 0x2b5c0004127832a) (w 0x4ce18880008257 0x2072c0e50001 0x3e4000413787f6 0x4e662e800081f3)) (q (w 0x209fc47f0001 0x65c00041418702 0x52600883e2828f 0x20a5c1990001) (w 0x135400040bd817a 0x55e294800082ab 0xda000c1790001 0x28c6a640118022))) (q (q (w 0x47a01bc0bb065e 0x32a0acc3170e96 0x1f3a0aecb9f128e 0x32a0afc7cb1e6a) (w 0x3160e7815d018a 0x36dc56780e701a1 0x51a065c11b2032 0xda068c09d02aa)) (q (w 0x9a01bc017013a 0x41d4863402782b6 0x36609c80d91eea 0x1f4a073c9a500ed) (w 0xae3ea87d10056 0x120405a82b10769 0x1f4459587d2828f 0x5a6011818682bb)))) (q (q (q (w 0x105c03e416b80c6 0x5be3e887d904d2 0x57c3ec416b82d6 0x1f6c6b3857882bf) (w 0x6e40b581718fa6 0x5ba0b5c01700c6 0x61c2224179818e 0x1d41ab801b02f2)) (q (w 0x46c06c401b82d6 0x1fca00dc16b0036 0x3663f887eb0232 0x157a073c0e700e1) (w 0x4040b789eb0236 0x12e43ec807d0046 0x10dc147871d1642 0x3fc3e987d10b1e))) (q (q (w 0x41a080c03b0036 0x1f6c30587b5029a 0x1f425c84370202 0x1f643e98b210b1e) (w 0xec147871d0fa2 0x5a200dc01b01fe 0x57205ec13b017a 0x4a2080c2930e7e)) (q (w 0x4e09d80210026 0x55c04580850251 0x5400540218276 0x1d24005c7d10fb2) (w 0x6c05e801304d6 0x31c07240158076 0x67c0b3401b80c6 0xaa031c09d01f2))))))))) (q (q (q (q (q (q (q (w 0x6e404e80230196 0x23cc7274085802a 0x22e149873f0fa2 0x6c04280c70b32) (w 0x37cc78d87d28037 0x114c0f2824320d6 0x28c07980770c06 0x18c0b3817b06ae)) (q (w 0xec00b8133013a 0x34ca031c04101da 0x393c700842f0a16 0x1cfc3e887d30faa) (w 0x21614782930e0e 0x2b40a981671aca 0x4cc01d802300c6 0x6e00a801b002e))) (q (q (w 0x52c031c5cf0195 0xec011808a8147 0x22e00a803b0146 0x1940a980850771) (w 0x12dc22980f30a0a 0x3fc147871d1dae 0x10407680c1002e 0x54045803b0036)) (q (w 0x1cf40dc815c8037 0x21600d80c52202 0x1d540428067011d 0x19e00d80c52202) (w 0x31488088c70b15 0x19e03380ff0036 0x14140cd80bf1a31 0x1040768b9f006e)))) (q (q (q (w 0x2160dc8074806f 0x1f6c1ce817106ae 0xdc3e987cf0faa 0x2e7c00b801b0c6a) (w 0xde00a80670082 0x22e24884a902c1 0x28e2828d190335 0x1ed43a480c90071)) (q (w 0x1f6c2c2860b04d6 0x28c3e987cf0faa 0x22c01b80ff08c2 0x5c0208b9f01da) (w 0x6e00a801b00ce 0x52c00980e300c5 0x4e00d813b002a 0x1f543ed8ff70fa5))) (q (q (w 0x12e414b82a10c06 0x3b4035813b020a 0xeea01bc041173e 0x324094403982a6) (w 0x191c01c80639c8e 0xdc24f84a90542 0x19c02080ed0182 0x5400d813b0026)) (q (w 0x5616b84008027 0x4da00dc9b50bd1 0xec00985030202 0x3400540378372) (w 0xfaa005c0130076 0x1d2c2cd800b021e 0x23c1ab827101b6 0x1d24006802900ea))))) (q (q (q (q (w 0x40c13b875704d6 0x20401d8013006e 0x4c01d80370206 0x4310802a8073) (w 0x6e404e80d102ce 0x19e00981590076 0xa40ff80150211 0x56403a808f01b6)) (q (w 0x4c01c80670206 0x1941d24015802e 0x6c3e740398062 0x59c3a5800b001a) (w 0xe4038835700aa 0xdc00a826b0e92 0x2e00980290076 0x1d9407082e70be5))) (q (q (w 0x1d2c0b3401584d6 0x1dc1fc8603002a 0x140c014800b0126 0x2e01d80130faa) (w 0x86a00ac03b0102 0xa64073401b838a 0x4c00580150126 0x2e01b803b0a06)) (q (w 0xa4038805502cd 0x2e00b800a802b 0x56400a403780ce 0x4c00580370102) (w 0xec28181370076 0xa404040158026 0xec00a809301b6 0x5c009800b02b2)))) (q (q (q (w 0x53c87b400b809a 0x18412e80268027 0x24088805f02ce 0x2d40058cd900c2) (w 0x2601181b90056 0x4e66c806d0025 0x974003815b0941 0x4c66c805f02ce)) (q (w 0x6e4015800b0012 0x56c71740078046 0x2854027400999b2 0x33645f98191051e) (w 0x4e00580b902ce 0x205c40f8e052089 0x36421d87d92182 0x42c047835704e2))) (q (q (w 0xa4c41f80c7021a 0x2c00982770eae 0x240b34013800e 0x9404740098172) (w 0x2c00380130012 0xc8c12e83b4800f 0x8dc42987d08013 0x5635d80ea8027)) (q (w 0x1aec0a4401783da 0x227c009402583de 0x3e041ab80850526 0xb3a009c7cb0f9e) (w 0x1f52013c27505d2 0x4e003800b0026 0x94017807900d1 0xbc4177803f0f42)))))) (q (q (q (q (q (w 0x5cc02e80272216 0x1f2c2b087d10f9e 0x9ac3a486ed0faa 0x9dc36b8293113e) (w 0x3f1c16e40258016 0x1f443e981730057 0x4c3e5800b004a 0x4e00e8007800e)) (q (w 0xd5c1f580050365 0x15bc2c184110746 0x9ac37686570c36 0x35c1f08018800b) (w 0x1bb43b2823b01d2 0x30f42f0401985e6 0x363c21985670b06 0x41144a0852f19b2))) (q (q (w 0x1cfc3e887d311e6 0x2c0098293107e 0x3ed2003c7cb000e 0x6e409c401385ce) (w 0xbbc00b910a804b 0x5e11b8f8110ae 0x1f44017c173080d 0x6e401981470456)) (q (w 0x2c0248075010e 0x940174033800e 0x33416a40258016 0x9462a80730502) (w 0x1b5c0b98007054e 0x1f3c00587d104ee 0x1f4a003c7cb0066 0x134404b40258056)))) (q (q (q (w 0xbe47a387a08057 0x1f5402c87d9071e 0x7413587650f96 0xe3a019c0490016) (w 0x241d987d9127e 0x17c01781671d3e 0x1f543e881b9014e 0xd82004c26b0eca)) (q (w 0x59c66c815b1c5e 0x20fc004810b0142 0x1f443e581730526 0x1c005801d0066) (w 0x263028018800f 0x5200cc163091d 0x3ba411b80b706ce 0x1f3c3ea8173004e))) (q (q (w 0x1c2b087d10fb6 0xa4c44f826b0dda 0x2c00e82770dae 0x5601180078f96) (w 0x1f5409184e52175 0x227c36b8027002e 0x9ac14982770dda 0x5cc00a87cf0ac2)) (q (w 0x1c0e7800b0fa2 0x1f440b980250f96 0x3c16e40078016 0x1e00387ca801f) (w 0x105c3d040158006 0x9ac37687cf14ee 0x8c0058cd90faa 0x1e8200ac7cb002a))))) (q (q (q (q (w 0x56c02880f70026 0x57c11880088027 0x263ec826b0f9e 0x3c0200bc01f000d) (w 0x963ea87891d3e 0x3dc07880131cbd 0x359c02387cf1bfe 0x1d9400385090faa)) (q (w 0x543ed801704d6 0x9e005806f19b2 0x62c0048dff01a5 0x1bc01385bd0b62) (w 0x5c05287db19b2 0x5400385090016 0x60c08f40078f96 0x155c52a4009862e))) (q (q (w 0x5618b8a2b023e 0x59200bc05119b1 0x18840b380150922 0x3e043a480830fb2) (w 0x195c014826b1506 0x343e785610016 0x7c3e887d5000e 0xbe02d800a804f)) (q (w 0x10dc2c18491166d 0x3e146c68837029a 0xbc3ec81c503d6 0x2a0c3da87490eca) (w 0x9c3ed882d04d6 0x1f443e787d5046e 0x1c006801f039e 0x1d2402240278016)))) (q (q (q (w 0xbe1358a831f02 0x3e0a019c0530081 0xde014816700aa 0x2401b802f0fb5) (w 0x9c3e986350013 0x1f5400687cf046e 0x1ec00385090016 0x1f54003800d0f9e)) (q (w 0x2c01380330016 0x2dea017c003004f 0x5b4357811f0e6e 0x139c1b3836505ce) (w 0x9dc397863507d6 0x844109800e8067 0x18dc10a8a4a801f 0xa42e54005800a))) (q (q (w 0xcc108815c8053 0x9ec39e80290fb6 0x9c2de801d11e6 0x2c003800d0f9e) (w 0x15a014c02f0fa2 0xce013802f039e 0xd4227824d0f41 0x343e782350f12)) (q (w 0x4d40f540358b5e 0xd441684e70f6a 0x9c13580330fb6 0x2c003800d0f9e) (w 0x86a019c0290fb2 0x44c1388031000a 0xfac273835706da 0x1f3c01387db001e))))))) (q (q (q (q (q (q (w 0xa43ec8007001a 0x9dc39788f30fa6 0xbc3e8800b0066 0x244367802c800b) (w 0x314400d831f012a 0x1bd400286570c0a 0x1f6401980a911e6 0x1f3c01787d10052)) (q (w 0x1c00682c70016 0x1e2488176800b 0x3e006801f0041 0x1f6c301802b0255) (w 0x9ac3b289d301ae 0x391c0288ec88037 0x9e005805b0043 0x130c17a4029800a))) (q (q (w 0x1f6c0e283690262 0x391c76487b5082e 0x2a437a87cf046e 0x2c13587730e92) (w 0x401a015c7d9000a 0x124c29e86950872 0x274c1b28d3106ce 0x27c3d081570fb6)) (q (w 0x4ec3e5896f02fa 0x1d2405486f5046e 0x26c015826b0eca 0x1400587cf0fb2) (w 0x1e840f58fb4805b 0x162407e402f8fb2 0x1ab435486bf0872 0x1744067848a8063)))) (q (q (q (w 0xc4249845713a6 0xa3c50a86a70d9e 0x40cc018c26b0e92 0x1f6c0e2802f01ba) (w 0xac08b802d001e 0x8dc01487d90136 0x1f5413587650f9e 0x512007c0050016)) (q (w 0x45c3ed81c50062 0x1714037802b082e 0x12c298809b01ba 0x1f3c11b80270fb2) (w 0x2c3ea826b0e92 0x3e00787d1000a 0x1f640f5821d0035 0x3c0108175026a))) (q (q (w 0x3e002813b0f9e 0x190409082f70285 0x4ec007802301ea 0x1274085401b800a) (w 0x4ec07c801b00da 0x160078005001a 0x9ac3b2801319b1 0x3c00580230fb6)) (q (w 0x62002c0050fb2 0x35407d400f879a 0x7c09f800102aa 0x1fa009c0050016) (w 0xf4077857121ba 0x66c08a83290cde 0x168405d83f3023a 0x645eb898e8033))))) (q (q (q (q (w 0x4e00280bb0026 0x4a409281a10111 0x20c200cc0050156 0x1f4410e87d903d6) (w 0x7c00c87cf0faa 0x4e0058013003a 0x663d082f10f95 0x5cc273822d0021)) (q (w 0x143e587d10fb6 0x7c3e7800b0026 0x1232009c7cf0032 0xb4c36d8a15000e) (w 0x33043e88173079a 0x1f2c0948191027a 0x7c009813b0156 0x2a003c0050016))) (q (q (w 0x743ea40139506 0x474840138026 0x2cc0938141002a 0x1f3c00982e703d6) (w 0x1c00e801f0016 0xb443e74001800a 0x4ec0558129027a 0x1400f801d0002)) (q (w 0xc03e87d08003 0x2a0c3ea80430fb2 0x1e84178800b000a 0x2ec409740038f96) (w 0x54409e81770fa2 0x113c00887b502e6 0x1e243ea822d06d2 0x14cc54184e70c2a)))) (q (q (q (w 0x2c00280030fb6 0xe3e587a105e2 0x9c450a8ac30c45 0x1f6410e820b051e) (w 0x2ac0948191027a 0x1f2c17880030276 0x400287a10f9e 0x8dc28480088007)) (q (w 0x1f4c00587d500a6 0x4da003c0410c6a 0x10403180071a82 0x1f3c0008003000a) (w 0x2bc2918040800f 0x114c281848b0186 0x180c50a809901be 0x7ac10e826f051e))) (q (q (w 0x24c3e780070fb2 0x600280010006 0x2001c49b0161 0x3c00540078046) (w 0x1e246ff812c8013 0x7c003800b00de 0x3e0008005003a 0x3f1c3e8808d0fb1)) (q (w 0x3c00f800b0f42 0x3e000800d0f96 0x38bc07c80f102cd 0x1f4c3ed802502b6) (w 0x16c400780070016 0x22003c0010082 0x1b5c369872f0322 0x1c3e587d104ee)))))) (q (w 0xa003c001001a 0x1f2c3ec82f90322 0x400680050f42 0x5c0054001800e) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h79 h95 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2563008 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1114 82),(R u45 (R u39 Z1867 39) 45),(R (R Z2964 u123 123) u125 125)⟩,⟨Z395,Z1251,(R u98 Z2163 98),(R u63 Z3268 63)⟩,⟨(R u45 Z627 45),Z1411,Z2525,Z3641⟩,⟨Z951,Z1538,(R Z2752 u125 125),Z3884⟩⟩,⟨⟨⟨Z158,Z4162,Z158,Z158⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z1942 98),Z2998⟩,⟨(R u65 Z446 65),(R Z1283 u81 81),(R u112 Z2262 112),Z3437⟩,⟨Z700,Z1437,Z2630,Z3742⟩,⟨(R u18 Z985 18),(R Z1627 u31 31),Z2795,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1200,Z2030,(R Z3096 u59 59)⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),(R u45 Z2339 45),Z3521⟩,⟨Z791,(R (R Z1473 u31 31) u61 61),(R Z2671 u50 50),Z3810⟩,⟨Z1037,(R u98 Z1735 98),Z2875,Z3957⟩⟩,⟨⟨Z288,Z1227,Z2100,(R Z3200 u61 61)⟩,⟨Z572,(R (R Z1390 u95 95) u123 123),(R u112 Z2468 112),Z3591⟩,⟨(R u82 Z906 82),Z1507,Z2700,Z3849⟩,⟨(R Z1070 u81 81),(R u34 Z1813 34),(R Z2911 u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4076,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1121 82),(R (R (R Z1904 u97 97) u103 103) u109 109),Z2969⟩,⟨(R Z402 u71 71),(R Z1260 u17 17),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3317⟩,⟨(R Z639 u15 15),Z1421,Z2594,Z3716⟩,⟨Z961,Z1542,Z2767,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z4166,Z176,Z176⟩,(R (R Z1181 u71 71) u95 95),(R u98 Z1949 98),Z3007⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u112 Z2268 112),Z3471⟩,⟨Z705,Z1441,(R Z2644 u123 123),Z3773⟩,⟨(R u82 Z1000 82),(R Z1631 u31 31),(R Z2802 u114 114),Z3934⟩⟩,⟨⟨(R u65 Z226 65),Z1212,(R u112 Z2054 112),Z3117⟩,⟨(R u43 Z521 43),Z1343,(R u112 Z2367 112),Z3539⟩,⟨Z814,Z1490,Z2680,Z3826⟩,⟨(R Z1046 u17 17),Z1746,(R Z2884 u55 55),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z304 7) 39),Z1231,(R u34 Z2125 34),Z3222⟩,⟨Z590,Z1395,(R u112 Z2476 112),Z3596⟩,⟨Z917,Z1516,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨Z1076,(R u98 Z1829 98),Z2932,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u7 Z1132 7),(R u34 Z1911 34),Z2978⟩,⟨(R u1 Z420 1),Z1267,Z2223,Z3325⟩,⟨(R (R Z667 u79 79) u109 109),Z1426,(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨(R Z965 u81 81),Z1548,Z2781,Z3903⟩⟩,⟨⟨Z187,Z1187,(R u39 (R u7 Z1965 7) 39),(R Z3016 u114 114)⟩,⟨Z488,(R u82 Z1316 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3489⟩,⟨Z719,Z1447,Z2652,Z3789⟩,⟨(R u82 Z1010 82),Z1649,(R u127 Z2837 127),Z3938⟩⟩,⟨⟨(R u65 Z239 65),Z1216,(R Z2060 u103 103),(R Z3121 u123 123)⟩,⟨Z541,(R (R Z1364 u31 31) u59 59),(R u112 Z2371 112),Z3559⟩,⟨(R u112 Z818 112),(R (R Z1497 u95 95) u125 125),Z2690,Z3830⟩,⟨Z1053,Z1782,Z2897,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),Z1235,(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z607,Z1400,(R (R u112 Z2485 112) u128 128),Z3616⟩,⟨Z934,Z1528,Z2733,Z3868⟩,⟨(R u18 Z1087 18),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,(R u98 Z1932 98),Z2992⟩,⟨(R u65 Z437 65),Z1274,(R u43 Z2232 43),Z3335⟩,⟨Z674,Z1430,Z2621,Z3737⟩,⟨(R u18 Z971 18),Z1617,Z2788,Z3915⟩⟩,⟨⟨(R Z193 u66 66),Z1192,(R u39 Z2014 39),Z3091⟩,⟨Z498,(R u82 Z1325 82),Z2329,Z3496⟩,⟨Z723,Z1464,Z2656,Z3800⟩,⟨Z1023,(R (R Z1656 u95 95) u128 128),(R u127 Z2850 127),Z3945⟩⟩,⟨⟨Z276,Z1223,Z2074,Z3194⟩,⟨(R (R Z563 u79 79) u107 107),Z1370,(R u112 Z2462 112),Z3577⟩,⟨(R u112 Z822 112),Z1501,(R Z2694 u114 114),Z3840⟩,⟨Z1063,Z1799,(R Z2906 u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z362 7),Z1242,(R u98 Z2157 98),(R u127 Z3260 127)⟩,⟨Z615,Z1404,Z2499,Z3632⟩,⟨(R Z941 u17 17),Z1533,(R Z2748 u125 125),Z3880⟩,⟨(R u82 Z1107 82),Z1852,(R (R Z2960 u123 123) u125 125),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),Z1888,Z2965⟩,⟨Z398,Z1254,Z2166,(R u63 Z3269 63)⟩,⟨(R u45 Z628 45),Z1412,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3682⟩,⟨Z952,Z1539,Z2753,Z3885⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,(R Z1177 u95 95),(R u98 Z1943 98),Z3001⟩,⟨(R u65 Z447 65),(R Z1285 u81 81),Z2265,Z3445⟩,⟨Z701,Z1438,Z2633,Z3756⟩,⟨(R u82 Z997 82),(R Z1628 u31 31),Z2799,Z3923⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u112 Z2051 112),Z3111⟩,⟨Z512,(R u82 Z1334 82),Z2348,Z3524⟩,⟨Z794,Z1478,(R Z2673 u50 50),Z3813⟩,⟨Z1038,(R u98 Z1736 98),(R Z2880 u55 55),Z3958⟩⟩,⟨⟨Z293,Z1228,(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3201 u61 61)⟩,⟨Z575,(R (R Z1392 u95 95) u123 123),(R u112 Z2470 112),Z3593⟩,⟨(R u82 Z907 82),Z1510,Z2710,Z3854⟩,⟨(R Z1072 u81 81),(R u98 Z1826 98),Z2912,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4077,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,Z1905,Z2971⟩,⟨(R Z403 u71 71),Z1262,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3318⟩,⟨Z650,Z1423,Z2597,Z3718⟩,⟨Z962,Z1545,Z2768,Z3900⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,Z1182,(R u98 Z1950 98),Z3010⟩,⟨Z459,(R u18 Z1297 18),Z2269,Z3473⟩,⟨Z715,Z1442,(R Z2645 u123 123),Z3774⟩,⟨(R u82 Z1007 82),Z1643,(R Z2804 u114 114),Z3935⟩⟩,⟨⟨(R u65 Z227 65),Z1213,(R u112 Z2055 112),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u43 Z522 43),Z1344,(R u112 Z2368 112),Z3540⟩,⟨Z815,(R Z1494 u95 95),Z2681,Z3827⟩,⟨(R Z1048 u17 17),(R u43 (R u39 Z1751 39) 43),Z2888,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z306 7),Z1232,(R u34 Z2131 34),Z3223⟩,⟨Z595,Z1397,(R u112 Z2479 112),Z3613⟩,⟨Z922,Z1519,(R (R Z2724 u55 55) u61 61),Z3862⟩,⟨(R u18 Z1077 18),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u7 Z1135 7),(R u34 Z1916 34),(R Z2989 u50 50)⟩,⟨(R u1 Z423 1),Z1268,(R u43 Z2226 43),Z3327⟩,⟨(R (R Z668 u79 79) u109 109),Z1427,(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨(R Z966 u81 81),Z1551,Z2782,Z3912⟩⟩,⟨⟨(R Z188 u66 66),Z1189,(R u39 (R u7 Z1971 7) 39),(R Z3017 u114 114)⟩,⟨Z489,(R u82 Z1319 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3491⟩,⟨Z720,Z1452,Z2653,Z3791⟩,⟨(R u82 Z1011 82),(R Z1653 u95 95),(R u127 Z2841 127),Z3939⟩⟩,⟨⟨(R Z244 u71 71),Z1217,Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),Z2374,Z3572⟩,⟨(R u112 Z819 112),(R Z1498 u125 125),Z2691,Z3832⟩,⟨Z1057,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2898,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),Z1236,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z612,Z1401,(R (R u112 Z2486 112) u128 128),Z3617⟩,⟨Z935,Z1529,Z2736,Z3873⟩,⟨(R u18 Z1089 18),(R u98 Z1840 98),Z2947,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1159,(R u98 Z1936 98),Z2994⟩,⟨(R u65 Z440 65),Z1277,(R u43 Z2233 43),Z3337⟩,⟨Z675,Z1432,Z2623,Z3738⟩,⟨(R u18 Z972 18),Z1618,Z2789,Z3916⟩⟩,⟨⟨Z194,Z1196,(R u39 Z2017 39),(R Z3092 u59 59)⟩,⟨(R Z506 u66 66),(R u82 Z1328 82),(R u45 Z2335 45),Z3498⟩,⟨Z777,(R (R Z1469 u31 31) u61 61),Z2664,Z3801⟩,⟨Z1025,(R (R Z1657 u95 95) u128 128),(R Z2855 u103 103),Z3946⟩⟩,⟨⟨Z281,Z1224,(R u45 (R u43 Z2076 43) 45),Z3195⟩,⟨(R (R Z564 u79 79) u107 107),Z1381,(R u112 Z2463 112),Z3578⟩,⟨(R u112 Z823 112),Z1502,(R Z2696 u114 114),Z3841⟩,⟨Z1064,(R u34 Z1801 34),(R Z2907 u128 128),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z363 7),Z1245,(R u98 Z2158 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z616,Z1406,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3635⟩,⟨Z948,Z1534,Z2749,Z3881⟩,⟨(R u82 Z1108 82),(R u45 (R u39 Z1854 39) 45),(R (R Z2961 u123 123) u125 125),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),(R (R (R Z1899 u97 97) u103 103) u109 109),Z2966⟩,⟨(R Z400 u71 71),(R Z1256 u17 17),(R u43 Z2174 43),(R u63 Z3271 63)⟩,⟨(R u45 Z637 45),Z1413,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3684⟩,⟨Z953,Z1540,Z2755,Z3886⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,(R (R Z1179 u71 71) u95 95),(R u98 Z1944 98),Z3003⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R u112 Z2266 112),Z3451⟩,⟨Z703,Z1439,(R Z2641 u123 123),Z3763⟩,⟨(R u82 Z998 82),(R Z1629 u31 31),(R Z2800 u114 114),Z3924⟩⟩,⟨⟨(R u1 Z213 1),Z1210,(R u112 Z2052 112),Z3112⟩,⟨Z515,Z1337,Z2349,Z3536⟩,⟨(R (R Z799 u15 15) u48 48),Z1479,Z2678,Z3817⟩,⟨Z1039,(R u98 Z1739 98),(R Z2881 u55 55),Z3959⟩⟩,⟨⟨(R Z296 u66 66),Z1229,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3220⟩,⟨Z584,(R (R Z1393 u95 95) u123 123),(R u112 Z2472 112),Z3594⟩,⟨(R u82 Z910 82),Z1513,Z2719,Z3858⟩,⟨(R Z1074 u81 81),(R u98 Z1827 98),Z2921,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1129,(R u34 Z1906 34),Z2972⟩,⟨(R Z404 u71 71),Z1264,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3321⟩,⟨Z652,Z1424,Z2598,Z3719⟩,⟨Z963,Z1546,(R Z2778 u50 50),Z3901⟩⟩,⟨⟨Z185,Z1184,Z1955,(R Z3013 u114 114)⟩,⟨Z471,(R u18 Z1299 18),(R Z2273 u107 107),Z3475⟩,⟨Z716,Z1444,(R Z2646 u123 123),Z3784⟩,⟨(R u82 Z1008 82),Z1644,(R Z2805 u114 114),Z3936⟩⟩,⟨⟨(R u65 Z237 65),Z1214,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u43 Z528 43),Z1355,(R u112 Z2369 112),Z3543⟩,⟨(R u112 Z816 112),(R (R Z1495 u95 95) u125 125),Z2682,Z3828⟩,⟨Z1051,(R u43 (R u39 Z1763 39) 43),Z2891,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),Z1233,(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z605,Z1398,(R (R u112 Z2482 112) u128 128),Z3614⟩,⟨Z924,Z1520,(R (R Z2726 u55 55) u61 61),Z3864⟩,⟨(R u18 Z1081 18),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u7 Z1141 7),(R u34 Z1917 34),(R Z2990 u50 50)⟩,⟨(R u1 Z426 1),Z1271,(R u43 Z2227 43),Z3328⟩,⟨(R (R Z670 u79 79) u109 109),Z1428,(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨(R Z967 u81 81),Z1552,Z2783,Z3913⟩⟩,⟨⟨(R Z190 u66 66),Z1190,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3071⟩,⟨Z492,(R u82 Z1322 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3493⟩,⟨Z721,Z1453,Z2654,Z3793⟩,⟨(R u82 Z1012 82),(R (R Z1654 u95 95) u128 128),(R u127 Z2843 127),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z247,Z1218,(R u45 (R u43 Z2065 43) 45),(R Z3123 u128 128)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1367 u31 31) u59 59),Z2375,Z3574⟩,⟨Z820,(R (R Z1499 u95 95) u125 125),Z2692,Z3835⟩,⟨Z1058,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2901,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z353,Z1239,(R u98 Z2152 98),(R Z3229 u128 128)⟩,⟨Z613,Z1402,(R (R u112 Z2487 112) u128 128),Z3619⟩,⟨Z936,Z1530,Z2739,Z3874⟩,⟨(R u18 Z1094 18),(R u98 Z1841 98),Z2948,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1162,(R u98 Z1937 98),Z2995⟩,⟨(R u65 Z441 65),Z1280,Z2239,Z3339⟩,⟨Z694,Z1433,Z2624,Z3739⟩,⟨(R u18 Z981 18),Z1620,Z2793,Z3917⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1197,(R u39 Z2021 39),(R Z3093 u59 59)⟩,⟨(R Z507 u66 66),(R u82 Z1329 82),(R u45 Z2337 45),Z3506⟩,⟨Z788,(R (R Z1470 u31 31) u61 61),Z2665,Z3803⟩,⟨Z1027,(R u34 Z1723 34),Z2859,Z3955⟩⟩,⟨⟨Z282,Z1225,(R u45 (R u43 Z2077 43) 45),(R Z3198 u61 61)⟩,⟨Z565,(R Z1388 u95 95),(R u112 Z2465 112),Z3579⟩,⟨(R Z824 u79 79),Z1503,(R Z2697 u114 114),Z3847⟩,⟨Z1065,(R u34 Z1802 34),(R Z2909 u128 128),Z4019⟩⟩,⟨⟨Z391,Z1247,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨Z617,Z1407,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3637⟩,⟨Z949,Z1535,(R Z2750 u125 125),Z3882⟩,⟨(R u82 Z1109 82),(R u39 Z1855 39),(R Z2962 u123 123),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4075,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2968⟩,⟨(R Z401 u71 71),(R Z1259 u17 17),(R u43 Z2179 43),(R u63 Z3273 63)⟩,⟨(R u45 Z638 45),Z1414,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3686⟩,⟨Z960,Z1541,Z2761,Z3895⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R (R Z1180 u71 71) u95 95),(R u98 Z1948 98),Z3004⟩,⟨(R u65 Z450 65),Z1288,(R u112 Z2267 112),Z3469⟩,⟨Z704,Z1440,(R Z2642 u123 123),Z3765⟩,⟨(R u82 Z999 82),(R Z1630 u31 31),(R Z2801 u114 114),Z3925⟩⟩,⟨⟨(R u65 Z225 65),Z1211,Z2053,Z3113⟩,⟨(R u43 Z516 43),Z1341,(R Z2355 u48 48),Z3538⟩,⟨(R (R Z800 u15 15) u48 48),Z1481,Z2679,Z3823⟩,⟨Z1043,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2883 u55 55),Z3960⟩⟩,⟨⟨(R Z298 u66 66),Z1230,Z2117,Z3221⟩,⟨Z588,Z1394,(R u112 Z2474 112),Z3595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1515,(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R Z1075 u81 81),(R u98 Z1828 98),Z2922,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1130,(R u34 Z1910 34),Z2977⟩,⟨Z405,Z1265,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3324⟩,⟨(R (R Z666 u79 79) u109 109),Z1425,Z2604,Z3721⟩,⟨(R Z964 u81 81),Z1547,(R Z2779 u50 50),Z3902⟩⟩,⟨⟨Z186,Z1186,(R u39 Z1959 39),(R Z3015 u114 114)⟩,⟨Z486,(R u18 Z1303 18),(R u45 Z2285 45),Z3488⟩,⟨Z718,Z1446,Z2647,Z3787⟩,⟨(R u82 Z1009 82),Z1646,(R u127 Z2834 127),Z3937⟩⟩,⟨⟨(R u65 Z238 65),Z1215,(R u112 Z2057 112),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u43 Z532 43),(R (R Z1363 u31 31) u59 59),(R u112 Z2370 112),Z3553⟩,⟨Z817,(R (R Z1496 u95 95) u125 125),Z2683,Z3829⟩,⟨Z1052,(R u43 (R u39 Z1764 39) 43),Z2895,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),Z1234,(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z606,Z1399,(R (R u112 Z2484 112) u128 128),Z3615⟩,⟨Z926,Z1527,Z2730,Z3866⟩,⟨(R u18 Z1083 18),(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z1922 34),(R Z2991 u50 50)⟩,⟨(R u65 Z434 65),Z1273,(R u43 Z2231 43),Z3333⟩,⟨Z671,Z1429,(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z970,Z1606,Z2787,Z3914⟩⟩,⟨⟨(R Z191 u66 66),Z1191,Z2011,Z3086⟩,⟨Z497,(R u82 Z1323 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3495⟩,⟨Z722,Z1455,Z2655,Z3794⟩,⟨Z1021,(R (R Z1655 u95 95) u128 128),(R u127 Z2847 127),Z3944⟩⟩,⟨⟨Z275,Z1222,(R u43 Z2067 43),Z3177⟩,⟨(R (R Z561 u79 79) u107 107),Z1369,(R Z2380 u109 109),Z3575⟩,⟨(R u112 Z821 112),Z1500,Z2693,Z3837⟩,⟨Z1059,(R (R (R Z1798 u97 97) u103 103) u107 107),Z2904,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z361 7),Z1241,(R u98 Z2154 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z614,Z1403,Z2488,Z3620⟩,⟨Z937,Z1532,(R Z2747 u125 125),Z3875⟩,⟨(R u82 Z1103 82),Z1850,(R (R Z2959 u123 123) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R Z139 u71 71),Z4161,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1168,(R u98 Z1938 98),Z2997⟩,⟨(R u65 Z443 65),(R Z1282 u81 81),(R u112 Z2261 112),Z3341⟩,⟨Z696,Z1436,Z2627,Z3741⟩,⟨(R u18 Z983 18),Z1623,Z2794,Z3918⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1198,Z2027,(R Z3094 u59 59)⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),(R u45 Z2338 45),Z3517⟩,⟨Z789,(R (R Z1471 u31 31) u61 61),(R Z2670 u50 50),Z3806⟩,⟨Z1032,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2872,Z3956⟩⟩,⟨⟨Z287,Z1226,(R u43 Z2080 43),(R Z3199 u61 61)⟩,⟨Z571,(R (R Z1389 u95 95) u123 123),(R u112 Z2466 112),Z3589⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1504,(R Z2699 u114 114),Z3848⟩,⟨Z1069,(R u34 Z1811 34),(R Z2910 u128 128),Z4028⟩⟩,⟨⟨Z392,Z1248,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨Z618,Z1410,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3639⟩,⟨Z950,Z1536,(R Z2751 u125 125),Z3883⟩,⟨(R u82 Z1113 82),(R u45 (R u39 Z1866 39) 45),(R Z2963 u125 125),Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
