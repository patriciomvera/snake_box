import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12482723875) (lf 548871) (lf 548871)) (lf 11879686285) (lf 663569) (lf 13872528070710125199416)) (node (node (lf 2080497671) (lf 126456722931776) (lf 2080497671) (lf 2080497671)) (lf 133603213631667) (lf 5973401685) (lf 3326251)) (node (lf 1253401) (lf 1116998273120764056) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 827437) (lf 126457260597382) (lf 129207784521898) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 63228026183699) (lf 1056889)) (node (node (lf 7674638256168252833928) (lf 15369683030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515701) (lf 136903762043081) (lf 3211577)) (node (lf 32437673631771) (lf 12550774941) (lf 1892455) (lf 3342697)) (node (lf 100617059360903) (lf 15638077641) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 109960827576454) (lf 128654538260526) (lf 109960827576454) (lf 109960827576454)) (lf 62126769446953) (lf 6241853525) (lf 3547567)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 14832853203) (lf 3260741)) (node (lf 120409073868939) (lf 12953526449) (lf 62129454243913) (lf 3424627)) (node (lf 32438747504683) (lf 129207314768011) (lf 64329148555315) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 105565599039546) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 48934106488855) (lf 3440927)) (node (node (lf 47830836371475) (lf 136355683172466) (lf 47830836371475) (lf 47830836371475)) (lf 35737953443865) (lf 14832853197) (lf 3359063)) (node (lf 106113677893777) (lf 1745101) (lf 1117024664621449416) (lf 3383707)) (node (lf 129205167055019) (lf 14027432077) (lf 13724904574675183108148) (lf 12482723870)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 7583965201) (lf 136905641238713)) (node (node (lf 79174434898054) (lf 136352327729216) (lf 79174434898054) (lf 79174434898054)) (lf 8929061901273753084066) (lf 5973401625) (lf 3506479)) (node (lf 119307817394327) (lf 172627285393434) (lf 1053968771944571042) (lf 3539297)) (node (lf 1482915) (lf 5973286983) (lf 13429720636300764741676) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 133605361361107) (lf 1056833)) (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 16443154581) (lf 136903761928345) (lf 3473723)) (node (lf 50031738724379) (lf 1581237) (lf 1612345848116068390) (lf 3506539)) (node (lf 819750800901554310) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 10201374744))) (node (node (node (lf 1812062219) (lf 102266795671606) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 14832804051) (lf 3244301)) (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 101167352037526) (lf 14698569883) (lf 3342663)) (node (lf 1286173) (lf 680003) (lf 66528037642313) (lf 3309941)) (node (lf 58827831894059) (lf 5436448843) (lf 1666395641519685682) (lf 119857237147676))) (node (node (node (lf 95117487743115) (lf 12483076154) (lf 95117487743115) (lf 95117487743115)) (lf 63225878470707) (lf 1540278906820018198) (lf 3178789)) (node (lf 47832447049751) (lf 106115288719541) (lf 995415378645057692) (lf 3539287)) (node (lf 319523) (lf 1630279) (lf 1630362445917470794) (lf 3506559)) (node (lf 8633859947400709554314) (lf 5436432455) (lf 136905641320629) (lf 14630469662)))) (node (node (node (node (lf 1335443) (lf 14630469667) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 114912656949392) (lf 136904768684216)) (node (node (lf 88520417992841) (lf 1876035) (lf 88520417992841) (lf 88520417992841)) (lf 3825639475) (lf 5973385241) (lf 3277107)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 827491) (lf 3359079)) (node (lf 125356406571170) (lf 7047159881) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 102266258800686) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 133605361344659) (lf 3227907)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (lf 31339772698647) (lf 1794139) (lf 3375425)) (node (lf 50029859659787) (lf 1482909) (lf 128108608413863) (lf 3342701)) (node (lf 3825541159) (lf 7181393995) (lf 132506789224625) (lf 131951596797976))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 16443449557) (lf 3277077)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 6241869909) (lf 3359055)) (node (lf 8117288054694580748428) (lf 696393) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 90068884478223274941366282) (lf 7315529805) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 1140973579) (lf 131953878499386) (lf 1140973579) (lf 1140973579)) (lf 92487031319405306755432466) (lf 14564384967) (lf 3309861)) (node (lf 118207768879251) (lf 136902151184567) (lf 8657772625) (lf 3359067)) (node (lf 1368227) (lf 6912925767) (lf 130307900334283) (lf 9663922192)) (node (lf 7315234859) (lf 183623811153934) (lf 16712114389) (lf 15704342558)))) (node (node (node (node (lf 1543577607) (lf 1335397) (lf 1543577607) (lf 1543577607)) (lf 97318524477583) (lf 63228026200147) (lf 1941725)) (node (node (lf 6493974569610265067656) (lf 16241279043) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622771) (lf 8120901657) (lf 3424567)) (node (lf 7969822190145161560200) (lf 12953542813) (lf 1876195) (lf 3539303)) (node (lf 56628003266567) (lf 14564270279) (lf 16175177901) (lf 10939990040))) (node (node (node (lf 22541129293831) (lf 119858445107246) (lf 22541129293831) (lf 22541129293831)) (lf 62125695688721) (lf 1744981) (lf 3350935)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 1558296054712647754) (lf 3547567)) (node (lf 120407060603027) (lf 1441222253865271344) (lf 127558852591782) (lf 3482023)) (node (lf 3288670217) (lf 99740291233316286277107722) (lf 132506722107568) (lf 10469269532))) (node (node (node (lf 11476787339) (lf 128655075131446) (lf 11476787339) (lf 11476787339)) (lf 132504104607889) (lf 9003002018649834406036) (lf 3490077)) (node (node (lf 30238650343447) (lf 133056611369066) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 6241755165) (lf 3539279)) (node (lf 157232243326990) (lf 11953940565911115726914) (lf 136905372803273) (lf 3187075)) (node (lf 129204361732267) (lf 14832738507) (lf 134156727763122) (lf 286750))) (node (node (node (lf 3154255887) (lf 117660629778496) (lf 3154255887) (lf 3154255887)) (lf 102816485367955) (lf 14430134423) (lf 3326247)) (node (lf 118209782145171) (lf 136901614280857) (lf 193522637176912) (lf 3539291)) (node (lf 434211) (lf 127008023060679) (lf 129758144512202) (lf 100065222246416)) (node (lf 1417387) (lf 663629) (lf 2039929) (lf 11677319203))))) (node (node (node (node (node (lf 548875) (lf 12483584058) (lf 548875) (lf 548875)) (lf 15906250925) (lf 7583965201) (lf 13872528070710125068344)) (node (node (lf 3154370575) (lf 128655746220096) (lf 3154370575) (lf 3154370575)) (lf 133602945163411) (lf 66526426882133) (lf 3359023)) (node (lf 48932092846103) (lf 1531963) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 827445) (lf 126458200121478) (lf 1941613) (lf 119856431841296))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 102158438002440724053245970) (lf 8658034753)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 16443187381) (lf 119311441666201) (lf 3359035)) (node (lf 50029859676187) (lf 1532077) (lf 57731273482311) (lf 3359083)) (node (lf 127005875364007) (lf 14027399305) (lf 62129722695729) (lf 10201096216))) (node (node (node (lf 109961364447366) (lf 131953073193006) (lf 109961364447366) (lf 109961364447366)) (lf 62126769446929) (lf 5973385237) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 16107044965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 14832853195) (lf 3293509)) (node (lf 981870491076804746) (lf 106115221553312) (lf 62129454243881) (lf 3539315)) (node (lf 58827026571307) (lf 119860459298954) (lf 64329148424243) (lf 105563585773596))) (node (node (node (lf 7453250302387237781643) (lf 12482797626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 1540279456911474758) (lf 3473695)) (node (lf 47832446984211) (lf 66524816023593) (lf 14832853149) (lf 3424599)) (node (lf 106113677861009) (lf 1876173) (lf 1925227) (lf 3408255)) (node (lf 129204361715851) (lf 15906611405) (lf 13724918087123332661300) (lf 12885426206)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 132505178579089) (lf 136905574121688)) (node (node (lf 10035389073414974177288) (lf 14362001475) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8929043885775664726162) (lf 66526426882121) (lf 3522863)) (node (lf 101715631349909) (lf 172627285327898) (lf 1089997568963535010) (lf 3162467)) (node (lf 1482925) (lf 7047028807) (lf 13429734148748914294828) (lf 128652524994576))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 26941189365777) (lf 120410819158163) (lf 3162371)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 1117012018962530504) (lf 3506491)) (node (lf 32437673615379) (lf 12953428125) (lf 1612345298024710182) (lf 3539307)) (node (lf 1035923583015338118) (lf 1663051) (lf 13577380161131920359472) (lf 15369175064))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 16443416787) (lf 3457297)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 100617260679318) (lf 14698504347) (lf 3424585)) (node (lf 51129237069837) (lf 811075) (lf 66528037642281) (lf 3342709)) (node (lf 58827026554891) (lf 6241755211) (lf 1666395090623021106) (lf 10469810204))) (node (node (node (lf 95118293082253) (lf 15369453626) (lf 95118293082253) (lf 95118293082253)) (lf 63225610002451) (lf 14564384979) (lf 3195173)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 1794263) (lf 3178841)) (node (lf 352291) (lf 5839069255) (lf 1630362445917470762) (lf 3539327)) (node (lf 8633913990596238000266) (lf 5436432399) (lf 16443662549) (lf 827422)))) (node (node (node (node (lf 89070240874630) (lf 14631067738) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417102) (lf 1728595) (lf 16443613405)) (node (node (lf 97316510998665) (lf 15435874371) (lf 97316510998665) (lf 97316510998665)) (lf 7852171315) (lf 66526426865689) (lf 3309875)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 860261) (lf 3424615)) (node (lf 1368103) (lf 5973286921) (lf 15906726093) (lf 85772107743256))) (node (node (node (lf 11208417415) (lf 105564793733166) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 981902380739747986) (lf 3260675)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 51133398278219) (lf 3440961)) (node (lf 50031738740763) (lf 1417373) (lf 127008828350631) (lf 3285391)) (node (lf 2751782921) (lf 6107521035) (lf 132506990739664) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 12214640694) (lf 11476770955) (lf 11476770955)) (lf 106114751766673) (lf 14564368533) (lf 3162391)) (node (node (lf 17044108140563) (lf 133056342933606) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558569) (lf 6241869901) (lf 3440975)) (node (lf 17044242358287) (lf 827465) (lf 136905372803303) (lf 3449251)) (node (lf 90068884532266470469812234) (lf 7315628109) (lf 133605898215603) (lf 131951865233436))) (node (node (node (lf 1140973575) (lf 133053390143546) (lf 1140973575) (lf 1140973575)) (lf 102816619602099) (lf 14564384919) (lf 3326245)) (node (lf 100615582834823) (lf 136901614297241) (lf 1585337443753328720) (lf 3391835)) (node (lf 1400995) (lf 5839052807) (lf 130307900334251) (lf 9663963152)) (node (lf 3288702989) (lf 183623811121166) (lf 16712114357) (lf 16107044894)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 96218744414351) (lf 63228026216531) (lf 16376496348)) (node (node (lf 7674638247921714299016) (lf 16643981379) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482931) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 1269787) (lf 1581243) (lf 1908965) (lf 3178857)) (node (lf 56628540137479) (lf 15638012103) (lf 132507057627309) (lf 95667712540696))) (node (node (node (lf 9740205152083657170950) (lf 11677769774) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416605713) (lf 5973385299) (lf 3449251)) (node (node (lf 14161207443) (lf 15435874405) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 1558296054712647706) (lf 3178821)) (node (lf 120407060603019) (lf 175930450911288) (lf 127008761233574) (lf 3506545)) (node (lf 7046832169) (lf 129207314784459) (lf 1085497268139327664) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (lf 864788446912544912) (lf 1761367) (lf 3522845)) (node (node (lf 47830836387863) (lf 136355146301546) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 12839352759550854397980) (lf 3162451)) (node (lf 1288046537603203086) (lf 1679561) (lf 1117024664621465828) (lf 3219847)) (node (lf 129205167038635) (lf 15906480331) (lf 133605831098546) (lf 1335326))) (node (node (node (lf 25840603750411) (lf 119859653066816) (lf 25840603750411) (lf 25840603750411)) (lf 133603213615283) (lf 14430036119) (lf 3162411)) (node (lf 118209782145159) (lf 136902151184537) (lf 193522637144144) (lf 3244381)) (node (lf 434217) (lf 127007083520135) (lf 129758144512170) (lf 102264245534736)) (node (lf 11611234445) (lf 7583965261) (lf 66528305946681) (lf 11678277678))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885426211) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417357) (lf 7583965261) (lf 13872528070709319761976)) (node (node (lf 96216999387275) (lf 131954281152576) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 5973401673) (lf 3408175)) (node (lf 48932092846101) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 10773348927599370633250) (lf 1646665) (lf 62129722712141) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 102158438020455122562727954) (lf 1056881)) (node (node (lf 5570207763) (lf 128657222615126) (lf 5570207763) (lf 5570207763)) (lf 1482901) (lf 136903762043033) (lf 3391803)) (node (lf 32437539397651) (lf 1532061) (lf 1612345848116297798) (lf 3391851)) (node (lf 127005338427527) (lf 15638143177) (lf 13577380161132188991568) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 91882494582086001678942224) (lf 7852499029) (lf 3211529)) (node (node (lf 10182981059645284720658) (lf 16108003440) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101167352135846) (lf 121510733439179) (lf 3342661)) (node (lf 981886983818403986) (lf 581699) (lf 66527500755017) (lf 3195253)) (node (lf 58827831877675) (lf 128656552321162) (lf 1666395641519816786) (lf 10469531676))) (node (node (node (lf 9887797121271134789642) (lf 117660227125306) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 63225878454323) (lf 1540279456911474710) (lf 3490079)) (node (lf 30238650327047) (lf 66524816023577) (lf 14832803997) (lf 3473751)) (node (lf 105563922071704) (lf 1876181) (lf 59930564976683) (lf 3441023)) (node (lf 129205167022219) (lf 14832738445) (lf 16712114419) (lf 548894)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 26941189349415) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 10035389090457605750796) (lf 14630469699) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8929061900174174208146) (lf 66526426882073) (lf 3178801)) (node (lf 101715094446217) (lf 1414162721943142426) (lf 1089999767986790562) (lf 3309923)) (node (lf 1876141) (lf 5973352521) (lf 16175177963) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 62125695688749) (lf 133605361377491) (lf 3187075)) (node (node (lf 3422773267) (lf 14630559834) (lf 3422773267) (lf 3422773267)) (lf 31339772796967) (lf 977398781112287384) (lf 3522875)) (node (lf 50029859659795) (lf 1581229) (lf 128108608643271) (lf 3178861)) (node (lf 1035927981061849222) (lf 6107537483) (lf 132507057856721) (lf 126454038577176))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 106114751783057) (lf 14295916693) (lf 3490065)) (node (node (lf 117110136316053) (lf 16644874360) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 990912328639266970) (lf 3162443)) (node (lf 1279072873654468628) (lf 598083) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 58827831861259) (lf 7315497035) (lf 134706483716307) (lf 15369207836))) (node (node (node (lf 918828892453707914) (lf 126456320278586) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878437907) (lf 119311441748167) (lf 3227941)) (node (lf 84023517546404981246148614) (lf 136901614297269) (lf 1786070) (lf 3211609)) (node (lf 417827) (lf 6912811079) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 1417261) (lf 5436399631) (lf 16443662517) (lf 1875998)))) (node (node (node (node (lf 1105927) (lf 827427) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 50033618231379) (lf 2007277)) (node (node (lf 114910844559501) (lf 15704342595) (lf 114910844559501) (lf 114910844559501)) (lf 3825639445) (lf 8120901705) (lf 3359031)) (node (lf 7969822186296669536392) (lf 12953542837) (lf 893029) (lf 3457383)) (node (lf 56628540153895) (lf 99135754527527676485877768) (lf 15906726061) (lf 10200793112))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 1089988771796639890) (lf 3293443)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 51133398278171) (lf 3506497)) (node (lf 50031738707987) (lf 864793395117523100) (lf 127558852821190) (lf 3375473)) (node (lf 7046766631) (lf 7181262859) (lf 132506990739632) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 15369420854) (lf 13624254603) (lf 13624254603)) (lf 132504104607917) (lf 16443482325) (lf 3211543)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 6241869853) (lf 3457359)) (node (lf 157232243359766) (lf 696397) (lf 132506789404873) (lf 3473785)) (node (lf 102816082665643) (lf 6241755149) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 25840603766799) (lf 136351925076026) (lf 25840603766799) (lf 25840603766799)) (lf 100617462112403) (lf 119311441649815) (lf 3260711)) (node (lf 118207768879239) (lf 106115288703129) (lf 193520221225040) (lf 3473755)) (node (lf 1466531) (lf 6912794631) (lf 130307900137643) (lf 10939924496)) (node (lf 7315267629) (lf 183623408467982) (lf 136905641074869) (lf 16241279006)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 50033618214931) (lf 3129472)) (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170901) (lf 136903762043093) (lf 3506487)) (node (lf 17044376608787) (lf 12550840477) (lf 1941733) (lf 3211625)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 15906480301) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 15369355310) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 6241820755) (lf 3482023)) (node (node (lf 12013756563) (lf 15436914790) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 1558296054712582170) (lf 3195205)) (node (lf 120409073885339) (lf 175930450911280) (lf 1908841) (lf 3539313)) (node (lf 7046897705) (lf 120410282221707) (lf 1990771) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 133053121708086) (lf 11476885643) (lf 11476885643)) (lf 1080961229026328720) (lf 48934106587207) (lf 3359007)) (node (node (lf 47832447000599) (lf 133057014022256) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 14832853205) (lf 3277139)) (node (lf 88521223381137) (lf 1745097) (lf 1080992019110461640) (lf 3416479)) (node (lf 129204227498123) (lf 14832771277) (lf 2007157) (lf 11677319198))) (node (node (node (lf 2080497675) (lf 12885729344) (lf 2080497675) (lf 2080497675)) (lf 133602810945683) (lf 972895731106496662) (lf 3244331)) (node (lf 963853893275631750) (lf 864792845495992472) (lf 1859683) (lf 3318163)) (node (lf 827433) (lf 127008023044231) (lf 129758144315562) (lf 105562780467216)) (node (lf 15906218155) (lf 663625) (lf 66527500640313) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (lf 1941677) (lf 7583965257) (lf 136905641238745)) (node (node (lf 96216999387271) (lf 133053792796736) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 8120901719) (lf 3457327)) (node (lf 101715631349911) (lf 172627285393450) (lf 133606435250403) (lf 3514795)) (node (lf 1417379) (lf 5436416071) (lf 62129722712109) (lf 15369109520))) (node (node (node (lf 9597689991) (lf 16241279011) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 133605092925651) (lf 8657969217)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 2007221) (lf 136903762026649) (lf 3440955)) (node (lf 32437539397643) (lf 12953493661) (lf 1612345848116297766) (lf 3457387)) (node (lf 127005875298439) (lf 15638012041) (lf 13577380161132188991536) (lf 119856968712216))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (lf 106114751783085) (lf 14564368595) (lf 3227913)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135830) (lf 14698569931) (lf 3211591)) (node (lf 981886983818403978) (lf 614467) (lf 66527500754985) (lf 3277173)) (node (lf 32438747488267) (lf 1679437) (lf 1666395641519816754) (lf 117658213859356))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 1540279456911376406) (lf 3522847)) (node (lf 47830836371463) (lf 94300641405253634983526424) (lf 14832738461) (lf 3490135)) (node (lf 105563922071696) (lf 125358554317000) (lf 58830516477995) (lf 3473791)) (node (lf 6862972516324592599178) (lf 15906480269) (lf 136905641320661) (lf 14362001438)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (lf 26941189316623) (lf 131955422757064) (lf 136905573990584)) (node (node (lf 10035389090457605750792) (lf 827459) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1482805) (lf 8120901717) (lf 3211569)) (node (lf 6789122479188201341064) (lf 12550824107) (lf 1876069) (lf 3342691)) (node (lf 1876149) (lf 7047094345) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 100067235512366) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 133605092909203) (lf 3195139)) (node (node (lf 5570256915) (lf 15369715802) (lf 5570256915) (lf 5570256915)) (lf 31339772796951) (lf 1117012018828214424) (lf 3350935)) (node (lf 32437673615371) (lf 1581213) (lf 128108608643239) (lf 3244397)) (node (lf 3288670247) (lf 7181279307) (lf 132507057856689) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 132504104607919) (lf 14832836821) (lf 3522833)) (node (node (lf 954862087519248530) (lf 128658296356966) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558581) (lf 1810525) (lf 3342667)) (node (lf 1279072873654468620) (lf 630851) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 90067113590792198824411146) (lf 6241787981) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 128655343566906) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 119311441748119) (lf 3260709)) (node (lf 100615582834835) (lf 106115288719513) (lf 6241853521) (lf 3277145)) (node (lf 811043) (lf 56630687899719) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 3288703019) (lf 183623811153990) (lf 134706483601589) (lf 15435874334)))) (node (node (node (node (lf 1006706695) (lf 1876003) (lf 1006706695) (lf 1006706695)) (lf 1360112928808026126) (lf 63227757764691) (lf 2007261)) (node (node (lf 97317584773257) (lf 16107044931) (lf 97317584773257) (lf 97317584773257)) (lf 7852204085) (lf 5973286937) (lf 3408183)) (node (lf 7969822190145161576584) (lf 12953542829) (lf 958565) (lf 3506535)) (node (lf 56628540203047) (lf 14027399367) (lf 16175177933) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 117659421818926) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 1089990970819895442) (lf 3326211)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 51133398212635) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 1581121) (lf 127558852821158) (lf 3457393)) (node (lf 3825606697) (lf 58829979607051) (lf 132506990543024) (lf 10469228572))) (node (node (node (lf 10403045515) (lf 126456051843126) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 16443416725) (lf 3244315)) (node (node (lf 17044108140551) (lf 131957099724906) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023607) (lf 6241820701) (lf 3490127)) (node (lf 157232243359758) (lf 827469) (lf 136904835915977) (lf 3539321)) (node (lf 96218878664843) (lf 14027432139) (lf 134156727894194) (lf 136349911810076))) (node (node (node (lf 2080514063) (lf 12885450816) (lf 2080514063) (lf 2080514063)) (lf 133602945179827) (lf 14430134471) (lf 3309863)) (node (lf 118209782161559) (lf 136902151184565) (lf 193522637176920) (lf 3490139)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 129207851638955) (lf 95667175669776)) (node (lf 11879686315) (lf 1712209) (lf 9150688575524852891828) (lf 16643981342)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 63227757748243) (lf 8658034801)) (node (node (lf 7674638256168252850312) (lf 14362124374) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443154611) (lf 119311441764505) (lf 3522871)) (node (lf 17044376608779) (lf 1532085) (lf 2007269) (lf 3309929)) (node (lf 88859811084653856798556166) (lf 14564335817) (lf 8855504637150434525356) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 126455514972206) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 7852433491) (lf 3514795)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 1558295504352788506) (lf 3227973)) (node (lf 120409073868947) (lf 1441222253865271344) (lf 66528037642343) (lf 3391859)) (node (lf 1400875) (lf 129206375243915) (lf 64329148555347) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 1080969475564863632) (lf 48934106587159) (lf 3408159)) (node (node (lf 30238650327059) (lf 136355548954736) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023605) (lf 121510733455517) (lf 3342675)) (node (lf 106113677893785) (lf 1876169) (lf 1117020816129425608) (lf 3359103)) (node (lf 102816082649227) (lf 15906513101) (lf 66528306159669) (lf 12214255646))) (node (node (node (lf 25840603750407) (lf 15369502784) (lf 25840603750407) (lf 25840603750407)) (lf 102816619585683) (lf 1777753) (lf 3309867)) (node (lf 963870385950048390) (lf 1116998273120780468) (lf 63229100089443) (lf 3375457)) (node (lf 434221) (lf 117661167575174) (lf 1062978719843958954) (lf 9664225296)) (node (lf 1450157) (lf 925777) (lf 13872528070710125199448) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238e11c82431065 0x238c3bb82370ef9 0x23961ff83ee91c7 0x239e1a2834b0a49) (w 0x1c42474c39f06cd 0x1d8432e47118ec2 0x1eb2476c6b111d7 0x1ac2477c53f0932)) (q (w 0x12643d848f18ec2 0x4cc0aa48f391be 0x22e43fb887511eb 0x1ade32086b691ef) (w 0x1acc47cc7530ea1 0x23f6283853491f7 0x1a0a47fc4a306cd 0x1d4c38049018ec2))) (q (q (w 0x13ec3a8c7510e03 0x241629f85fe9207 0x564483c8eb0dfd 0x190c3af861c9213) (w 0x242e3b0875e8c87 0x13ec486c61d0dfe 0x1a8e3b086a2921f 0x61436186fd0ce1)) (q (w 0x18f438a491186b2 0x1d3a489c52b0e2b 0x245630e890b9216 0x23c43414917920a) (w 0x246616682c68d07 0x1cd248dc3d711d1 0x247e3af891d8ec2 0x55c490c6410ccd)))) (q (q (q (w 0x248e30e876b0266 0x162435f874d0e5d 0x1c1c326458986b2 0x24960f082248c9b) (w 0x249e07981a10591 0x1f4a494c237067d 0x1872495c8b509aa 0x19043b5492d8ed2)) (q (w 0x24c6333892f8c3a 0x24ce34387390cc5 0x24d629581930595 0x55a49bc40909f5) (w 0x72410949398266 0x24f63ee87e11277 0x13ec49fc5fd0b55 0x1ac437f8735067e))) (q (q (w 0x5d414280129283 0x251616b82b29287 0x8ce119854b0b4d 0x15f24a3c0290085) (w 0x16444a4c22100b6 0x55a4a5c1d90496 0x3640ac494d9266 0x254614c8286929f)) (q (w 0xc1c4a9c6a30d61 0x16342d949558676 0x25660d1853692af 0x1294308495b8aa6) (w 0x257e2f285d892bb 0x5624b0c58d0af1 0x21824b1c33d11da 0x4a4b2c32f064a))))) (q (q (q (q (w 0xcbc3f14967901e 0x25ae383870492d3 0x1ce436a496d8d6a 0x1b5a4b7c7670dab) (w 0xca40c846d78e0e 0x18ee31d869892e3 0x1bc234cc90709f1 0x25d637f89738ec2)) (q (w 0x1a924bbc63f0d55 0x25ee32f89798eba 0x21824bbc9770ded 0x18a443d497d8c52) (w 0x204e409801292ff 0x4a403c8070025 0x1ccc33748039006 0x31606281850ca2))) (q (q (w 0x1872328c6390d89 0x24bc34f47658eca 0x23fe24f88fe925f 0xcf24c0c1a3043d) (w 0x18f4343498392da 0x51c0068144930b 0x51e3b08694828b 0x1a5628e851f0c35)) (q (w 0x19844c3c7530dc5 0x1b824c5c4671313 0x1ffc009498d8ec2 0x1a1c39c87668fff) (w 0x1a2a343c2150c3a 0x261c369468b8c82 0x8824c7c3f308ce 0xb5c455499183ae)))) (q (q (q (w 0xb2a4c9c879109e 0x13841b349958346 0x266624387f6932f 0x266e427848710bd) (w 0x19924cec98d0dfd 0x1294307499f8c7e 0x1a843ad866a9343 0xbcc163466b830a)) (q (w 0x18fc38284f88d43 0x228440781908c7f 0x268e35d8358901f 0x18e60c286390ce5) (w 0x175a339c5e50c1d 0x269e28c89a58a3e 0x1a5a4d4c1e1043d 0x17942eb49ab92f2))) (q (q (w 0x26be283857a935b 0x1bfc4d8c7610da1 0x1bca4dac3f31367 0x141c2ed49b78eba) (w 0x26ee2f2860a9373 0x1fda4dec6d50cc5 0x188444449bf8c42 0x188442f49c18c52)) (q (w 0x22844c581589387 0x68c29c49c58fda 0x27260d18224938f 0x187419e88f10ebd) (w 0x27360ef82249397 0x273e444853f1109 0xb9e465866b05cd 0x21e2335c7fb0025)))))) (q (q (q (q (q (w 0x13fc3f8498f931e 0xa7406749d18fea 0x275631088d493a7 0x275e28c851f0ba9) (w 0x5624ecc1df0441 0x6aa4edc2151266 0xe842af41ab82e2 0x1f3a4eec5b70b6a)) (q (w 0x277e43687ef0242 0x19943b4c7070ed1 0x278649881588ccb 0x278e312862111bd) (w 0x279628d851f0c19 0x279e077827f058d 0x27a61cf83a50b71 0x211a31ec63d0e6d))) (q (q (w 0x15f24f5c837090e 0xcfa4f6c1f9040e 0x1d4c3a049ef846a 0x14c02c80988e83) (w 0xcec478872280a7 0x254e4a983088e47 0x1d6431549f18676 0x614002866913e7)) (q (w 0x1cfe3ae873e93eb 0xcf24fbc1c9042d 0x12341c2130d06 0x7aa315c62d0c56) (w 0x1d74342462d83ee 0x1ed2352c6a50d0b 0x211a4fcc2d505ae 0x20ca4fdc8750392)))) (q (q (q (w 0x1ab24fec82f05ae 0x65c29546418c82 0x5dc28c850a8d5b 0x17402f85808a17) (w 0x16402d858093ff 0x280e2c6857a9403 0x186a48ec91d0da1 0x7841104a058bba)) (q (w 0x26ae4d582b2940f 0x1f8a504c58d0c35 0x9a42e54a0b85ae 0x265e26e8996941b) (w 0x1c9a507c4510bed 0xa9c30d4a118e72 0x7e40ff82209427 0x285e1348308942b))) (q (q (w 0x1a5c50cc75d0e49 0x287632083069437 0x1c9250fc5550b65 0x160c2d946858d0a) (w 0x1aec3ac86da8e4b 0x288629e85248db7 0x1e32366c7590d99 0x288e4718843046a)) (q (w 0x2222512c98d0e69 0x1d4c3894a2785b6 0x28a622783668e27 0x16ca515c18b04bd) (w 0x7fc19a4a2d8abe 0x28c62248366945f 0x180a519c29b0669 0x14f43084a35891a))))) (q (q (q (q (w 0x28e62ae860a946f 0xb2a51dca110ad9 0x1e640094a3d8356 0x28fe15083428f33) (w 0xd6400289f30d75 0x27ce14d82868d77 0x2906131826713e9 0xc4a521c2810595)) (q (w 0x89c2dd4a458502 0x2926228861a948f 0x1f1a525c6410611 0x1422526c89d0252) (w 0xe641bf45098a32 0x260e4c184f6949f 0x64239dc7070e75 0xc4c16382a103b6))) (q (q (w 0x11542ea4a518502 0x3e407d801294a7 0x295e06d815494ab 0xb1a52cc2810bb5) (w 0x1d7432f4a5b84ea 0x29764bd81568ebb 0x242c3014a5f8612 0x243427b490b8c3a)) (q (w 0x298e4db876294c3 0x1aea532c61d0972 0x14e21d6c3ad0766 0x17521d9c3a1072e) (w 0x81c0c84a678a0e 0x29a6307861b0542 0xc162b783050b95 0xffc1f889b309e5)))) (q (q (q (w 0x29b62a985b894d7 0x29be233899d09f5 0x1aea379c75d0de5 0x16e23aec41d082a) (w 0x18141138a718a7a 0x12f2539c2e5067e 0x1bd253ac3b10246 0x1c9e39386f58e72)) (q (w 0x29de1d8856f0972 0x55c53cc90709f5 0x55253dc0770802 0x240c3024a7d8242) (w 0x262a481c53f0932 0x29fe52b80db0912 0x28404e80270085 0x2a061668602804f))) (q (q (w 0x199630e866502ad 0x164c2bc4a838106 0x1cee39d8704950b 0x1692543c2810bad) (w 0x642544c541080e 0x18542ea4a8b8b2a 0xdfc1ae8433151b 0x1582547c5070af6)) (q (w 0x179c0c88a918b22 0x183c5484a938bde 0x111c13b82bb0322 0xd9c54985d50bae) (w 0x1cdc37a84be9523 0xffc41885a50266 0x10cc23c87dd14a2 0x20e441e87fb0826))))))) (q (q (q (q (q (q (w 0x176c14f8a8a8deb 0x211c30f86f50baa 0xd742aa85571086 0x14ec29e81a91522) (w 0x141c41e87fb0a6a 0x17ac1b346f58b06 0x2a3c23b83790baa 0xf041df805f0dea)) (q (w 0x20f42c0857b0756 0xa1a02fc00d0a0e 0x17542ed81e50bde 0x343fd850700be) (w 0x11f424f879a80bf 0x25c237ac0d101b2 0x1a40c8497193da 0x17642b985ef00c6))) (q (q (w 0x24bc15a45ef8bb6 0x27f42f78261125f 0x1bc03b877712e2 0x2784417883d0ff6) (w 0x17c1c087dd0dea 0xfba2f7c4ed105e 0x5524b8c4fb1366 0x16344214a8b9262)) (q (w 0x2782548c53f151f 0x9644194a9380ee 0x2a5e2c88190952b 0x2a663078a390532) (w 0x14f430682cd0569 0x1c1c34e87170a4a 0x20bc54dc4670dce 0x3743cd4a9d84c2)))) (q (q (q (w 0x20dc1b88a9d094e 0x13f454c847f093a 0x1fec2f385d50bb2 0x2a7641f882f107a) (w 0x13da54fc61f151d 0x3a423386e30e02 0x1f74267837113d6 0x17bc27584cd106e)) (q (w 0x20fc54e8847153e 0x2a3a2f7c82f00be 0x11fc48746e38c4a 0x29e653c81548e03) (w 0x179c24e8a990bb1 0x2a761ff85a4951f 0x1cd42c688430a7e 0x19762c1865d0ec2))) (q (q (w 0x2a3c4238aa182aa 0x20f43fd87dd0dea 0x37454d4aa3907e 0x2a6423f84a70f36) (w 0x1fec2f385d904c2 0x2a6e417883f107a 0x3a44c5c98b02a9 0x27ac08d87dd154b)) (q (w 0x2a442924aa7906e 0x2a6c5534a918e2e 0x20bc551883706e2 0x1742c084fd0236) (w 0x17c41f83810bde 0x20dc1b88a9a9547 0x2a8c54f8847151e 0x17bc02e858109fa))))) (q (q (q (q (w 0x20f43fd805f107e 0x179c5338a8e80bf 0x1ef403380628bdf 0x55c26a877700de) (w 0x19742b98a6114f6 0x114441885d50266 0x20f43fd847d14a2 0x294627588390fba)) (q (w 0x29420f2c1e51489 0x554068847d08fe 0x19743ee88310266 0xe04275883903ca) (w 0x17bc423805f107e 0x17520f2c7fb107a 0x2a3e2838a518bd6 0x1bfc54dc3fd09f5))) (q (q (w 0x134c362876106b2 0x187453086af0ebe 0x35c06980050c6e 0x11f423f849f0f36) (w 0x20ec3fc883501a2 0x13ac41c87dd0872 0x2a8e2f585d8953f 0x46c3ee8a9f1541)) (q (w 0x17bc423838103ca 0x20fc022883d0ff6 0xffc42141e5951e 0x1d8437f858d09f6) (w 0x13b254fc61d0ebe 0x13742664aa18962 0x2a9e0f28aa11072 0x129c3cd8a7f0fb9)))) (q (q (q (w 0x1fec2f385d91532 0x20fc1b8811b107a 0x6d40ce4aa9951e 0x1c1c38b852b0a4a) (w 0x1b7c21284630dce 0x18dc37e86af0cee 0x39c07080050c6a 0x12c44c587f9106a)) (q (w 0x46c02287dd09da 0x16f44f5883706e2 0x160427e82ab0872 0x2aa4547883f00ba) (w 0x17c0f28837154e 0x15c4528405f8dc6 0x1b9a02fc05f03cb 0x119c2b8c61d0ed2))) (q (q (w 0x3744c5c3710ed3 0x20fc23f84a70f36 0x176441b85071532 0x20f42f385ef0baa) (w 0x15cc1894aa78ff6 0x20c408d89430bb6 0x1bd432e88f502aa 0x13ac3ee83811072)) (q (w 0x23d22b9c83f00be 0x27ac54f46f59262 0x1d8e3b1861c9553 0x2a9c42385731551) (w 0x250c0fe81e68ae7 0x2a8a553c5db0b02 0x1b8c2b9882f0506 0x17c0098aa70a0e)))))) (q (q (q (q (q (w 0x1ef202fc1e50ff6 0x2a8e26a8573864a 0x13343ee811b14fd 0x20dc1b88aa11072) (w 0x2a64253844f0f36 0x1fec2f385ef0bb2 0x44a2f7c83f107a 0x1dda54cc79b01a2)) (q (w 0x82403b840f0136 0x6440ab85910406 0x20c413b81330cba 0xdc0188a430596) (w 0x2a7c23f847d0056 0xd8441e87fb14aa 0x20e43ee805f000e 0x2a5c421420989d6))) (q (q (w 0x2a8c13d84f907fe 0x452207c83d0ff6 0x103c1438951019a 0x13f454887070e0a) (w 0xac2f585d50bb2 0x1e6c07a847d06d2 0x82454f847f0932 0x243fd84eb1072)) (q (w 0x1b141ac402b80be 0x1e6a066c3f900bf 0xac55442098226 0x79441f85ef108e) (w 0x1602015ca8f0dc6 0x3dc3cd41e589fa 0x17be38386e6881f 0x1daa32ec0e90ed1)))) (q (q (q (w 0x187418686c58c82 0x1a7e35c869e8dc7 0x16a2373ca731065 0xcc0d54a5587fe) (w 0x1b8a547c2c5058e 0x164c1b34a918266 0xae41e802b152f 0x1e6a54fc97509f1)) (q (w 0x112c51c4aa185e6 0x20f42c98367088e 0x28942314aa78056 0x18941ff83710b4a) (w 0x1ce438184fa944b 0x2aa62d287378e6e 0x109c41b89eb1449 0x211c29f859306ce))) (q (q (w 0x160c41e8843154e 0x163441f802b0826 0x2a9e0748154944b 0x1d2248fc91f0c39) (w 0xd642f086c30dfa 0x17fc3028405052e 0x1cd43a78a890b4a 0x1492544c53f0c4a)) (q (w 0x2ec1634aab8a7e 0x17a413b85d6955b 0x111c2248a68955f 0x29a62c985e506ce) (w 0xaa550caa1105d 0x29a63fd883d14d2 0x2a5a35fc6bf06b1 0xdc1bf4ab1907a))))) (q (q (q (q (w 0x1584559c5350a6e 0xac41e8ab1084e 0xae5348a250a0e 0x182a512c5610a69) (w 0x16340154a698aa6 0x2ac62f285d48057 0x186a55ac90d09e5 0xeac2be4ab78bca)) (q (w 0x4cc1864ab9837e 0x2af623f8a609577 0x179455b8a39099e 0x176255fc83d0056) (w 0x2afa560c5e904ee 0x12f255fc8430c4a 0x26742794ac38266 0x1b0c1ac499d88ce))) (q (q (w 0x2b1627e85d48d87 0x19461ac86510cf1 0x281233cc4cf0c35 0x13cc4828ac7899e) (w 0x2b2630f86ff0e9e 0x123c565c1f50b11 0x2b242d285ab092a 0x187c41d88350e6a)) (q (w 0x1d442ff4ac98a7e 0x1d7c30f861c8ea3 0x210c1ff8ac90ec2 0x211c2b1883f078e) (w 0xac41e8367157e 0x14ac0da85508ebf 0x27b40c84abf8a4a 0x2adc2ec83d90536)))) (q (q (q (w 0x26cc27c4ac98bca 0x2b22566c07707e2 0xd9c0158ac98ff6 0x15cc4184acf907a) (w 0x19942b9c1330246 0x211c31087dd00ee 0x107420a83ac95a3 0xfbc23185450046)) (q (w 0x1b4437085250a56 0x1bfc38387610e2e 0x1884279899d0e0a 0x2b443bb46d186e2) (w 0xac5678a2d0816 0x1b863af883d06ce 0xd623b0c83d1591 0x26d427d46db8db6))) (q (q (w 0x18841b8877700ee 0x1f741fb840b090e 0x211c2758a2d106e 0x1d7c37088390ec2) (w 0x20fc015883d06ce 0x1d7e19e88328dc3 0x2ada37bc7070ded 0x1b1430e476189ba)) (q (w 0x1d863b088388d8b 0x12f419d88f10de1 0x20c41d588330252 0xb3419189ed065a) (w 0xa6c30787bd0322 0x2adc267844f09ca 0x1764015883d0ff6 0x20ca378c6e10bce)))))))) (q (q (q (q (q (q (q (w 0xa6c0c88629065a 0x179c2ec883d0ff6 0x23c607482b48bcf 0xac2f386f10ec1) (w 0x245c42145e78dc2 0x32c22c46f1907e 0x2b2626e861a8ec3 0x15ec2bc80610785)) (q (w 0x1b163628308959f 0x2b4641f8aab1085 0x20cc4fe82e5081d 0x20d433c86d0881f) (w 0x2982368c83b0ff2 0x188430d8ad3899e 0xac2f3884713d6 0x11f256ac6e10bd6))) (q (q (w 0x2b440aa836901a2 0x1c1c35c87170cce 0x113c27c87050e12 0xffc30d8573099e) (w 0x13e2333c6211086 0x186c2678705921a 0x20f43338a2d07ee 0x17ac3ee88470c42)) (q (w 0x13ac41c8acf09fa 0x1b841b085e715aa 0x298c25d45e78056 0xdc447246678c3a) (w 0xc3c0fc81e68dc3 0x27ac29e85fe94c7 0x298a568c8471566 0x1fec4d785db00c2)))) (q (q (q (w 0x179c01585070af2 0x1fee2a985b28bcf 0x55a4b7c96f0c39 0xda41f94a6380ee) (w 0xb1c01982c495ab 0x2b66178860e95af 0x14224e9c0b313a5 0x5d4146450982ee)) (q (w 0x6a60b881a8851b 0x14322fbc51f0bed 0x5d4145450d82ee 0x79e0b981e68517) (w 0x7a20f5c17303d5 0x5c40d641e982e6 0xa260ba8288835b 0x167a143c175050d))) (q (q (w 0x146c2ad459f8a3a 0x2b6e28d855c8ab7 0x157a2b0c51b0ac1 0x5d44a8455f8a36) (w 0x288e19b8a2292a3 0x18b2507c51f141d 0x5ac0e8462d82e6 0x241630f890483a3)) (q (w 0x17822a6c5130a99 0x18a427d45e18a2e 0xdde1a2837695bb 0x74a1dcc3470771) (w 0x144c2a741d382d6 0x154628985508a9f 0x9c22f1c5170bc5 0x5b4137427182da))))) (q (q (q (q (w 0x6760b4819c84df 0x10922c5c5150b15 0xd2421144258692 0x73e0b581ce8847) (w 0x140a0cfc169033d 0x5bc280450382de 0x14160b785048a03 0x8ca49bc625126d)) (q (w 0x5d44f942338c3e 0xb9e41582e693e7 0xeb2535c62514d5 0x18a44c143ad868e) (w 0x1d761a4875c9307 0x2502481c6211205 0x18d400249418c46 0x18de31b80048c6b))) (q (q (w 0x12317c62f0009 0x18cc00246318c62 0x18ce3348184800b 0x612334c66d0309) (w 0x19c40c2466d8cde 0x19be35e8358830b 0xe521acc6c106b1 0x1dac30e43958d96)) (q (w 0x18763b3861c8ce3 0x192a1cac7530729 0x1c1c32c464b8e72 0x193e35c864e8cb3) (w 0x1c2a32dc6b90cb5 0x1d6432946b98eb2 0x19ee3ac867a8ca7 0x18ba35ec75b0e89)))) (q (q (q (w 0x1d6c337462f8eb6 0x191e3a686468cdf 0x19a2318c74d0c61 0x1d3435f46698e9a) (w 0x19d639986748d7f 0x19b2002c7330009 0x1ccc1ac466d8e66 0x18d637e863486b3)) (q (w 0x1a02360c6fd0d85 0x1abc31b46818d5e 0x5c60b880128c6f 0x4a0c4c1890025) (w 0x5cc009417782ee 0x5d60ba801282e7 0x4a0c3c1870025 0x206400946af9016))) (q (q (w 0x1b2e3ed80128d87 0x4a37ec81d0025 0x209400947079052 0x1cce3dd80128e17) (w 0x4a39cc82d0025 0x1dd400947459042 0x2e00581908027 0x642007c00f0321)) (q (w 0xd2c28140118022 0x14061a585008323 0x642281c34b0a09 0x144428041918a22) (w 0x140e28885028a03 0x2542282c5190a19 0x2c0ba450d857a 0xf8c2db474d801e)))))) (q (q (q (q (q (w 0xc4c0fc81e88ea7 0x1d6632186b083d3 0x1a4a3adc6b70679 0x64c16446938c6a) (w 0x1dae2cb8a2c8ecf 0x176a3bac44914a5 0x73a3ddc5d70896 0x268c33f862b026a)) (q (w 0xdac0f883d30d82 0x12e425f804b06e6 0xfc41f785690ade 0x24b436a8a110dee) (w 0x1fe441a883b0c3a 0x81c2cf41cf8762 0x39c07086368b3f 0xdac35d467f82b2))) (q (q (w 0x13f42b447db86e6 0x206605d84329017 0xcfa40ec0c10865 0x297418548218eb2) (w 0xcfc47d8604904b 0x16dc2d982270a7a 0x20b631b86de9053 0x3c008800b0cd5)) (q (w 0x98420985d894a7 0x2b7e18082c694bb 0xb12570c12314ad 0x2462571c60d0a5e) (w 0xdf4335491984c2 0x2b9621083ac8cd7 0xcea573c4bb097a 0xbdc5294ae98d6e)))) (q (q (q (w 0x1d6419d4aeb907a 0x2bbe2c1857895db 0xb3420782e50411 0x160c2d242099066) (w 0xbc0b8440f8c36 0xfc402484be95e3 0x1c7e360871e95e7 0x2b3a57ac6370e41)) (q (w 0x7fc12e4af78b1a 0xa84529425d8686 0x17c4307861b0b2a 0x167c30d4af9907a) (w 0x2a865538aa095f7 0x16d257ec5f10c35 0xa9c2fb4aff8b22 0xac2cf45f78c36))) (q (q (w 0x20f41b385eb0cf2 0xffc4228ab50b3f 0x12c3ae4b019086 0x15bc47283f106e6) (w 0x1fe441d83b1039e 0x1b5c3b18a1907fe 0x141c56841cf925a 0x1c340c881cf1082)) (q (w 0x13cc2a484d10d82 0x24b447c896b0bfe 0x20d441d88370eca 0x14841ff8845108e) (w 0x2b463638376839f 0xfc42a480210cde 0x23e436b85ff11ca 0x2c0e1ff8765125a))))) (q (q (q (q (w 0x210c41a883b09a2 0x211c3788521078e 0x2c1641c83b108b6 0x1b7c1bb83510845) (w 0x12405786370d92 0x239425c84bd0042 0x29ac37f89b112e6 0x20d41d88b0509e6)) (q (w 0x2c0442183ff0ff2 0x211c37885211072 0xefc335435188b6 0x141c2178579144a) (w 0xd44420802b0bce 0x211c41e86f1039e 0x2c041e38843108a 0x1bc1f841cf9072))) (q (q (w 0x89c51183b1013a 0xcbc2d488411066 0x160c1f3859307be 0x13cc26a86790f7a) (w 0x190c36b896b0e6a 0xd4642183ff125a 0xf9e25e85730fb9 0xd42335c3d90af1)) (q (w 0x20e458081cf0bba 0x29ae113833c839f 0x2c0619788330b6a 0x165c41c84d50f7a) (w 0x2c1633886b714c2 0x1b040c8836f08c5 0x17540c286b90826 0x71427e82df0c66)))) (q (q (q (w 0xcbc2b685691066 0x2a8c3de85831062 0x20ec26984d50cf2 0x64642287f9106a) (w 0x1c7428485210a99 0xfe4209866f0baa 0x64427984b9071e 0x2c141b384390bd6)) (q (w 0x25ac2ff853d037a 0x261c47c89b71432 0x1d943b1892d1216 0x20ec41e88410762) (w 0x16844228839106a 0xccc0f3857a8323 0x19e43de85cd1546 0xeac532438f89aa))) (q (q (w 0x28b41fb86d0960b 0x13f428385cd107e 0x179c0158847107a 0xefc1c78b048da3) (w 0x104c3688acf0af2 0x211c0c8802b0bce 0x64641b88451072 0xc2423181350fb5)) (q (w 0x1eec2ea82610826 0x15a41b381cd09fa 0x160c2cb88310ada 0x134c22286791546) (w 0x1fe441a883b107a 0x162a09ac3b10bba 0x15bc0f8c56903e2 0x1afc27e872f0fb7))))))) (q (q (q (q (q (q (w 0x10541fe83f90baa 0x4d425c84f30826 0x261c4db8a1912d6 0x1d943b1892d0c82) (w 0x20d441d83b10ce2 0x2b3a09ac5dd0b42 0xac3688a090cd6 0x6442ee81351082)) (q (w 0x4d64228839106e 0x13543de85971601 0x17542c1880a8323 0xd9c2f584270cf2) (w 0x29420c8c83d0322 0x165c2b4836709fa 0x104c1fb85b30b06 0x14f40c884b909e6))) (q (q (w 0x26dc50c896b0bfe 0x1d8c49686b711f2 0xec441e86710eca 0x1b4641e8a528323) (w 0x294e33c85ed0666 0x2c0626a87bd0b2e 0x1e6c39582e515d1 0x13f406585691066)) (q (w 0x175422c8583065e 0xd9c2f584270cf2 0x133c26a87bd1602 0x260c419472b907a) (w 0x89c0ff86d10652 0x165c30d83dd0b6e 0x1bfc4b983e6960f 0x7fc3684b0989e6)))) (q (q (q (w 0x2c241fb85b71617 0x1b6e36d84229613 0x13cc05783fd07f2 0x1bdc4b584b9097a) (w 0x2c362c185690e52 0x15e20c8c1911089 0x19e41c785cd077e 0x28b41ee8a08871f)) (q (w 0x15e21dfc5070b9a 0xd9c1c783bf160a 0xac2f38413084e 0x211c41e81911082) (w 0xec43954191908a 0xe3e2678a091082 0x2c1a1dfc3b10971 0x2c22395c847071e))) (q (q (w 0x13f41d88b0d0536 0x179c2ea85d91082 0x1cac1b38439084e 0x116c0c885dd071e) (w 0x20ec41e81cf026a 0x211441c8847106a 0x98416389fc8323 0x242c2e4832f059a)) (q (w 0x11940688741140a 0x73e41b8765130e 0x13c1c7c0a70c6d 0x1cae1d8856d097e) (w 0x2a41d68af30c6d 0x160c39585010b96 0x17c3de870d039e 0x134c26884d50d82))))) (q (q (q (q (w 0xdc41b58373099e 0x25ac231846509e6 0x1d044db8a190dae 0x1d943b1892d130e) (w 0x20d441d884307fe 0x73e41b841b0ff2 0xdcc269872b00bd 0x118c23284b906d6)) (q (w 0x1d8c4c389b71432 0x210421c83b10eca 0x160c2cb858d06ce 0x1fe441a883b107a) (w 0xb9454c846493fb 0x1d944858987059a 0x1ef422b832f1066 0x135433c85f7140a))) (q (q (w 0x106c4fe85bd099e 0xec453249fd908e 0x12e41f484f294cb 0x261c4db896b08c6) (w 0x2a663b28763125a 0x20dc20d81cf13fa 0x841bb49fd908e 0xffc1f888e506ef)) (q (w 0x20c40f7830a95e7 0x20ec2ef8aa3030a 0x12cc2e24b058ff2 0xec425b8501160a) (w 0x1b04363870d15e6 0x14fc2a585490cde 0x20d441d85a50b52 0x19041ff84d109a6)))) (q (q (q (w 0x1b5c3b287410ce2 0x2c163218735125a 0x115c485832f0411 0x281633c85f7140a) (w 0x211c2de8b050b06 0x13543de84cf08b6 0x2c3604086ba9613 0xfbc1fa83fd0096)) (q (w 0x17fc29e853506d2 0x15cc25f84210b7e 0x15b427f883f0fba 0x20d441d85830ad2) (w 0x158c28283b10ff2 0x16f4502456d8b7a 0x13543de84cf108e 0x16342b688408b7f))) (q (q (w 0x286436b85bf0adb 0x1d8c49688f9136e 0x134426988470eca 0x16fe4fe8b091086) (w 0x29824fec3ff1569 0x13fc2b445bf8b7e 0x160c2c688410762 0x20e42df8190940b)) (q (w 0x82419d88328323 0x19e42fb8457065e 0x13543de84cf108e 0xfbc27f83768413) (w 0x21041d8856907e2 0x160c58288430b1a 0x1adc50c86d70412 0x16f43388763125a)))))) (q (q (q (q (q (w 0x13bc33786c7108e 0x27ac41a883b09a6 0x211c2478487092a 0x1394273836688af) (w 0x2ad61ff84f88b7f 0xf9a584c92d12d6 0x2c3e2c688410762 0x1d7e11382590ebd)) (q (w 0xfdc20085b70eee 0x104c5324b1189f2 0x210c5878b109627 0x26dc33886b71612) (w 0x115c496896b0ec6 0x15cc25e4b0f9072 0x1f742b487290dee 0x17ac21385d509fa))) (q (q (w 0x165c42083670762 0x15ce41e85830056 0x24b435b896b1621 0x210c2b987298ce2) (w 0x21144f588391612 0x148c2d24573961e 0x1cd42b48af311ca 0x24b43218a190dae)) (q (w 0x21041d885238ec6 0x121c24a85830056 0x13bc422884314a6 0x19bc36384d50f7a) (w 0x123c41a883b09a6 0x109c3b04b15892a 0x2c041b347618bd6 0x13543de8b150ec2)))) (q (q (q (w 0x2c3c4228573099e 0x6444f584990f36 0x64641c8847107a 0x15ce421847f13f9) (w 0x11fc582845b039d 0x17da0e7c843108e 0x73c2c1867908a2 0x2c0a0e7c4cf0b7a)) (q (w 0x190c1a88a890bba 0xec442188351076 0x211c2c1802b1082 0x26ba1a8c84508b6) (w 0x12dc420830b037e 0x19c458186410762 0x134426988351076 0x20c42ee86f10a42))) (q (q (w 0x116c1a88aa30cf2 0x21142cf83610956 0x15cc26984d1039e 0x73e23f88471086) (w 0x15a21a8c44f1491 0xec43b18a19158a 0x15ce12b86d08957 0x15b22cfcabd0321)) (q (w 0x1b5c37b88f91432 0x15b649687650ec6 0x16f42b683510bed 0x15a22b6c47f108e) (w 0x1e6c27e82e50e46 0x4d441e88ff0baa 0x17ac223832f1066 0x165c42083670762))))) (q (q (q (q (w 0x211c41e85830056 0x294c422847f1072 0x13543de856d108a 0x167c26784d309a2) (w 0x4d641c8191039e 0xdda0c8c305097d 0x19bc1f883ef0d8e 0x18020e7c49509de)) (q (w 0xc162a585ab036e 0x242c20d84b3039d 0x14042ef82df0b8a 0x8f4360870d030a) (w 0x16a429f854b0a92 0x24b436b83ff0b4a 0x187431e87650e82 0x4d22a4c4d109a6))) (q (q (w 0x238c4a0456d8962 0x1e6c0af815d1066 0x13ec26a84990f7a 0x25ac22b859f89f2) (w 0x211c1ff8643125a 0x20ca22bc47f1612 0x17dc2c18549065e 0x167c2b6835d0b7a)) (q (w 0xffc321892d12d6 0x2c2426a87bd099e 0x20ec41a87f9108e 0x177c0d781848a93) (w 0x13fc48285270b56 0x148c57985870a7e 0x1d9447c871307fe 0xe3a0d7c61d0c7a)))) (q (q (q (w 0x106c23284bf0092 0x23941f88021035e 0x1b1c22b85490762 0x134433786c100be) (w 0x15b41c28b0909a6 0x17bc37b896b0b3e 0xffc49686430dae 0x211c3fc88351076)) (q (w 0x210c2c68b10835f 0xe3e42086710d6e 0x2a2c0ab801d15cd 0x5743de87dd0246) (w 0x20ec27c84010eee 0x155429a44578ff2 0x13fc3ed452386f2 0x210c09a8523107e))) (q (q (w 0x158c28287631432 0x20431b45498b7a 0xec425885488adb 0x1c141fc86bf0e5e) (w 0x12643cd8457071e 0x20ec4f58495091e 0x1bdc4cf81af106a 0xe3e423892d12d6)) (q (w 0x298222bc53d0e49 0xec40e7438f871e 0x20ec2c68a051082 0x121c26884d3106a) (w 0x1f7403b8938839f 0x2a8c0ae88310eee 0x11fc26a87bd0412 0x211c24c879b13d6))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c35b8a19039e 0x24b43388763133e 0x210c1c788470b7a 0x1b9c3cd41cf835e) (w 0x10043bb815d02c2 0x148c09a84fb07ee 0x16345028505107e 0x24b44b585bd0962)) (q (w 0xd742fb4209908e 0x10043bb815d026a 0x29cc54a413589f6 0xfdc20087770b6e) (w 0x4d609a879b09f6 0x25ac2de84b10412 0x2102104c847125a 0x20d42c1858d0e56))) (q (q (w 0xdac02f81350ff2 0x106c232846306e6 0x23e450c8209106e 0x17bc37b896b0d6e) (w 0x24b433887650ec6 0x16f425888351076 0x134426984cf108e 0x210c1c784d50f7a)) (q (w 0x210a09ac1cf035e 0x1b7421141af9612 0x12f41ac87dd025a 0x1d8c38289b707f2) (w 0x20d441d83b114ca 0x73c2c68840839f 0x73e24a8487091e 0x8261cd83970b65)))) (q (q (q (w 0x4d40d781cf0e51 0xe842da4135908e 0xcfc41941af8b6e 0xfba0e7c22704b2) (w 0x29821bbc3f106ee 0x1241fa4135826a 0x8c1d6862b097a 0x1c3428184670a56)) (q (w 0x13cc1fc86c11346 0x1c4c4db86d712d6 0x1d943b1892d130e 0xdc454c8415083a) (w 0x741fa438f907e 0x15e21d6c37308ce 0xcc436844158a0e 0x135420ec7bd0666))) (q (q (w 0x178209ac1350847 0x175214bc605052e 0x17fa2a4c5eb084e 0xfdc5234297852e) (w 0x118c25988e48b0f 0x1b1e2f685d68b3f 0x1f41fa46e784ee 0xfe402f8637076a)) (q (w 0x1f7407384fb07fa 0x20d441d858d1082 0xac40ce46f18ff2 0x14a430281b3002e) (w 0xff42a2839507e6 0x20d441d867506b2 0x1bc200bc8f90e26 0x10f4496896b0dae))))) (q (q (q (q (w 0x261c23184670156 0xfba1cac3710eca 0x10422a2c3cf0796 0x15ce2d985b50ae6) (w 0x14f42fb835d06c2 0x186c2ee82a70bfe 0x7431b4675908e 0x1bc61f983ef009a)) (q (w 0x109433ac5bd0ce9 0xe542a280170dba 0x118c233843d0156 0x24b44c388f90dae) (w 0x4d442383710eca 0x5e4f58837099e 0x5ec0de85e11215 0x1c743a482970a9a))) (q (q (w 0x1d9447c866f0d82 0xfa4405853482f7 0xd9c231855506d2 0x20f40bd8439087a) (w 0x20fc2d088351076 0x1d8c50c8765130e 0xc1c2e0856a837b 0xcf4171824503de)) (q (w 0xc7c19488311066 0x14f42ff86050da2 0x19bc347875f0b72 0x1ddc2d088351076) (w 0x15541b48534872b 0x10e421e836708c6 0x6f42de8505072a 0x16642c685971082)))) (q (q (q (w 0x190435b883f107a 0x1d9447c89870ce2 0xfdc2c187631432 0x119c0558424837b) (w 0x10040de439588c6 0x20dc42383fd07f2 0x1b7a0dec01713d6 0x119c05584250de2)) (q (w 0x6f448743e988c6 0xff436041bd93d6 0xff41b583e88a9b 0x168441d817a8b83) (w 0x261c49686d70b82 0x5ee41a87f90eca 0x25ac0bd83cf09f5 0x4d44238675125a))) (q (q (w 0x5c4f58837099e 0x5e0de876511f2 0x5e00b84d70839 0x136a0bdc1ff0b69) (w 0x243a0dec6bf0df6 0x5c421841d87fe 0xeec2bc401793d6 0xc9c00744db8b1e)) (q (w 0xfbc02683b88b83 0x13ac00b467587e6 0x2b2a00bc1351072 0x1a3e2d285ab07a6) (w 0xf2c2b446bf8a7e 0x5c53046dd87a6 0x1bee4b684f6802f 0x79a38ecae90e11)))))) (q (q (q (q (q (w 0x13ac4f5472383f2 0x5e00b81351072 0xfc209ac07d0c6d 0xe6c29b47298756) (w 0x28844ab472b8a76 0x1d7e03e86ba8e5f 0x141c20a83d9159d 0xa2e14d828a8ec3)) (q (w 0x255c42147bd8626 0x1a640aa47db87fe 0xe7c1d289569017 0x17b413d85d6873f) (w 0x14f429a883e908f 0x169427e836906e2 0xfee1fd86dd0a8a 0x1b761e1800d0865))) (q (q (w 0x118a471c37108c5 0x2c406749eb8826 0xcea058c1170232 0x6fc1834119859a) (w 0x288612c8342940b 0x19a6334867d03a1 0x15ec2f981f90da1 0x268a33ec58d1412)) (q (w 0x255a523c6750d9a 0xfdc1ff88430ab2 0x153e38f854e9493 0x186a529c0370351) (w 0x294c29a4a898b2e 0xa641464a538a6e 0x16ea54ac2cb0592 0x184430982cd039e)))) (q (q (q (w 0x210c3bb85590c16 0xfdc1ff840108fe 0x5c26784f914c2 0x19c435b892d12d6) (w 0x107c0708468839f 0x2b2e2ac8366958b 0x105c1fe83f90ebd 0x2b1423183ef07ea)) (q (w 0xd9a3afc371075a 0x20c2573c4a1093a 0x2bac417831704d2 0xe645594ae985e2) (w 0x129c1b34af38a6a 0xbec1a14b018952 0x120403e8b0c9607 0xdc4562875f07ea))) (q (q (w 0x23a23afc3f907fa 0x2c2a474c44f07ba 0x28242a985b50be6 0xa843684b058b1a) (w 0x117456e88329617 0x13f42e385c515d2 0x182c30885350bba 0xfbc1b383690aae)) (q (w 0x20dc41e83ab0776 0x17cc368445d89d6 0x1a3c29e860b15d3 0x13e427d8441090a) (w 0x1a3e4f688351076 0x25ac275883708ba 0x24b43a086d50c7a 0x158c42287650c3a))))) (q (q (q (q (w 0x2c1442183ff15f2 0x11fc20e445d802e 0x2c14586c84315f3 0x1a3a22ec01708ba) (w 0x13ac41b86e10756 0x187431e86d50ac6 0x210c1ff892d12d6 0x2be400b88390cfa)) (q (w 0x20fc285867d1086 0x117641c801708ba 0xcfc36882551065 0x19f616681af044e) (w 0x11740e7c1cf132d 0x153a22ec839107a 0x19f4559454f8376 0x17cc368859909d6))) (q (q (w 0x1a3e2a98a690c22 0x17bc36b875f07dd 0x295c550475f86e2 0x1d7c1d584cd0236) (w 0x182c2ee85c50826 0xdc4292853d0c22 0x267c3fc88351076 0x2a86275883694af)) (q (w 0x1c4c496801714ae 0x20fc27f87650e82 0x1ac400b868f14af 0x384378468f8c86) (w 0xc8c4188a7d08c2 0x6f402f85f30da2 0x20ec2c185850c36 0x2c3e22087f9106a)))) (q (q (q (w 0x16942d483fb0a9d 0x20ec41b8485161e 0x267c39a85f9106a 0x1d8c50c892d0dae) (w 0x13e422080170a42 0x1a3c42183ff09f6 0x211441c87dd0a0a 0x117442086430dfe)) (q (w 0x211452b883909d6 0x20e422e88410fba 0x154c2758af287f7 0x14f4303840e8a9f) (w 0x17cc176860c881f 0x5c2a78b0c8b53 0x67431a86768a9f 0x119c1da81b50046))) (q (q (w 0x14942958ac50cba 0x20d441d83710ebe 0x6762f784ff0ff2 0x2a82347c43d00bd) (w 0x24b43b28713033a 0xfec23f854f107e 0x14143ee8839108a 0x20f40e7845d1082)) (q (w 0xeec542419d9072 0x20431b86ce839f 0x2b141f9867500fa 0x1d042e243fb86e2) (w 0xeac577445d8eca 0x112c298847c8a9f 0x3dc308860f0592 0xbb4307475f85e6))))))) (q (q (q (q (q (q (w 0x2a16209847c94af 0x15cc27c896d0cf9 0x18442f983f707ba 0x154c53485b3099e) (w 0x15ce00b858d160a 0x15cc42184231611 0x108c0ce4573833a 0x2a8629e89568cfb)) (q (w 0x16dc50481f715d1 0x2b3c2bd83d707b2 0x210a574c58d0af2 0x1bfc33e8ae9156a) (w 0x5c2b9850b0c86 0x18fa2b9c19d0962 0x108431b463f87ee 0x17c4188191039a))) (q (q (w 0x20ec26984d11546 0x6462b787f9106a 0xec449686f707cd 0x6742b983e79082) (w 0x106457245738cfa 0x210c21189fc8833 0x11fc0ce867d8aa6 0x15ca551c0170ae6)) (q (w 0x23a45824ae595f2 0x20f4572884312ae 0x2b965518573002e 0x16e23edc3f70fb5) (w 0x11c429a4ae987ee 0x2a8c572850515e6 0x19e427b4aa38ae6 0x11fc41e8ae70b26)))) (q (q (q (w 0x15cc30386430dfe 0x106c4714679802e 0xdb40c884f695cb 0xec427f852506ea) (w 0x1bfc29e86791082 0x1d0438986f70c86 0x20dc3b18a190eca 0x20fc49685ef15ca)) (q (w 0x21140ce847f1546 0x1f6c27d46798ae6 0x15cc23f86430dfe 0x2af42b946798cf2) (w 0xdd41b681908ae7 0x6423edc4ff0762 0xfd429583fd003e 0x13fc2b987db07de))) (q (q (w 0x286433c88410762 0x1b5c37b87130e82 0x20fc49687650ec6 0x7e422819d1546) (w 0xe64579846d0bcd 0x295a0c8c8fd0a0e 0x95c3bb419d8bd2 0x11b61fb84010b6e)) (q (w 0x2ada2b9c4310bb5 0x19e62ab802b0ec2 0xac3bbc997156d 0x3640aa402b907a) (w 0xffc39b840e8fb7 0x103e23f85531086 0xe3a39bc2f30c1d 0x158c2f38191070a))))) (q (q (q (q (w 0x16f43fc88351076 0x11fc54c8413003e 0xdc44f585d4871f 0x2ada41dc83f0a12) (w 0x20f4573859315a6 0x27ae00f801708fe 0x1b9427e87150a49 0xdc406084630bae)) (q (w 0x20fc20984470866 0x14f41d286790bce 0x179e41b85e508fe 0xe3c36b85ef0b3d) (w 0x20fc1b8847f125a 0x5c25885e70322 0x167e4f58837003e 0x167c2678a091085))) (q (q (w 0x5c2f285e7071e 0x12c44f58837003e 0x1b3c1aa8674871f 0x26c44c686f107d2) (w 0x13cc4ce86ff01aa 0x2adc2ca8b0a81ab 0x20fc1b880d5099e 0x29243cd860d0322)) (q (w 0x20e401584a9074a 0x158c4f58837071e 0x11fc2de87f9106a 0xae00f80170bca) (w 0x35600b847f0cf9 0x11fc4fe8b071085 0x108c00f80170bca 0x64600b883d15ce)))) (q (q (q (w 0xfdc42187250955 0x299427989fd0826 0x7c00b85e508fe 0xac42086430dfe) (w 0x20dc41d842301aa 0x11fc49685ef0322 0xac00f80170bca 0x103c585860c81ab)) (q (w 0x2af42678ab7040e 0x64600b801f0bca 0x1754209857108c5 0x64441f850906e2) (w 0x35441c84eb106e 0x7c23f85e50056 0xc94274402b802e 0x11b458540d5956e))) (q (q (w 0x165c55b41918b1a 0xd56214899706ce 0x17541aa83e71071 0x243427c81910a12) (w 0x2c2442185530ab2 0x1794307860b107a 0x64600b801f0056 0x133c55b82071615)) (q (w 0xac2f2860f0322 0x175a00bc017003e 0x183200fc5d5103a 0x7f40f3402b8bba) (w 0xe3e2a981aa8323 0x17142e582930bc5 0xf9e2f883668527 0xfa62c882570b6d)))))) (q (q (q (q (q (w 0x103e30882f314a5 0x108e4cb8afd06cd 0x11b60ab811f0cfd 0x12ae19683290da1) (w 0x18e22b8c35d09d1 0x562120c23d0482 0xfdc550459f81d2 0x19d61ec8a288bcf)) (q (w 0x19e649686f70979 0x16341cf835106cd 0xa16142831286a3 0x181233ec3d91461) (w 0x1a4413746cf922a 0x1a462a9840e84df 0x1d22392c5570c15 0x111c21b479b8d82))) (q (q (w 0x14d41d28a248ff3 0x1d463a884fa903b 0x20e61b085970bed 0x16aa41dc2df0c71) (w 0x102449b873b8e76 0x20f620d84648813 0xb1241fc9770615 0x17cc307484184c2)) (q (w 0x18a425588329087 0x1b442f9860c8957 0x182a48ac25515d6 0xc2a49bc61b11d2) (w 0x18d43a4499d8c82 0x186c30385b293d7 0x12ac00b4a298b2e 0x12ae09484ba802f)))) (q (q (q (w 0x28c626a83250f7d 0x110c14a80a50189 0x12ec0db81f3020a 0xcec19e814f029a) (w 0x1bfc35b865b12e6 0xb9442f40a58e12 0x41638484f8818b 0x88a0a6c1e10625)) (q (w 0x6fc1104295849a 0x4ac09786368887 0x8a411786328cb7 0xf461e8858a9493) (w 0x295e114822f0309 0x1ffa54cc29b0625 0x2a8642a8011001e 0x2a82551c24f043d))) (q (q (w 0x111c2ea4aa18016 0x21c111445188a2 0x2b96125822095a7 0x18b6111862d0449) (w 0x2062575c2510445 0xf6c1e14447888e 0xfc240cc5810af6 0x1e6c14b49b39366)) (q (w 0x1e6e42a8aa0852f 0x9a550c6291259 0x15ca013c0a1074e 0x175a577c7ff1286) (w 0x16da57cc27b0bd2 0xbd43cd4afd83fe 0x2c1e0918156960b 0x2c2e34581930429))))) (q (q (q (q (w 0x1042586c24b13b9 0x2e40ba4b0f87ae 0x175414f82869623 0x77c3de4b158bb6) (w 0x2c660d182c8962f 0x2c6e0b981710449 0x14ea58ec1fd0b69 0x26ac1844b1f8352)) (q (w 0x1a9635283069357 0x6462c081910af1 0x1722590c9e51199 0x9a41594b238e7e) (w 0x2c9e1068306964b 0x14ea594c29b0519 0x186a595c02f0062 0x64c4204b2d8c0e))) (q (q (w 0x2cbe2a985369083 0x6aa538c3f714e1 0x13fc45945318a62 0x2cce2f28a869663) (w 0xa1a59ac5590b65 0xf6414d857f061e 0x15fa59bc5930c36 0x131630d84c5061e)) (q (w 0x2544263830f0b01 0x2b9c1d2801f0c1a 0x17540608b3706ce 0x15fe22885e50bae) (w 0x147414384c501a9 0x2cdc228857f031e 0x17942eb85d50182 0x146c191874c81ab)))) (q (q (q (w 0x183c30589510532 0x175c2ea80c101aa 0xf6c2c040d58bca 0x20c3b843db8af6) (w 0xdc41f944c580f2 0x2cde20185aa8aff 0x2aa631283ff1551 0x13ea59cc08313c1)) (q (w 0x26ce31283ff1366 0x1f4a59dc0e908c9 0x2cf643887f30242 0x16442bd4b3f9552) (w 0x2d0e1ff83f09683 0x19c254ec6251539 0x20c3f14a1d943a 0x1e3c1268886968b))) (q (q (w 0x3c0058706968f 0x2c4014b499192 0x87a5a5c86b001e 0x3c005817302e2) (w 0x2d3e3f6800e969b 0x1b2a5a8c7ed0015 0x2bc25a7cb51169e 0x15e110821f00ae)) (q (w 0x2d32578c0111695 0x445a74b4b8022 0x444034b4d8fda 0x7540ef800b169f) (w 0x3c5a74b5190fe 0xb2a5a7c87f0016 0x21ea5a9c1a101e6 0x100427c4b558762)))))))) (q (q (q (q (q (q (q (w 0x2d660fc831296af 0xaee14c82bb05fd 0x21e25adc72b06fd 0x149a5aec88106e2) (w 0x81c30d4b5f8e22 0x8940ec862c96c3 0x1474274861a96c7 0x2d9628f836306ca)) (q (w 0x15ea5b3c5991619 0x2dae0ec8b698b2a 0x1e9a5b6c1710595 0xb2a5b7c8b90932) (w 0x13543e04b718532 0x2dd62c685b496e7 0xfc25bbc3b107dd 0x6841654b798762))) (q (q (w 0x2df617b800a96f7 0x26404f83e100d9 0x2dfe0f0881887c3 0x2aca5c0c1e10b01) (w 0x88a5c1c35f0a36 0x1b2a5c2cb2b034a 0x88a5c3c087010a 0x2e26588802d0066)) (q (w 0x2d025c5c2c9058a 0x442858b4183b2 0x15725c6c28304ea 0x1576306860f074a) (w 0xe4e1c9801b0075 0x20825c7c5f10c1d 0x7e410f4b918c52 0x7f4101821e9727)))) (q (q (q (w 0x2e5e12b8b4c972b 0x16d25ccc2a71411 0x7fc0d74b9b8aa6 0x27b43f84b9d8b32) (w 0x2c3c31486830392 0x8d426283230fc2 0x2e7419687e30ee2 0x24b436b83f0973f)) (q (w 0x2c43ca4ba18762 0x1f9c01784890082 0x1fa42758a15043e 0xcec27c82cd09aa) (w 0x243c35b896b08fe 0x18a41b08671125a 0x2e7c3ee841102ce 0x7fc0fc83f70316))) (q (q (w 0xcb43f183330f6e 0x29453040b1973a 0x1f6426a812909f2 0x1f9a052c6290fd6) (w 0x14f43a8848709d6 0x186c2ee87f70b6a 0x2943f4842309ba 0x2c420583670c52)) (q (w 0xcb43f087b70fc6 0x2e74191833303fe 0x2962cc87ed07ee 0x1832058c62915d9) (w 0x18a453044dd8542 0x2e7618f8b4c8ea3 0x2e7e2f982a10c1d 0xdbc4884ba3969a))))) (q (q (q (q (w 0xcec29281c505c2 0x286435887150ad6 0x190c30e8a61079e 0x1f8c314890f0ec6) (w 0x10e4228832913a2 0x2c041b387e70f2a 0x186c2c1859715ce 0x1fac3f287d90fda)) (q (w 0x1564147853d08fe 0x181c50487f10a12 0x1f8a1b7c5530fde 0xdbc26783290ea2) (w 0x11fc5ce87e1169a 0x17cc26e436f9746 0xdbe1b78b4d09bb 0x12f24e8c3b10fd1))) (q (q (w 0x10341b34ba38762 0x2e9e0e4856a974b 0x2d325d4c6d511c9 0x2eb613e8bab83f2) (w 0x15842db81ff1699 0xd841eb801f0bda 0xdf455985750786 0x1845d686cb06f6)) (q (w 0x10a45284baf8a0e 0x2ebc1dd8a5186ce 0x1fb45d686cb06f6 0x10ca5d6c0610a0e) (w 0x1b2a5d7c37f0012 0x2eba1bec37d085e 0x1b2a5d7c3670776 0xd6c1bd8acf0862)))) (q (q (q (w 0x176c3dd837d175e 0x1fb42ba8061175a 0xf04365437d8a0e 0xdec54686dd0862) (w 0xf6c2bd835d06f2 0x29442bac50706fa 0x141c3f6837d07b6 0x1c2a4837e8dbb)) (q (w 0x15d41b386dd0786 0x141c3f6837d07b6 0x2a5c283854886fb 0xdfe1be84150fda) (w 0xdfc559858d0ac1 0xdfe1be84150a0e 0x78c5a686e714a5 0xdf42c0841503fa))) (q (q (w 0x15d6283837f0736 0x176c05e86130999 0x2d3236ec4310baa 0x160420a81fd0bda) (w 0x1b2c36e801f0a0e 0xd741bc837b0aea 0x141c1be841506fe 0x16540fc89ae86f7)) (q (w 0x3542eb8277169a 0xdec1bec5070bca 0x2c7c3738b4c86f7 0x141c00381e303ba) (w 0x6940f341dd86f6 0x175c060827b0d96 0x14ec0c585ed0baa 0x2eac0ee837b0a0e)))))) (q (q (q (q (q (w 0x9ee05285b683bb 0x18e4249874b0bc1 0x8cc3028601045a 0x51c31e874f0b4e) (w 0x1e5416d82b30d36 0x82c58f8033022a 0x14ec0c987eb0fb2 0x1dc2019c7df0c3e)) (q (w 0x169411384030136 0x15432187350b4e 0x1f740d286cb1402 0x9dc14c829d0066) (w 0xa3c2f685d704c2 0x2d3430f83a1074e 0x1fdc3f98561103a 0x1fb41be858d0b2a))) (q (q (w 0x23f429d853d0b7a 0x15ec2c1858106f6 0x2d32019c50703ba 0x15ec13e80558b2a) (w 0xce019850703ba 0xcc2eb85ed00a9 0xce28381dd0af6 0x2d3202ac6110fed)) (q (w 0x241c27a409b84a6 0x51e24484d515c2 0x77631482d51041 0x8b627f89130c39) (w 0x2c82119c1290cf1 0x12243da437b890e 0x12643d2437d890e 0xe86244887886ff)))) (q (q (q (w 0xa7c2e880c10519 0xdf41bf88aa882b 0xdfe14f82c486fb 0xa32249c059043d) (w 0x13d616482c50172 0x25222bac4870fcd 0x124c11145a783c6 0x178612a8b4c8927)) (q (w 0xce3f780330fe9 0x2df400780110e89 0x1e6a33cc2f71182 0xd84256425384a6) (w 0x11bc22346dd86b6 0x11be1778b04888f 0x2b220d9c1b30725 0x443a643938bd6))) (q (q (w 0x1eee0c68b668e9b 0x2dea47ec1d915c9 0x189455a490781f6 0x2526314833a9227) (w 0x157236dc3490db5 0x187c48b455d93ca 0x27f631289fc922f 0x1d7a182c61f0609)) (q (w 0x188c414449d893a 0x20a63118a728ebf 0x2c5a528c18d1619 0x93c48a4a73801a) (w 0x1afe30f86be922b 0xdc4200807907e5 0x2a5e4358af0951b 0x20c63f08a831061))))) (q (q (q (q (w 0x216a55ac1a11529 0xf7c2084ac98b1a 0x10462dc85b507bf 0x1b42570c4ff0a4d) (w 0x16dc28d82071696 0x10043b74af18b72 0x124c0fe81ea960b 0xba45a54b0d843e)) (q (w 0x2d9e1b88528962f 0x2dee03781930445 0x2b3a5bec3d70785 0x2eb61b18bab8a3a) (w 0xba43684baf8a32 0xa3400481aa9763 0x146c28e85b49767 0x2ede0d189dc976b))) (q (q (w 0x15725dcc5e50c19 0x68c2ae4bbb8bca 0x2d3c0eb8186977b 0xb225dfc2770506) (w 0x1cac2b04bc1977a 0xcb440745618a6e 0x2f161948b4c9787 0x15ec2bc806103cd)) (q (w 0x2f262e7861a978f 0x2f2e306829f058d 0x9dc2f48bbd0589 0x2f360088b1a977b) (w 0x2c00780110e71 0x2d6c29d4bcf919a 0x2f461d884be96b7 0x9ea5e9c3b10add)))) (q (q (q (w 0x104c061427b8b32 0xc5c18a8b4a97ab 0x2f6607b82c697af 0x16d25edc5990b6d) (w 0x2f7e29e8bdd8b32 0x2c5a393c7270add 0x440bb4b178a32 0x2f8628c800b001e)) (q (w 0x5c25f1c2730e99 0x14fc3004be58022 0x10b621685d497cf 0x2fa608f811d0c6d) (w 0x11a25f5c0d70c6d 0x9441104bed8bde 0xc4c1908be297df 0x2fce043822497e3))) (q (q (w 0x2d325facbe3058d 0x6841124bf78646 0x2fee07c82c697f3 0x15a5fec1a30589) (w 0x9a415a4057827e 0xbf412a8bdc97ff 0x14e415182bf17c2 0x11ec3088a690a6a)) (q (w 0x2f825eec55308e6 0xbb45f04c018542 0x24b436b83f49807 0x3c0088798980b) (w 0x1e663d5800b0f56 0x44007800b0e89 0x2c0b947ab9182 0x4843e44c078022))))))) (q (q (q (q (q (q (w 0x302e0ab89391813 0x1a162b486850429 0xaa606c55314a5 0x1d0429385c70a7a) (w 0x1a9c27f81970e2a 0x303418386fd0d52 0x9a4155820b0392 0xac55186d08057)) (q (w 0xc6c54b8a030f56 0x1d344d68b4902e6 0x3c005817117c2 0xcb42fc8b210022) (w 0xb143cd402b8652 0x4400581710056 0x17e4590800f0e9a 0x1f42015c329065a))) (q (q (w 0xc1c18481c90242 0x2a8e605865f12f2 0x3022607c40b06cd 0x286c1594c098266) (w 0x9a450dc197174e 0xb3418d8a9715e2 0x16bc178879b0b06 0x154c37e84ff0b5a)) (q (w 0x3c008800b0e0e 0x2f8428e874d135a 0xbdc2c685990f56 0x245410f45ad8056) (w 0x2c0b981710da2 0x14742cc8011001e 0x24562d6802b05ee 0x286e13484ff1435)))) (q (q (q (w 0x1bf450d831b152d 0x16b448a820b14a6 0x2c3d589ad0e0e 0x2f84007874d0022) (w 0x160c2c685990f36 0xbc417b82cd0a3a 0x10fc38f45ad8056 0xe2c0dd8551079a)) (q (w 0x14ac2b785cb0b8e 0x72450d82110a4e 0x284438a898509fe 0xacc34b873f0d36) (w 0x19e20ddc19704d2 0x2a5c34bc1bb1406 0x1bf44d68b490636 0x5d40b986c30d5e))) (q (q (w 0x1e6c16685f90b42 0xac17b8be105e2 0x26b434b8b488d37 0x1684181895103ce) (w 0xbc43cd82cd0bf2 0x82c01582f717c2 0x79c18d886a83cf 0x2c2878891117a)) (q (w 0x79e01582f70d36 0x6ec33c834116e9 0x2a5c4a889ad1692 0x146c44888bd0636) (w 0x16840f3800f0a1e 0xbc43cd82cd0bf2 0x79e01582f717c2 0x6ec274842d1191))))) (q (q (q (q (w 0xd045ba87ab0c36 0xb342fc85a1065e 0xd8c5f082f10f36 0x12b445e88910a1e) (w 0xd7c28d860b06ca 0x147c18d8a9705f6 0xbdc2d681e70022 0xbc41058c0d0056)) (q (w 0x6ee01582f717c2 0x1b441278bb51695 0xae01582f70376 0x200a0ddc1ad0925) (w 0x3643d241e78926 0x18242da436581d2 0xae196802a885b 0x29822d6c6210e09))) (q (q (w 0x19e63cf86210932 0x88234bc621121d 0x1a6e003802f03d6 0x1b0e09481330f6d) (w 0x2192368c1230f81 0x1c7e3cf87e101b6 0xd943ce80db109d 0x200e5bc885886cb)) (q (w 0x245610989331271 0x1bf2009c00f0025 0x22f400780110016 0x294e0088b489437) (w 0x2352578c0751229 0x2bc25bcc85f032e 0x20c1fa4af18392 0xada609c3711823)))) (q (q (q (w 0x76c5b44c1581d2 0x305e0ff821e96d3 0xae260cc2370679 0x5ca60dc0a704ce) (w 0x270260ec0f101ea 0x20c4ed4c1f8be6 0x3086041815893b7 0x308e28f851b0c15)) (q (w 0x24ec42c8197119d 0xb5c4104c25842a 0x30a614085d8984f 0x12f2615c18b0601) (w 0x68c5ca4c2d907e 0x4cc03a8156972b 0x30c635b8948985f 0x13e2619c2e51291))) (q (q (w 0x125402f84050d7e 0x125436046bf891e 0x169434b8585091e 0x203a2d2c61d0c7a) (w 0xf042c04c358492 0x2a6e24a8a9a986f 0x30e60d380f30591 0x18e261dc5bd09e9)) (q (w 0x203a16cc2d905a2 0xc8c0074c3d863e 0x16261e98588987f 0x2762620c1e30441) (w 0x28442b549d9810a 0x31165958b5a9887 0x18aa623c2d900bd 0x154c3064c49825e)))))) (q (q (q (w 0x26764ce86709897 0x2a2a626c24b101d 0xae2157c6c5055e 0x1bc2214c4f8326) (w 0x88a221c1570616 0x19042214c5180de 0x64c10e4c539242 0x56a10ec2b900de)) (q (w 0x3156185897b92f6 0x203a62bc0e50c55 0x2bb262cc3310666 0x123c02f4c5b859a) (w 0x317e31489ca98bb 0x317a379c6f314e9 0x318e43c8c61844e 0x1ac447586a30885))) (q (q (w 0x314e62986708887 0x265a632c6270242 0x16544074c67835e 0x31ae01781ac98d3) (w 0x163450483dd0b6d 0x154c30785091602 0x264c5dc85e5135a 0xcea636c8a1059a)) (q (w 0x1f1c0908c6d0886 0x110e43c862910ca 0x21e42218c65114d 0x1f9c62c88650f8e) (w 0xffc2d6444398c6 0xb54058887898cb 0x110c42788790f4a 0x887))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,68915413320599808318160912),(11,1425454),(15,9003105606939157643476),(19,70427603630808318149271692),(21,16712081601),(25,129200267509790),(41,6494024117452704669832),(42,1044953873154768926),(43,8080516174183870578843),(47,15052993570294320398402),(77,869293696008462366),(82,132505178316830),(88,532536),(98,9150404751430072582169),(102,15052993570294655942722),(106,1121529913650462902),(130,237503102287952),(140,175934276632641),(154,123615100178952993743429638),(162,119859250954395),(163,3357699278565265350681),(166,1058448728716075162),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(189,132506990739629),(194,14905419600110310195234),(195,95117554827398),(196,99515601338502),(200,8670987639222433071242),(206,1121529912375042229),(207,10847144907794660253702),(212,100067236438150),(213,126455515504774),(214,126456052375686),(215,132506990485680),(217,1188999232510689289),(221,8486322025807343607942),(222,247616118703174372530829410332),(231,129207784661197),(232,10994736874783114616842),(233,10994736881380184383498),(238,35737819283481),(242,129206173646947),(243,56221544654215406439940154),(244,8633918497494601515146),(245,1053944578930204810),(248,901329760518984575619112189995),(260,132506990485703),(270,767576023550124882096065527823),(278,4722884455657577693222),(281,4722780864068108902429),(288,123616834470152191827386402),(297,7121262966551994310710),(302,8855306451275415290000),(311,14757656497436332810258),(312,11289920815357093109778),(317,132502963724318),(322,1094477525197996179),(323,837769598330101906),(324,1089973376620331187),(325,133053122240658),(326,1089973376486105234),(329,112443752355270242096283730),(330,869290946491195534),(331,511805949951477851509452113648690531991618),(343,4722632226587432706074),(349,1116998273120755879),(364,123617129618052973334986786),(371,614054529363309102598229131288),(386,113652604392412726822567977),(424,1085496718115152076),(426,75264598474123358187970760),(428,14794739153262386675778),(434,963870386016215063),(439,136905372303390),(443,100957333674372041076719688),(445,125906430140503),(446,136353804386393),(447,1103483076057931942),(455,9187564044322335940742),(457,133606502260949),(458,846853145309220565352855535686),(463,132506923507913),(464,963875879346765849),(470,12619077197077225750535),(473,127007620407462),(476,12175328519691929477130),(479,1558304301117038674),(488,1639371844329545772),(493,129207784546474),(495,130306155282576),(496,435806883542358030672054009992),(499,1121531012692148424),(500,1085496716772614289),(509,3813882065300745560858799776979027927192846367),(516,4722875446808048697361),(519,75264192600716640590872729),(520,1085495066968326288),(522,134704335896755),(524,284756435538809090376894529542),(526,8590860376),(529,9187541523578440220872),(530,12470512453668838203410),(534,9187582063123052830896),(545,601703543708431690164484825174),(547,119861331779735),(552,133605831155925),(555,132505110683753),(558,576524531696156754),(566,1012721393541574235948121825294),(567,869296444452053046),(585,96768768655499),(590,9187518998433074962585),(597,12765561280206010277917),(610,9664061455),(621,1085496717980950733),(622,16712007861),(634,8929061902373466046630),(640,194620672491619),(641,194621209395299),(642,16242262243),(644,15705358563),(645,16242229475),(646,837771247530205330),(657,1085494518957662409),(664,1049448126262599814),(674,183624683593798),(676,133605831139541),(678,14942313105852398665794),(679,129207783759947),(680,13282196226605859799080),(685,136355549880550),(686,1121530463741853880),(687,136355080093896),(688,1117024664487215270),(694,123615100178952993743429642),(696,995415378108162204),(697,1094498968963268755),(698,117655865073694),(703,1504258906229702670),(707,1085497268138287153),(708,269902968788200383292715319340),(709,1639371844329504812),(719,1288077325875011598),(722,8214692838703159068494543284994114),(723,1062978716488294539),(724,136904768413877),(726,8120926288),(735,125359158263965),(736,1026926829456564363),(752,1085473625149415454),(753,1675405039931916340),(755,132506922590289),(759,3514711),(763,1117025764334338260),(782,3473536),(789,14351864145614343323654),(790,8633913992245169733770),(791,14499438098204019736582),(792,14647012050793696149510),(793,14315123789751604543522),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,3481969),(799,235859270959196),(800,3547451),(801,3383424),(803,3252489),(805,3481873),(806,3514641),(807,3547409),(808,10884029409635961733186),(809,3186967),(812,3514653),(813,123615100291544634567647238),(814,4722762847470307696671),(818,70370824765454),(819,576511335945879578),(820,2150183021712667094620374800023562),(821,1062978719844114637),(822,14794739135668052885538),(823,14499591248083033849922),(824,3539072),(825,136905506881720),(826,1026942225639629000),(828,837753101695549498),(829,3186987),(830,1026942225236975816),(831,1012721393541574235948121702410),(832,3350827),(833,4722659243236857823246),(834,267427390867211961919565250574),(835,576487143736918030),(837,3547439),(839,123314123368387317909225538),(840,75264524642109967362801817),(841,11326598117525976858630),(842,1876188),(843,8120893520),(844,157788509274192),(845,70729023428980979902242951),(847,3547447),(848,1121496924475826326),(849,3383611),(850,166579971440682),(854,13208332681418425950255),(855,80273610948675),(859,3547457),(860,3187043),(861,2028448957264014187361744988487686),(862,3219829),(863,555401974442502808212001465974608200671298),(864,14942313105852063088706),(865,85768014356507),(866,70372704010266),(867,133605830860978),(869,80273610948638),(870,3187019),(871,576527279736946744),(872,6862891406993494630427),(874,3481935),(875,3514703),(877,282280555275775397087943393298),(878,119311374590104),(880,1504264404861640778),(881,576493191252230170),(883,133605830877365),(888,1012735900393173226457181380626),(889,10588913034053053308957),(890,576510784042164246),(891,3514715),(893,176480206946392),(894,1035908187906162790),(896,14563672144),(898,8590688336),(899,1089951383434608754),(901,1080944184179867760),(904,3383655),(905,3449191),(906,3481959),(910,194072392769592),(911,963872585039691799),(913,102266259726474),(914,1121530463137759433),(915,1562807901146923050),(916,183632065593358),(917,127008761258150),(919,108207753244613107694452806),(921,702641815480746012),(923,1121530462130856089),(924,1116972981198831736),(925,13023977838920633810992),(927,3416435),(928,3449203),(930,1053922586415644778),(934,125356406628524),(936,6174736449),(937,1085489020191482032),(940,2629760),(941,238052857880624),(942,2028466291749516060052333485178886),(943,72846488431799447537066040),(944,8966180598543021744346),(945,3408000),(946,3440768),(947,101167351906343),(948,576509136654090262),(949,74962293182703809416765640),(954,133605831188693),(955,9187573053174482428104),(972,98967590469656),(973,100067639132214),(981,128654941454442),(989,1117025214175502509),(990,8929066404872709161106),(1005,1288059732078313497),(1020,1089990971155439762),(1021,1121528814205984976),(1023,819735405792378934),(1025,100953939833753197487767566),(1027,864771402066083904),(1029,4722780858017908998166),(1031,117659825176662),(1033,981864992377716826),(1036,1058470171877130378),(1038,74962256293719262833090758),(1040,70373106712624),(1042,265735469839630350),(1044,931027632500442595834974445593),(1046,12507189738243388162054),(1048,837765196792938522),(1052,1117025764669882573),(1053,1012671525831125987456742391842),(1054,12618090910408166268950),(1055,190769227186202),(1056,101167351095335),(1057,136903694680245),(1059,133605830910133),(1137,1540287703315832914),(1138,183626025746502),(1139,196819561537603),(1140,125359158403281),(1141,3383583),(1142,2629919),(1143,8486186887577791701081),(1144,11437373169657520209951),(1145,1117024659184681049),(1146,1288079525166702614),(1147,10552654622728702066710),(1148,3449209),(1149,3088705),(1150,1085496714558021774),(1151,1026940026482163865),(1152,3383599),(1153,4464621029225822355481),(1154,13872496542763753201752),(1155,968374537145409671),(1156,194065882857486),(1157,576527280542253112),(1158,2891904),(1159,8590655568),(1160,2028448957264014187371642338213922),(1161,23623245916),(1162,27505239328232134907518990),(1163,544999334170386520),(1164,100615380738099),(1165,1026940026280878283),(1166,3023183),(1167,3022976),(1168,3547423),(1169,576510784042164238),(1170,1058448728514674830),(1171,828762948495417479),(1172,11806492730053185962031),(1173,1080983767806247005),(1174,3506304),(1175,576491542320398358),(1176,2351232),(1177,2482463),(1178,108205613165563492789141574),(1179,9187577556774378307793),(1180,1288079525166702606),(1181,11142315338119512449038),(1182,91280762353385084899541006),(1183,911162559004888571988586995760),(1184,15200662114419358572592),(1185,1094477525801844870),(1186,11437526296992653131814),(1187,109962371203209),(1188,21475369016),(1189,1085496714558021771),(1190,166578092195854),(1191,1288059732078305294),(1192,837771247731761298),(1193,176475576090650),(1194,4722659249284775821354),(1195,132506923630800),(1196,1044962122311065775),(1197,9187564043226314105007),(1198,1121523864993988761),(1199,136905506832562),(1200,132506923581642),(1201,4722659243235783917582),(1202,10536615994),(1203,963850593868234838),(1204,10536615966),(1205,3514721),(1206,2892097),(1207,2744448),(1208,576509136184361030),(1209,3383643),(1210,2892123),(1211,2842939),(1212,3416379),(1213,1418650926796947470),(1214,105565599572026),(1215,119859653386330),(1216,1040432131049119914),(1217,50583440990256),(1218,3481903),(1219,3449175),(1220,2810143),(1221,576517383058546710),(1222,3383639),(1223,529896368500471543287483908110),(1224,792729753295634571),(1225,9150548936445525671993),(1226,1040432131183337622),(1227,125359158419656),(1228,136345415245854),(1229,1117010367546597430),(1230,70372703944730),(1231,3514655),(1232,1121530462063755417),(1233,14315123807345938333762),(1234,133606032556210),(1235,16309330098),(1236,1058448728581857446),(1237,2176968032516785356826),(1238,136905506963634),(1239,1094504467595583658),(1240,3383631),(1241,62128313155598),(1242,194069171585038),(1243,3416411),(1244,1094503917571162290),(1245,136905507012824),(1246,2744607),(1247,16644055070),(1248,16644571265),(1249,136351656714294),(1250,8449572604462441349134),(1251,1044962120432017583),(1252,1040432130981970062),(1253,8590467120),(1254,842269348726947979),(1255,9150666030030670061632),(1256,119853948690462),(1257,116560246309013),(1258,136354877939814),(1259,16309330130),(1260,842269899086766219),(1261,216198623187427350),(1262,9150670557827942875312),(1263,1035930179346415643),(1264,70370824732686),(1265,16644964481),(1266,16711983288),(1267,842274297670213779),(1268,132505715417264),(1269,13761568335255637671942),(1270,15772237997),(1271,11806492703664302841873),(1272,4722659249284775821338),(1273,102266796662930),(1274,2028404384168011861222355525255174),(1275,11142315338119445266446),(1276,1116976274834137143),(1277,9150422825756194070571),(1278,7584055384),(1279,129207784136843),(1280,129207784038539),(1281,132506923581610),(1282,172634801659954),(1283,1058448728581857422),(1284,134156593750236),(1285,864757652734271518),(1286,13651108582383788974135),(1287,1117027414004408500),(1288,3481963),(1289,15839494325),(1290,11745468558),(1291,1414193508872806426),(1292,3416427),(1293,126455918198886),(1294,70372704010282),(1295,1085497268072218825),(1296,1085473625417711761),(1297,1080959577744744497),(1298,74962256293719262832951494),(1299,9150449786876590481433),(1300,9187564037178396377293),(1301,1080969475833340048),(1302,74962293209726508034818248),(1303,864793395117564060),(1304,842273192118280246),(1305,864793395050414236),(1306,113643749955257344492765209),(1307,136903694680169),(1308,75264635363109006095352008),(1309,1914089222441615402),(1310,8486326530506415587462),(1311,106115020226720),(1312,16616688732438838669006218255830958086),(1313,1094477526070509718),(1314,1094477526070542490),(1315,55497419007053436558229601451265015874),(1316,117269494144196338226946082),(1317,238048227246106),(1318,8043744272225300602907),(1319,119311374540934),(1320,9150670557827942441133),(1321,1089996466230231154),(1322,1657395039200706608),(1323,122105197422654854925770786),(1324,1094498968359362743),(1325,828762948898046099),(1326,134156726722611),(1327,265739867886141454),(1328,8590688344),(1329,157232243359761),(1330,576519582350270546),(1331,1099011915513651410),(1332,1121530463808970968),(1333,175933739761729),(1334,1121528813870252208),(1335,4722762847470978908182),(1336,132502963167313),(1337,8929066404873044705419),(1338,12765628834750780399645),(1339,3948044635120968810538),(1340,4722762843619399516182),(1341,576509132895633425),(1342,1288061931101593622),(1343,391851652568793113),(1344,13872784779737511657560),(1345,70371898548250),(1346,972895730300797011),(1347,1099011914909311159),(1348,134156593627341),(1349,70370824765462),(1350,1504258906229432337),(1351,1035929081647349934),(1352,4722776342874684735519),(1353,70370824732689),(1354,8929061901822569136274),(1355,102266662387770),(1356,102816485294234),(1357,193522637414473),(1358,202317723697256),(1359,190773858107472),(1360,3506241),(1361,579421830598376856809151651854),(1362,3247018808627060531226),(1363,1288077325875011610),(1364,62129655578712),(1365,13208413754460270772294),(1366,950360688727310483),(1367,1121529913046130869),(1368,136905506963666),(1369,1044962122311319752),(1370,73146875099735434166681735),(1371,136905507045596),(1372,129758143275051),(1373,11584965138294637936671),(1374,14563672156),(1375,7302553858654636807934968194465862),(1376,1121529911972389045),(1377,12765561280205473407007),(1378,12618090908207934595091),(1379,15838650461),(1380,1067482316517802038),(1381,9187564044325960188108),(1382,4722780858020794720273),(1383,1062978719844090060),(1384,14462706768234112671750),(1385,792729752825897095),(1386,183631797157902),(1387,101167352135815),(1388,1121530462130938039),(1389,131957033582792),(1390,193519952724033),(1391,74960485190089013101527190),(1392,13208386729564038815782),(1393,75264635322574957228515506),(1394,1085463729074946190),(1395,1121521666105204940),(1396,132506721845329),(1397,1085463728604979342),(1398,8590467128),(1399,601707171482019217629267410998),(1400,32342123247851515010080785),(1401,1044962122311344342),(1402,13318846477486608433158),(1403,1085496717980942540),(1404,1121529913046163637),(1405,1099010266179010764),(1406,132506990543021),(1407,1085496718383251629),(1408,1121521666105114777),(1409,1121502421899804825),(1410,85771571306524),(1411,1288079523287638030),(1412,8590860380),(1413,1950150451093954574),(1414,8744810635517526139046),(1415,114912589840528),(1416,98416425255046),(1417,950329897300754523),(1418,8966135548799832473746),(1419,68613661539609205741576364),(1420,1040432681274695830),(1421,788210208669253766),(1422,1085495065357689003),(1423,8523413684433464967302),(1424,15369437304),(1425,1878064824006098994),(1426,11437499272096421175334),(1427,11584821018158692687911),(1428,133053390676114),(1429,127008760782983),(1430,1121526065225498841),(1431,1121528813870399654),(1432,8634058074443668545626),(1433,1121529913046163639),(1434,1121528814205796553),(1435,13577380161131920097297),(1436,70371898548246),(1437,12617969311018801094687),(1438,1080966175620202523),(1439,72542412068294092913311771),(1440,1085496717980590253),(1441,183626025746446),(1442,105557411618831),(1443,8929021365024385925136),(1444,1089970077414080626),(1445,1026919682899566764),(1446,12081004574),(1447,105565197271104),(1448,7084391996402578055232),(1449,824256600088977543),(1450,981890279064297536),(1451,193522637176849),(1452,102816283992218),(1453,1040455773099180166),(1454,1035945574924869696),(1455,1860043827621675046),(1456,16376365229),(1457,6862977020473640075402),(1458,15369715868),(1459,1612345848116207654),(1460,129207784399021),(1461,129207784300717),(1462,6752310054184538947718),(1463,1117012564556595289),(1464,833266548525547670),(1465,837755298839748666),(1466,132506923630768),(1467,1504261105521393734),(1468,9150620988537844391975),(1469,96768767614991),(1470,119860794843274),(1471,8670987648018593210506),(1472,1058470170803527855),(1473,127008962789590),(1474,1040455770549117063),(1475,788210208870621214),(1476,806241102067851402),(1477,6789226074625692450954),(1478,596758131813984847204153942163),(1479,136903694917816),(1480,4362534960),(1481,96768768712870),(1482,1067480117562171565),(1483,1085466478122246174),(1484,132506923532469),(1485,1121528814205984944),(1486,12550766622),(1487,16711876789),(1488,576519582283071502),(1489,1558304301117038618),(1490,8892357580805304320145),(1491,13355929156955920621615),(1492,233653804810310),(1493,1058471821681836236),(1494,129207986045146),(1495,15772459226),(1496,7121276478999942758446),(1497,73148498426727470214791335),(1498,16175112368),(1499,614091105974070521880817033383),(1500,136905507012792),(1501,1121529913986039992),(1502,75264598469595566888624303),(1503,601696894284350887331099623488),(1504,75264635363083714307678358),(1505,117660697657430),(1506,12953419806),(1507,8707921672960638042284),(1508,1094504467058622643),(1509,9187523484988258820246),(1510,68915413334124900717248646),(1511,136351522848888),(1512,1558304301049856026),(1513,1630361895557619754),(1514,6567734527056520831059),(1515,1026926830463353007),(1516,968375087236792473),(1517,132505111232685),(1518,9187564043225575653527),(1519,132502963724393),(1520,15235186860),(1521,1026923531660058796),(1522,8412526040113690525830),(1523,113643749955257346237980728),(1524,123615100178952994481725446),(1525,1012654900665982928595003260938),(1526,1932092074401251350),(1527,1085463728873414798),(1528,8412557571358597554330),(1529,788223404419457159),(1530,8412557571909225906326),(1531,12550832158),(1532,824254950485901447),(1533,968375087236792467),(1534,1040432681274720431),(1535,11437499272096421175318),(1536,15235227820),(1537,1121521114201645228),(1538,70373710807054),(1539,1026919682631098506),(1540,981870484633411611),(1541,10552519480646496935950),(1542,9187564043226314096814),(1543,8892357580805304287377),(1544,1504242962169978911),(1545,12322888959833321889823),(1546,11437373169657520111647),(1547,96218878656678),(1548,1441222257086570543),(1549,11437247068317056983059),(1550,968367938397724810),(1551,134703060787329),(1552,157233317142550),(1553,16711983320),(1554,747786514375139103323181146126),(1555,576527277119430704),(1556,1099011913835569335),(1557,1116998273120706712),(1558,3394610777814538207258),(1559,10551947470166701629457),(1560,29058670648),(1561,175929981149209),(1562,7896017208799139078230),(1563,1058470171944239243),(1564,1040432681274515591),(1565,6863017558368784269427),(1566,117660294938710),(1567,125356876398731),(1568,1058442681200525451),(1569,1914089222441812010),(1570,1040455773099180175),(1571,20106601885204116591857456178595725346),(1572,963137300016918435382201303046),(1573,1121530463808970936),(1574,8892294512816187367510),(1575,1396207697397170198),(1576,96768768655375),(1577,6494042114253255860250),(1578,2176904968926251892750),(1579,963137299869344482792256454666),(1580,14362583126),(1581,12416188481),(1582,123314898163166909636870210),(1583,532528),(1584,1450049),(1585,117660630523990),(1586,8121098332),(1587,8892393618399221735600),(1588,1067482318665842774),(1589,126456052375695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31b60df8193043d 0x178a637c4d50955 0x17cc407443f887e 0x31ce580861098e3) (w 0x1b1263ac599101d 0x22a413487e70242 0x1f1c3148c77909e 0x2194221887918b2)) (q (w 0x21e44c989f098f3 0x81c51949f18242 0x1f1c63b89f1156e 0x31e413087e718b2) (w 0x27c643c862910ca 0x98413484431151 0x1aea221c84f10ca 0x394026843b0792))) (q (q (w 0x12ec27b84f901be 0x25ac47a89391586 0xc24355899f0dee 0x22741c281330c52) (w 0x227c44584e30b7e 0x133c3f3880d1142 0x254e09089529467 0x37c07280470c55)) (q (w 0x18cc0908a7d02ae 0x19644cf814f03e6 0xb4c16783090d56 0x227c445833d0676) (w 0x133c43c884f101a 0x1f1c4a986290242 0x1f9c43c884f1466 0x11e432844313e2)))) (q (q (q (w 0x1b120a7c2271041 0x18a458441f384d2 0x91c194880e8887 0x11a32cc047048f) (w 0x18846294953865e 0x254c3e388ab0242 0x19663f388650cb2 0x298a4a9c61f17cd)) (q (w 0x189462949f19262 0x1f1c43287e70242 0x91c01588a7065e 0x1c12023c0470cb2) (w 0x3940ac424789aa 0x4ac097862b00fe 0x2a841578a49133e 0x2bb203fcaed1396))) (q (q (w 0x140a03fc07f059e 0x9410b852b0392 0x1ae432980eb003a 0x2c9413182671492) (w 0x3ae0cb82b3056e 0x149c295838b0aa1 0x99c60d86c484c7 0xd9a133c6710d3e)) (q (w 0xabe2db89e907c6 0x31221c5c2b102b1 0x25ec18646538256 0x25ee06f8c568cb3) (w 0x140e38685030a4d 0x2872279c49509e5 0x18a403f470d8392 0x30cc0758338943b))))) (q (q (q (q (w 0x1adc345869f0e26 0x28ce31486710eca 0x28ca563c58d158d 0x222c4558993143a) (w 0x213c43c880d113e 0x2294130870c943b 0x13f4519c0d5135a 0x1794306853d0a4e)) (q (w 0x213c3b28713032e 0x14f45ba88a69837 0x8542948227046e 0x61431a801d004a) (w 0xae445281c70382 0x22a4134870d060e 0xb3416982cf1836 0x1a2c34f87131292))) (q (q (w 0x1d9413389790d6e 0x227c44587630ce2 0x213c0cb8629101a 0x2c042c9877684cf) (w 0x99c50e4c1b8952 0x21e4023883710ca 0x836106833884cf 0xce643c89930161)) (q (w 0x89c11b8b9b114d 0x7242b582110b06 0x28cc27e8507114a 0x1d8c3388a190d16) (w 0x164c4d742119146 0x1c340df8b01114a 0xab418386730f4a 0x2c44bc82cd05aa)))) (q (q (q (w 0x84442788a10ec6 0x11c41b86291146 0x10fc2e5421190ca 0x1d2c280843f8b8e) (w 0xb3c31986390d72 0x83415946b985a6 0x1a7c18381c10d72 0x19c44bc873f0d6e)) (q (w 0x22a4134870d0ec6 0x2194406889f0422 0x18a40238837109e 0x141c06a40478bf2) (w 0x99c0238338841b 0x4843f3404790f2 0xca45e142118f8e 0xce6113821484cf))) (q (q (w 0xa1a023c267008d 0x16342db46b98182 0x28ce1b287e6943b 0x2b0a157c44f055d) (w 0xbb44074bc38762 0x31260ec857c9867 0x19be33786ed0935 0x314e0fb82030af9)) (q (w 0x16dc2dc859b1595 0x2b2e2058ba48b37 0x124c5c4459b8b36 0x2e260d18b19058a) (w 0x2e965db85a71715 0xcf435a896b16ad 0x2edc10f4b578c52 0x316a62bc24b03b2)))))) (q (q (q (q (q (w 0x133c5ab4c5b8c52 0x94440787811732 0x16345d28c57044e 0x14225abc0471142) (w 0x2e9613b86c717fa 0x203a62bc4931715 0x2e946268b890f76 0x31de11389ca974b)) (q (w 0x5640ab80250ca5 0x8842a3806f0c66 0x6fc0e2822d0a4e 0x160c586856b0326) (w 0x19c4490828f13ba 0x1d9438987631432 0x228c3dd880f09fe 0x2e944548c771712))) (q (q (w 0x222c62d8b57114a 0x219440688a1113e 0x1f9c45580470c52 0x2d822b5c879114e) (w 0x25ac27c8633899e 0x18241fb833b0d6a 0x313463a85b50b6e 0x18a416682ed1866)) (q (w 0x11fc4c14b57808e 0x17cc5cc860f099e 0x108a5d2c227189a 0x19cc44e850b09b6) (w 0x29e4405847f09aa 0x2e3409082c701a2 0x68462c89670f8e 0x169c0d783f71716)))) (q (q (q (w 0x16345d28b89143a 0x11c31488651142 0x64c5864a7996ae 0x1c4c30d8527171b) (w 0x13fc5308765099e 0x14f430788a908fe 0x14242d485f3155e 0x22940238b891146)) (q (w 0x27a41aa8432974b 0x19cc2ea84510506 0x10ce45085e50bae 0x1c4c4078bdf0a4d) (w 0x13d427f87650326 0x14245d284331152 0x22940238b891146 0x2d5c3148a7918c2))) (q (q (w 0x21e42b587e7114e 0x15ae175880e88a3 0x21e253cc0ef12cd 0x1afc20e4b5798b6) (w 0x222c05882df0482 0x1bfc2b1880d113e 0x22ac31486430e6a 0x250235fcc5f1146)) (q (w 0x89c314864307fe 0x11c41b86bf1712 0xffc2d246bf9156 0x227c445823d030a) (w 0xb7c171853f101a 0x228c0588c5f0c52 0x31dc5c4423d9156 0x229411e80470c52))))) (q (q (q (q (w 0x114443c8b570d7e 0x169c1e1423d906e 0x2adc0ff84c307b2 0x16962ca81d90afa) (w 0x169428581a3182d 0x30cc2ca81d90af6 0x76463846bf808e 0x15ea5abc2210aba)) (q (w 0x157410d85f318d2 0x86e5ab8a011716 0x318410d8bbb0a15 0x86e35f80470b42) (w 0x16965de85a5101d 0x1694500c29b09e9 0x1afc10d81a317fa 0x2e4a10dc0470b42))) (q (q (w 0xe9430745a583fe 0x1afe2d485f315b6 0x243c53084050d1d 0x1844132847f0c72) (w 0x150c0f685c708ba 0x203c2ee853d0a82 0x13d40c9855d0a4e 0x1684406889f1116)) (q (w 0x1d8c39f88a9008e 0x219445187650e26 0x2eec45484ff0d7e 0x10162d080471146) (w 0x11fc29e84090f01 0x2ef43398bb9186a 0xb1450082270b42 0x316c20281a31712)))) (q (q (q (w 0x114411e821b114a 0x21e43148047106e 0x8f60ff880e8437 0x2b1c27c44058542) (w 0x1ad447c896b0c02 0xfdc29e833b0d66 0x18a42028a1d16ea 0x24a2202c2cd1156)) (q (w 0xb3420288a70eb2 0x318c4ee44058c52 0x1c8a204c58d1142 0x1b9a228c57900c2) (w 0x2ae425e45418a0e 0x1ac435189730616 0x16fc44e8a4d067a 0x150e26788a1132e))) (q (q (w 0x96c2a1840d143d 0x96e2c68879044e 0x96c50e83f70b59 0x21940c58b99099e) (w 0x86c10588790c52 0x26bc0fc880e84b7 0x14bc27a45438b1a 0x2dd440781f91406)) (q (w 0x102412d8543047a 0x86c20288ab008e 0x64c294423d90f2 0x229c11b8c5e84b7) (w 0x86c43c823d080b 0x155420685b8847b 0xc2c10888648813 0x19c4320886518b2))))))) (q (q (q (q (q (q (w 0x219445281c90c52 0x84610d8879047a 0x183c27c82cd0e39 0x22742f887c709aa) (w 0xd44211836718b2 0x6bc3c083f70816 0x317c1138235143a 0x8f631488a10b1a)) (q (w 0x10cc13082cd12a9 0x102e0238865135a 0x18e41e687310b15 0x28641328ba70ade) (w 0x22a427f87630e1a 0x1684406889f0816 0x8bc11388650392 0x229428489cb0452))) (q (q (w 0x8f631488a3047a 0x272c1138c751735 0x8f402385530b52 0x21e410884050c52) (w 0x247c2d542118436 0x155c25486108437 0x28642b7423d85e6 0x8c32943cd8ec6)) (q (w 0x20c10b815713c2 0x18744c2892d133e 0x102e51b85aa880b 0x10ce14d82a10589) (w 0x24e22a1c7290af9 0xa0c2b9455d8106 0x1a3e16b87be8ae7 0x167a138c69304e1)))) (q (q (q (w 0x3c5b6469380ee 0x1a8e5f180110016 0x39c070811f0c69 0x4da391c15902ae) (w 0x167a09bc6310cae 0x24cc10b46318106 0x64c06881bf02b2 0x195e16282c70626)) (q (w 0xdac54d83fd1369 0x1cc620087788e53 0x1d661a2834908d1 0x64c1078223002d) (w 0x9c23c0c22700de 0x1332056c16d015a 0xdc43564271886a 0x1ab60f08bf2886b))) (q (q (w 0x2e6a41bcb010c1d 0x29ba44ec20703fe 0xdae1b5848507fa 0x24ce0c9804f042d) (w 0x1f8c00b8b4513c1 0x26d631d8c4e92ab 0x1982500c2351395 0x154c42d49b5936a)) (q (w 0xe9c0204a4d90ae 0x10041ff878c94df 0x2b1e23083f29573 0x24b448789e10dae) (w 0xeac0df81e496af 0xdc460982170a56 0x24c458341e5832e 0x113c1d284ac96db))))) (q (q (q (q (w 0x8821d2c60f0c1a 0x2e2e0ea84ad8492 0x3164fc80c50f39 0x27e64fc8a270f41) (w 0x116c1b280dd0f29 0x2e4e06d8c20944f 0x183a5d2c00f180d 0x1d325d3c5f305f2)) (q (w 0x10f40de4bbd8646 0x308c5d3874c97bf 0x1bdc22f84ba97e7 0x30d65f089ac980f) (w 0x3136008800f0285 0x268a343c1970d0d 0x10ec1e4807b12f6 0x248425d84bd160e))) (q (q (w 0x19c453089b7071a 0x135454587630e0a 0xc8c407407b8246 0x3b43178654989f) (w 0x316e12b874c98b3 0x1e2a631c2350eb5 0x2bb2634c78d0b1a 0xbac3514c7185ae)) (q (w 0x24b46038a8a98eb 0x31d41634c0794c2 0x31de4eb88c898eb 0x2ce263cc32502cd) (w 0x23245294c7b81d2 0x31f607489e094a7 0x15ea63fcc7b0f35 0x31fa640cbe1174a)))) (q (q (q (w 0x320e00b831f0646 0x320c642c31f17ed 0x32265f080d4990f 0x2d3a645c45b09d9) (w 0x18a4646c323063e 0xb5c3bc4c87990e 0x18c43fb4c8f8f22 0x267c550463190be)) (q (w 0x46c649c1571923 0x135c236805e992b 0x243c530892107f2 0x32663948c978ce2) (w 0x1bee19d84cf0df5 0x15f252ac23714a9 0x5c41624c9b8782 0x327e005800f193b))) (q (q (w 0x279418f832317c6 0x2212650c2f313ce 0x32846434ca39552 0x34459c86ca9943) (w 0x50418882c715ae 0x195e04186568623 0xdec64c4ca5969a 0x143c40b88910f9a)) (q (w 0x2d343518bcf0106 0x22f264cc31f0646 0xdec4e28b5b06e2 0x2d345f18be10106) (w 0x34407982c108b6 0x329418f83231932 0x5c191831f0622 0x32844e089e7064a)))))) (q (q (q (q (q (w 0x2ce21bdcc871916 0x121c37d48bd81a2 0x1a8c5e78b4f0d2a 0xb3408382eb0646) (w 0x321c65089c106f6 0xffc39d8912820f 0x1f4c09188b486f7 0x244c4b689288d47)) (q (w 0x1cee315872c8df7 0x24a63a68ba50625 0x24844f7838b0429 0xe2e11a86b70d16) (w 0x4124b6c38108f9 0xa4a082c4010716 0x144446388ad0966 0x1bbc37683590d7a))) (q (q (w 0xf2c22083890936 0xfc41f984fb068e 0xe2c36c87090e86 0x22b40de43598802) (w 0x200c52a8ac88d7b 0x1bb62c186d90e7a 0x2e6a377c31f189d 0x1354379473d84ae)) (q (w 0x22d446b808302ae 0x1a8e3e987f30d46 0x1354379c6f3160d 0x2e9462683129007) (w 0x2e9c1918bf3138b 0x1bbc27584a516ca 0xfe462e4a5582ba 0x136426b805e9593)))) (q (q (q (w 0x13e456484f697e7 0x2a6c0728be917e6 0x23ac4b5815902ae 0x20c19d86b10d6a) (w 0x22ac4c987e70f8e 0x227c4068879109e 0x1f1e4e080171116 0x1f0c3f1807b10f5)) (q (w 0x21f440288771096 0x2f3c638879a901b 0x1f7c63887f6909f 0xc7c427880c913f) (w 0x5c27589c10646 0x57452a87c7101b 0x1bba3e3c10718f2 0x2c2c1644107820e))) (q (q (w 0x264e5008770909f 0xc8c52acbe318e9 0x13ac07b8b651593 0x5743e381071617) (w 0x4cc603410798f2 0x3a403a89e08f8f 0x31c62628c7c98bb 0x1314638873116ad)) (q (w 0x5c4c982110c52 0x332638c629020e 0x2fcc27b84f90902 0x8a411782cf0c72) (w 0x1ac437f89630676 0x3a42cf836b11d6 0x218c43487c10106 0x31e642487e11002))))) (q (q (q (q (w 0x1fcc63ec27b06dd 0x272c643c227046e 0x324a650cc7b1917 0x1f7c3df80830242) (w 0x57400b8c791942 0x41c1088c710c52 0x329e4e08c7a994b 0xb7c114863917e5)) (q (w 0xcec19e84f705c6 0x55c47586b10dfe 0x1efc04181210e52 0x2134424885f1336) (w 0x84465388530ffa 0x31c40ae889f1382 0x41c00b8ca51382 0x212c62e87e298e3))) (q (q (w 0x71c5204c5d802e 0x85c1158231194b 0x14e40c989db0572 0x22041b483730aa6) (w 0x261436a8a8d07e6 0x167c33086630c76 0x21dc402887d01d2 0x22143f180790802)) (q (w 0x1df462e89c10c4a 0x21844258211002e 0x2552115c10718e2 0x1f8c425823181d2) (w 0x2d742cc873c951b 0x13c45d383f3169e 0x1cf6312888508fe 0x85c0f781b71949)))) (q (q (q (w 0x64c4ed8c150572 0xdcc5ae85530a72 0x2d1439e8aa506d2 0x2a344e08625110a) (w 0x198c31d89850daa 0x4840748aa70cc2 0x8ac0ae87c30fc6 0x201443b884b10c2)) (q (w 0x84400b8c7110fa 0x344427422b820e 0xbcc39ec9e10ce2 0x1dec11a87e100ea) (w 0x1d608380170456 0x19fc64b848100bd 0x47c1fe83f9133e 0x20044188b57125a))) (q (q (w 0x1f84041886910c6 0x11b4066411f802e 0x11844cf86d707e6 0x20c10a89db0d12) (w 0x21c2066c481090a 0x33411382370b36 0x17c427a8193152e 0x11fc3078673174e)) (q (w 0x200417989e5002e 0x2fca066c86910c6 0x11b456e84f707fa 0xcf233fc99f12d6) (w 0x47c3e0484f8d6a 0x41c108807502ba 0x276e199874c80eb 0x18445d38553151e)))))))) (q (q (q (q (q (q (q (w 0x1b12546c2f313ca 0xf7c5cd4c5d84c2 0x31c6262873c87bf 0x181c5b083310e99) (w 0x42425482c70822 0x31c41138a23151a 0xbcc4f2816709c6 0x181e115801709da)) (q (w 0x31c617980830e79 0x1f42649cb3d1925 0x2874090819313ee 0x3441fb81570592) (w 0x27845ab899f0d16 0x5c649892d0ce2 0x2d843a649f785e6 0x8dc04189f69927))) (q (q (w 0x5744fbcc71044e 0x41c10880170c0e 0x5c64580750456 0xdbc12b827a80eb) (w 0x199609086648c0f 0x1c8a500ca010ef5 0x318c38447239242 0x318e3bd840115ba)) (q (w 0x2fcc27b87230e11 0xcec16f8a570c72 0x1ad419e8229045e 0x318c0ae87c10cfe) (w 0x21a424380830e52 0x84443a880110c6 0x318e2008b568e47 0xb7c0ab86531491)))) (q (q (q (w 0x19c457680e71242 0x1e143c88c979672 0x272c11a877f0ee6 0x1d43918211098a) (w 0xc22652c107002e 0x329e19d82e70522 0x197c47589790d62 0x32a63eb812102ae)) (q (w 0x1f143e587b9192d 0x19c449081570242 0x145c28985fe9957 0x20c6558ca8995b) (w 0x5744e58229045e 0x5c0808723194a 0x8ac15581070422 0x20ec19d472380ea))) (q (q (w 0x29841fe86b117e6 0x121c41dc90f0c86 0x1fdc3ec87e50fd6 0x8bc3b8815d0f6e) (w 0x5c4e58229046a 0x1c8c03a81070422 0x4241c7861080eb 0xbcc16382c515ae)) (q (w 0x1c8e0908a5e8213 0x1df203ac62900e9 0x306c3394a5f98c6 0x57433287c29837) (w 0x84400b8b4514be 0x1f8c083807510c2 0x2e646404a5f80ea 0x24ea631c58d0666))))) (q (q (q (q (w 0x1a960e482610d4a 0x2c0420885971659 0x1a941138a8d0952 0x59c2718c631106) (w 0x2214084886110fe 0x8ac52f89c10c4a 0x41c00b8075168a 0x1c8c3e1441189da)) (q (w 0x5c5a2841102ba 0x424130810710c2 0x270403a8625110a 0x2c3a084c22b14be) (w 0x16342be8a1d035e 0x1d408487e28457 0x4263148a0080eb 0xccc208c74d1869))) (q (q (w 0x17e4314810506b2 0x1bb42a143599846 0x248442c81bf0daa 0x157457889150cc6) (w 0x10045d3835910a2 0xd663148101046a 0x150e3c18c910ab9 0x1314275845b06b2)) (q (w 0xdc2984359894a 0x183c164841508fa 0x3dc1798bd912ba 0xde00b84a506b2) (w 0xf2c1acc48f0d79 0x1c241f88a9b15ba 0x2234082838b0db2 0x100431488b910a2)))) (q (q (q (w 0x6cc3238648820b 0x85427c83d500ca 0x261437f808f011a 0x23ac0e381c10c96) (w 0x157448a8a7b0cc6 0x8d420081050266 0x131427585430c52 0x64c16682c880cb)) (q (w 0x1ac410a89ef011f 0x41633188eb130a 0x13e456e83d506b1 0x19344b5808d1536) (w 0x213c44684010c52 0x6ce11a86291172 0x8d40d981050ab9 0x23c19f41058c52))) (q (q (w 0x4142a1408f842a 0x42401b806501ee 0x5c26284eb0202 0x1d40b38149020e) (w 0x196314833c806f 0xfdc4388a6b1439 0x29d427c891310de 0x23ac4db86b10dfe)) (q (w 0x20c5b98b070cbe 0x41631488670f82 0x4140418c911815 0x1d42758107002e) (w 0x23a01bc03702ba 0x198c47589850d62 0x5c3148992811f 0x2e5c63e4105806e)))))) (q (q (q (q (q (w 0x13542218ba70fe6 0x13ac25287e90f6e 0xb3462e8bd88213 0x42444f81b395da) (w 0x18a4082815d0d86 0x41c01b87e10fd2 0x2d3a01bc07509d6 0x27042528ba70666)) (q (w 0x2d3a082c167125a 0x12945d3810993da 0x220c1d5892d1382 0x1f0c26a8a751586) (w 0x267c4db810502ba 0x2d1443d89390cbe 0x13ac01b88610fc6 0xde083801700ea))) (q (q (w 0x2f8203ac5530c21 0x95c640410585f2 0x102a083c58d143a 0x12f20e0c47f09de) (w 0x1d8c38289b70792 0x240a141c789a6 0x114c4e94235800e 0x3a087c117021e)) (q (w 0x1d344e24359863e 0x102e0798ac88717 0x23ac0ab804f026d 0xcf407380e10d62) (w 0x4de314868312c6 0x114e18e8321179d 0x4e00580110025 0x24a22a1c6291905)))) (q (q (q (w 0x1bba323c31f0646 0xa7c3a645438a86 0xb24014810e8c93 0x191a087c0f315ae) (w 0xbcc4f2864b992a 0x19362a180170106 0x4fc3148311002d 0x55c47586b10232)) (q (w 0x5c04186290236 0x18a445e8c988233 0x19fc35a4311802e 0x22443e684870d07) (w 0x2f3c19d850f102e 0xb3417583230c8e 0x18a432681190622 0xc9427680170106))) (q (q (w 0x9cc62741198a86 0x102c4b343118cae 0xc444508141027e 0xc44191856a8623) (w 0x5c27685430232 0x3c60686fc8233 0xc46005801117c2 0x31fa205c25715fd)) (q (w 0x5c19983310c52 0x2a3a287c1190422 0xbcc4f2823d0e9a 0x137c06581508a87) (w 0x2a3c16081168197 0x17c41b3823d074e 0x279458086110c1e 0x150c1f344df85e6))))) (q (q (q (q (w 0x27945808ba70c1e 0x1d3464f43e785e6 0x4417989e50a87 0x19360ba8c9c8ad7) (w 0x15aa32bc13b0272 0xccc19882f313ca 0x1efa287c50f0ad7 0x20c63c8ca10cca)) (q (w 0x4641088629002e 0x6ac27a46658a1e 0x16640d78b9b0eee 0xcd20d5c9e50316) (w 0x13842cb861b054e 0x6ae17981ab07ce 0x5c63882271446 0x6ac43846a58c52))) (q (q (w 0x19fc4278227046e 0x21a43e08083019a 0x1a94314880110c6 0x43c27689f7002e) (w 0xdc287866505e6 0x4641088629002e 0x18a463d8848819b 0x3a43148b388a1f)) (q (w 0x20c3148c968ccb 0x1ff4426885f18be 0x5c287866510a6 0x27ec46d450f8422) (w 0x4dc341833c8ccb 0x21a43148083090e 0x18d209bc80110c6 0x39c07082c91266)))) (q (q (q (w 0x24840ab815901a2 0x11142ff467f8d16 0xfe42dc86c10a7a 0x1d5c27b8add07ee) (w 0xb7c52b867f0e12 0x20c3948487059a 0x2b7233fc2270c52 0x23e44b5860514e2)) (q (w 0x19fc19d86b30d6a 0x4dc113823710e2 0x218c4348875090e 0x4de25886291002) (w 0xb1c14785990e99 0xfdc16682e70b6e 0x2ce45ab8aed01a2 0x233415586290202))) (q (q (w 0x8bc11482270106 0x317c00b823711be 0xd141a383f485cf 0x984183816b192e) (w 0x1d3c16682c7195a 0x2bb406886d70c82 0x2ce455086710c86 0x317c04184870c52)) (q (w 0x143c276813705ce 0x5c08c8211019a 0x46625b83f0819b 0x20c2528c230c95) (w 0xe0209bc0cd002e 0xb9e1e1847d000e 0x4dc06683251019 0x114e22987d6826f))))))) (q (q (q (q (q (q (w 0x2c2011c02318b1 0x13ac428850f85ae 0x3b632a80ec8c97 0x854098812d0045) (w 0x1ac4475890102ae 0x2c2a011c33d12c6 0x4de0668137064a 0x219c314807f002d)) (q (w 0x13ac4468811115a 0x11f203fc4eb10a2 0x45c20a80290a62 0x25745ec860f0592) (w 0x1fc07b853185e6 0x1fe27588b9094a 0x4c4167897b1491 0x200443188691092))) (q (q (w 0x2bb44cf855d02ae 0x18a45508b391396 0x4dc03f86558106 0x19fe00b8037019a) (w 0x14c607b84a50a61 0x1a0e175827717b1 0x1ac4114822f194d 0x197c475808f12f2)) (q (w 0x21d4099855d0106 0x19fc15580f70a62 0x5c01b810100fe 0x1fe09b80cd0c52) (w 0x23e00b86550c95 0xfd41f983c90771 0x194c09781c9004a 0x29240ab86cd080a)))) (q (q (q (w 0x272c16f899f0dae 0x18a45768b391542 0x22b4408888d0106 0x74a1dcc4eb10ce) (w 0x9410b83f50762 0x292431581930cf6 0x1a2c098812d0592 0x20c416682df0dae)) (q (w 0x2bb459c8aa10ce2 0x21a443188010c52 0x8c00b82290106 0x40440088630106) (w 0x3dc155845b0c52 0x8e00b808f0772 0x8c09986290365 0x1fc04780170772))) (q (q (w 0x2a3a011c0cd026e 0x85a03fc27305d6 0x724386808f9082 0xc1a066c6710d16) (w 0xa41c7408f811e 0x1a4209bc1170592 0xff427941b395e6 0x12f420c84ba83a7)) (q (w 0xbe42f4860e871f 0xf261b8852a8773 0x1f5a202c04b0c69 0x18a444f44198d1e) (w 0x2c008873289e7 0x18a4645464b801e 0x19ee0118c848cab 0x19fe1998331152d))))) (q (q (q (q (w 0x19ee011867b0fc1 0x3c00580110e15 0x204444689108d1f 0x225c48846a5915a) (w 0x1f7235ec8231186 0x2d3232ac0230caa 0x18a441d46cd8662 0x1bb436687b68ddb)) (q (w 0x8a411787f304f6 0x1f6462f8227046e 0x1fdc24387eb0fca 0x84401187dd0caa) (w 0x20da32ac67b0606 0x1bb64f286150b26 0x2c92228c4510af5 0x2542377c269164e))) (q (q (w 0x1c2e2ea85d70182 0x1c8e2ea86b90bad 0x7244ce86cd0d85 0x1ca613d84eb0fd2) (w 0xb5c07586ef0065 0x10ca019c7eb0fb2 0x1f7c5a689dd0a5e 0x16345ba84510066)) (q (w 0x1fdc13d87290fe2 0x89c11b8c870fe6 0x1fb422d83030202 0x19c4320869f0d16) (w 0x18a44e5861d0e2a 0x19ec01187dd0caa 0xce2a981b28047 0x184448d8a050af9)))) (q (q (q (w 0x2d3a075c9370be2 0x6ce5dc82f9113a 0x154c2c6893712ad 0x19ee4b287c28cab) (w 0x102c62983b3161d 0xb3459283110326 0x154c290826901d6 0x3ae2c687fb1736)) (q (w 0xc4629083230621 0x65c0e48b45042d 0x85a205c6710d16 0x2d1460984350ace) (w 0x24b436b81970fc6 0x187438a86710d16 0x221c4238b4e8acf 0x160c2cc856909fe))) (q (q (w 0x89c44283f70b6e 0xec43438b4307e2 0x21e42758b4510f6 0x284449686d70ace) (w 0x20cc20588610c3a 0x2fb434e440b9106 0x9842ea82b90826 0x102a2b3c9ad0bca)) (q (w 0x792205c8810a12 0x1b5c0f2c7e3168a 0x1c54338868b125a 0x1a76440884b0c3a) (w 0x280c1d58b431109 0x12944dd47298b02 0x1ccc5ba89ce8e67 0x13f428585270a7a)))))) (q (q (q (q (q (w 0x89c0df88810e52 0x21e45a28687042e 0x1b5c34587150d3a 0x65c49686710c3a) (w 0x792343c84b1102 0x1b9434586d50e2a 0x1a1c20541e58dd2 0x102e011884b1066)) (q (w 0x10042db82570ef9 0xc8c430468787ee 0x1a2c10b81c90d3b 0x166434383f10db2) (w 0x12941d88ba7169e 0x1d5e5a284ed10f6 0x10d438c89210b3d 0x3a42b3888709fe))) (q (q (w 0x1d5c275887916ba 0x22040cb87e3168a 0x220c31288851382 0x114221ac84b0a12) (w 0x9844d5456796d2 0x27b433e813312be 0x2adc4308559059a 0x142c64687330ce6)) (q (w 0x12945d38b4f0ace 0x1f8c43f84b109da 0x20cc4258881032e 0x26f42cf45678b1a) (w 0x79423384f10afe 0x13ac43c8b5d01d2 0x1f8c5a2856710f6 0x22144e0884b1102)))) (q (q (q (w 0x20cc20584350c4a 0x8c443c41e58046 0x8c6275884b0fc6 0xa40c98339013d) (w 0xa658f853b1656 0xf44396897b02b1 0x15bc2b481c30396 0xda43be802909fa)) (q (w 0xfc41fa83f70802 0x1b5c3458a111686 0x24b4338861d133e 0x212c43b88050762) (w 0x1df20e1c8331106 0xda41fb84010052 0x70c118887a8053 0x2d140f287e3006e))) (q (q (w 0xfc20e1c0231066 0xa641983f50052 0x1cd4014854f1539 0x19c432186d70d16) (w 0x2bcc20741cb925a 0xce620984cc8463 0x21ec275859f10f1 0x102e2c6888487a3)) (q (w 0x64c29b853d0396 0x16042bc81bf042e 0x1b5c41980290756 0xa6338868b125a) (w 0x1f0a0e5c13303e5 0x21f40e5896500f6 0x221c3f18877100a 0x24b44cf87e307a2))))) (q (q (q (q (w 0xa42838833168a 0xdc4198b451096 0xa60e181e50046 0xce01984a50d21) (w 0x3aa03dc5530365 0x171c3a1869f0c82 0x177460684fd04d2 0xc4443040eb8caa)) (q (w 0x141432a8c1f01d6 0x221403d8887181a 0x79401489c10c4a 0xa6011887f1096) (w 0x6640da8af50aa1 0x8b429283b507fa 0xdc4609857f158a 0x187438a86d509fe))) (q (q (w 0x1d5a075c765130e 0x6ce27580f70ece 0x20142d080eb10f2 0x2d143f185f910ee) (w 0x8c419802905e6 0x21e4275887a81d7 0x15fc0e1c3b1036b 0x3ac44283ff1686)) (q (w 0x20cc5a2861d0daa 0x2d1441940eb8046 0x33459988608397 0x79641985091106) (w 0x792188c4a50ce5 0xbcc07588870396 0x8c44188810052 0x79620b86ba81d7)))) (q (q (q (w 0xed41d783fd0332 0x15fc562822d08c6 0x1b541b884871826 0x6663b289870c3a) (w 0x160c430868714a9 0x15bc2b488850392 0x21ec1d88ba11686 0x66443c84eb01ee)) (q (w 0x2d1430e86d51422 0x21f443f84ff0fc6 0x6664198877100a 0x21842ee8a810199) (w 0x118c2098a590baa 0x190c3b2874f130e 0x221c0e5848706e2 0x222401485090332))) (q (q (w 0x2204419888301d6 0x81c34343d18046 0xfc45a18885169e 0x103e1d8861d0daa) (w 0x21e4275868310f6 0x66444381cb07a2 0x220444180eb1112 0x15e2075c0230052)) (q (w 0xeac1ff81998816 0x25bc1b88c1307e6 0xf4601188330fc6 0x1fc4f38b690a85) (w 0x72c1e888790a62 0xa443f803705e6 0x142c01180eb1102 0x2954022819080ff))))))))) (q (q (q (q (q (q (q (q (w 0x221402f85910c6e 0x34407384170af2 0xeac1ff83f907fa 0xfcc562846708c6) (w 0x1d9436a89871826 0x201443e887f0c3a 0x1f8c1b8883310ee 0x22044198487168a)) (q (w 0x646444850b110e 0x72e49686d70e51 0x1d340ed8a9110c1 0xb2c164826105d6) (w 0x72c0df82170326 0x2d1443d86710d16 0x21e427580f70fc6 0x21fc285807f0322))) (q (q (w 0x8c07588330052 0x116c60d84ec80ff 0x21e20c8c2f310fe 0x8c17981910622) (w 0xf040cc41918052 0x3bc4c7880707fe 0x1ca20ccc0d101e6 0x261436a8217037e)) (q (w 0x255c1d181168623 0xd9c442853d073e 0x17742f589050bfe 0x1b9423184130baa) (w 0xb240c983110eaa 0x116c43f81cf0332 0x666243888106e2 0xffc38a872f1109)))) (q (q (q (w 0x119c4c786e507ee 0xe7e440837108b6 0xfdc1ff8a1d1109 0x1b5c10a857f044e) (w 0x14ac38c87170d16 0xe7c06882c90326 0x22041b8819909fa 0x1a1c4424199890e)) (q (w 0x1b5438a857f1556 0x130c2be439f86e2 0x180c2ee81f90c36 0x114427e839f0eaa) (w 0x121c44083030b2a 0x27b42658312873f 0xe7c430828103b6 0x66416682eb169e))) (q (q (w 0x222401b845b09da 0x3ac03f8191168a 0x64601188330052 0x21ec3f1855d1065) (w 0x21e4496899f09d6 0xc8411a83128333 0x218414081db147a 0x3dc2758b4f0332)) (q (w 0x1fc0c888790d06 0x1fe07580230052 0x3ae09181330cf5 0x89c33189851275) (w 0x43c09081ab02ae 0x20cc181856b0f86 0x504138419185e6 0x201c1b084e1077a))))) (q (q (q (q (w 0xc94191810f07ce 0x13b40c8886113ce 0x20cc01b87e3168a 0x221401489c105e6) (w 0x43e011807f0c4a 0x129c2ea8355003d 0x43c33985e50952 0xa44e082f310fe)) (q (w 0x220c03f8625110a 0x220c0d985090046 0xa44e082f31066 0x8c03f8625110a) (w 0x73c0ed83e6821f 0x306c2858a0308a2 0x25720c8c58d05e6 0xbcc25280f7026e))) (q (q (w 0x43c0c884ec826f 0x1894442813710fe 0xa403f89c10046 0x72455d407f806e) (w 0x279c19980ce821f 0x14c45d3811317ea 0xbcc24e84a501ee 0x21fc01b84ed026f)) (q (w 0x646014807f0046 0x2a7410b85651685 0x14f40c9868b0daa 0x19c430e8735110a) (w 0x190c019823116b6 0x66644188330a0a 0x11fc29e85831945 0x19cc5dc877700f6)))) (q (q (q (w 0x13ac5a2819910fe 0x30e411e88330322 0x8c014807f05e6 0x1ec28280328333) (w 0x8c0cc8625110a 0x13543e1403380fe 0x73c26f8b5a80f7 0x2d3a0ccc2f31872)) (q (w 0x2c441e089ed0536 0xbcc61c82c9058a 0xeec2d481088357 0x6640d584df0a5e) (w 0xcc0c8887f026e 0xa403f80370046 0x201c0a086468067 0x85c0e4886113ce))) (q (q (w 0x13b45a286710d16 0x21fc2828b5b0326 0xcc41988831382 0xa403f8c390046) (w 0x4262438696806f 0x42209bc5990d0e 0x2d3a0c8c88507fe 0x4de1638277026e)) (q (w 0x6420ccc0d112a9 0xa401b8199026e 0xcc44488791382 0x16640bd40378046) (w 0x22141ff8696826f 0x1d3c302853d026e 0xb341758b4f0c86 0x21e4243803702f7)))))) (q (q (q (q (q (w 0xcc44489c10052 0xc8c5fa40378046 0x19c4320810f10c2 0x21ec41987e310fe) (w 0xcc4e08bd904c2 0x8c275802901ee 0x6ce26a8a748357 0x21ec0d582eb081d)) (q (w 0xa401b84eb168a 0x20cc44180331382 0x1c9c56140378046 0x2dd40c841ab8392) (w 0xc4410a852f044e 0xdc0cc82c90326 0x20cc5a2888910f2 0x1a2c30e802900fe))) (q (q (w 0xcc01189c10ce2 0xa443c848702f6 0xcc01188891382 0x17dc33a857c82f7) (w 0x23fc24f84a30b26 0x14cc2e5841308fa 0x85c0df81cb09fa 0x2f6416482610326)) (q (w 0x19c434580f710fe 0x64644387650e82 0x267c191893910c1 0x6441758b4f125a) (w 0x13ac3f18b4510f6 0x1fc014883302f6 0x8c01b80331382 0x5ee2ca84508067)))) (q (q (q (w 0x141c2a08b4f16d2 0xdc03f80290066 0x4a418540238046 0x2a5c3d5864b0392) (w 0xce0fb8ba48053 0x309201bc269021d 0x89c5a68a970106 0x1fc203fc3430652)) (q (w 0x19c4490886f0aba 0x11c63d87f08323 0x21640c888b309d6 0x1f8426a82328323) (w 0xdc3e041998f6e 0xec419781990366 0x26dc4bc80170046 0xde00b81910ec6))) (q (q (w 0x1f7c19781b30f7d 0x6443b189b7006e 0x26a01bc023002e 0x1c3204dc4c50106) (w 0x47c02341cb84d2 0x73e3e0886709d6 0x73a0edc1210c95 0x8c0c8832f0396)) (q (w 0x55a01bc017006e 0xcbc3df81918242 0xdc42487df0106 0x5c33889210046) (w 0x10042ba8696806f 0x1fa43b887f709d6 0x73e18d80228397 0x146c0054037806e))))) (q (q (q (q (w 0x8540c9853716b6 0x6cc3ea4215844e 0x26dc01187f5065e 0x1fd2118c76311b2) (w 0x13ac023823398f6 0xdc42e8231116e 0x6cc3fa4231802e 0x1f5446c8763136e)) (q (w 0x8cc45442358632 0x5c11a88b709d6 0x8c01b823110ba 0x235c01588da806f) (w 0x8ce01586a28463 0x9a437c86410619 0x1f5c4fd81330366 0x8cc4df885f10ea))) (q (q (w 0x18841188017065e 0xdc25880230c4a 0xcbc59e86588467 0x724134804701d2) (w 0x1fcc43884eb0106 0x8d6015885b116a 0xcbc3eb812118a9 0x20c275804701d2)) (q (w 0x217c43a88b913f6 0x8c400b8235137e 0xdc11986250c42 0xac47042338046) (w 0x1894310823311ba 0x8c18d80370046 0x2ee42548ada806f 0x8ce17d802b0ce6)))) (q (q (q (w 0xa619683290051 0x1e2a11ac4871215 0x8f643787f1185e 0x6641f888031609) (w 0x8f611e84c50762 0xcbc014cb650051 0x9c6258876312f2 0x1fc43e880830321)) (q (w 0x20c605431190de 0xcb403f43558fd2 0x217c60a87f680ff 0x1d9431d823516f2) (w 0xd561aa886686c3 0x17741b0804709d6 0x248403f82cd0e16 0xcbc28486710d16))) (q (q (w 0x167c0e5407f8466 0x18c424386970e62 0x24841aa84eb008e 0x58c0e5c4c50ce2) (w 0x8cc138832f00fe 0x235c5f388da80ff 0x2f9c43a4271919e 0x1f4a1b0c86d10e2)) (q (w 0x66404181b31686 0x1b543b189b70762 0x1fc01b41998c3a 0x1f5a03fc023002e) (w 0x1a244cf832f0322 0x27ec4df8083042e 0x270c0cb887511b6 0x8cc03f89d50c42))))))) (q (q (q (q (q (q (w 0x1fe01b80170046 0x2f8210bc3290e45 0x852119c32d0652 0xcb41948259098a) (w 0xcb45e7439f8686 0xbd438585dd046a 0x5c023839f059a 0x19c434580230056)) (q (w 0x13ac0148354873f 0x19c44bc8921073e 0x1fc19780170ec6 0x8f2014c023006e) (w 0x18740e589210daa 0xa40b1823d8ce2 0x8c0158017065e 0x852014c0230466))) (q (q (w 0x8d45e7409b8136 0x11c04d8343059a 0xc440cc835509d6 0x8c338868b1242) (w 0xdc39185dd002e 0xcb419487230bca 0x1fc01b8023065e 0x1a64583407f8052)) (q (w 0x1c04339409b89aa 0x58c55c823d05f6 0x8cc03f419982be 0x8c01b80290332) (w 0xca45e74029802e 0x666015832d00ff 0x6644f185e5042d 0x8c01486210466)))) (q (q (q (w 0xa6011831b006e 0x44a01bc29b0d8d 0x235a0ccc47908d6 0x203a10ac8710392) (w 0x1f3210bc38b09d6 0x3bc5a685430242 0xc2c1838261058e 0x84c0418b4c846b)) (q (w 0x72411a86a9130a 0xca419787ab152e 0xbbc1a18227065a 0x121c0908a7a8427) (w 0x1fc43c588a50fa2 0x22ca11ac86f11b6 0x100404d823509d6 0x1fc43c587d10c42))) (q (q (w 0x442a1423591b6 0x1f0408f8864847b 0x8f2066c017019a 0x2ed408fc32d0652) (w 0xe7e014802305de 0x187439e89851279 0x4844a643bb802e 0x26fc43a87d71276)) (q (w 0xe7c11383bb0c42 0xbbc197802b046a 0xa41098163098a 0x244a1cfc023002e) (w 0x29ec31e86ff0382 0x8e4090866311d6 0x1f4418882350c4a 0x21bc46b87f10f16))))) (q (q (q (q (w 0xbbc06641c1898a 0x13141cf81c10046 0xcbc00b821302c6 0x336014802305de) (w 0x3342758b650479 0xcb401482ef065e 0x1fca066c0230652 0x21c410a8b3d104a)) (q (w 0xe7c26280cd0c4a 0xa4197821302c6 0x2882014c0170046 0x20c3f040cd82c6) (w 0x25e40e4808e8383 0x23e33189850cbe 0x1142014c1cf0051 0x8c014858d0466))) (q (q (w 0x4840f98706839f 0x4400789e30e46 0x1bb430a800b0c96 0x2a5c5a684510a3a) (w 0xd0c0ff82530466 0x9740118329065e 0x84e01181cf0052 0x11fc30786151901)) (q (w 0x57c0e5890f13ca 0xca419681631572 0x2d220e5c4ed0962 0x147430a80110e46) (w 0xca4196823308a2 0x5c0e58028842b 0x72e0118213039e 0x13545b98c0b0f6d)))) (q (q (q (w 0x24b4382899f06aa 0x13140af81cb09d6 0x58c0e78ab9002e 0x23720e5c0230426) (w 0x197c4bc8a171912 0x216c3f98b3d02ae 0x72c31289e310e2 0x57c014832d0652)) (q (w 0x5c1098163098a 0x2f1a0e5c1cf0046 0x14740ed42138a3a 0x1e6c5a6845103e6) (w 0xcbc1198215152e 0x278c17a8029065a 0x8c0e582fb039e 0xe2a0e5c0230636))) (q (q (w 0x2e920e7cbe1175a 0x76e5f08819175a 0x8cc228851d0479 0x5c210ac32d0652) (w 0xb1c1628ad701de 0x72c1778214846b 0x2a3a11cc0230052 0x13ac559857b061e)) (q (w 0x73c1af851b0a3a 0xc5418b823d17c2 0xbbc01482390632 0x204a011c0230396) (w 0xa6008800f0016 0x2e4a0e5c8c50d1d 0x1e6404187ab011e 0xca41338215152e)))))) (q (q (q (q (q (w 0x82c011831b065a 0x73e1b888d0811f 0x1e6410ac0db1671 0x82c011832d04ce) (w 0x204a047c08f05d2 0x20c0ed87451006 0x192c008800f0016 0x13ac5b282e9065a)) (q (w 0x13ac5b2811f011e 0xcb45a6408f811e 0x23c3f6811f05d2 0xa64578028811f) (w 0x1db208fc49910e9 0x13e420087910932 0xcbc047423989ee 0x21ec49c8964811f))) (q (q (w 0x24845c9887909d6 0x1f8c5a287a10ce2 0x94e1058023011e 0x24c45c98b070369) (w 0x1e845a282530f86 0x23c3f1820b0046 0x94e1768842836b 0x1e7a009c7870025)) (q (w 0x13ac5b7411f823e 0x5841a1425d86fa 0x13e41ff88f282c3 0x10cc27a42fb89ee) (w 0xcac19380288623 0xe7e3a689ac86bf 0xf3c47c8445052d 0x1d9429f8917080e)))) (q (q (q (w 0x2f1a14bc69714c2 0x262447a43bb8b1a 0xf460168a42877b 0xf9e07c80fb02ed) (w 0x14d2203c32b0b81 0x2c5f2440b8a36 0xcb43a6440f801e 0x19cc22385d4886b)) (q (w 0xa7c14644458bca 0x12765b9886688a3 0x293a24fc6c30611 0x219a23ac03508ea) (w 0x129e3e084a38246 0x1d3226fc0ef14b5 0x2a3c13b8be10426 0x2a3c5d984f48427))) (q (q (w 0x29f447a87c889e3 0x150e3e6864a8a63 0x153e3d88489114d 0x15463cf848910c9) (w 0x26404e83a30085 0x2661558a268087 0x2f2a1d1c3250cfd 0x18840e9456585da)) (q (w 0x159e5da89dc83a7 0x29022b5c5150b11 0x6342cd457582da 0x166e31486fa8b13) (w 0xdea2d4c6211535 0x188c613437b8c4a 0xabe5da82ae8b83 0x15fa2c4c2570b11))))) (q (q (q (q (w 0x5d418945f78802 0x18160fe8ba48c07 0x29f230ac3710fdd 0x1b542bf463181b6) (w 0x19563ac888a8c97 0x3c008817116b5 0x4a445846598016 0x9fc0ba467b8f9e)) (q (w 0x19fe0d1856082eb 0x9ba343c48710c9 0x9840874005800a 0x203c2438bce821f) (w 0x237c24388a684df 0x1a2e34388748d13 0x2e8a347c4d51171 0x4a426a891312ea))) (q (q (w 0x1b0c60487e88d23 0x3e415f81e68d47 0xa0c5fd41e781f6 0x1bee0428c408ddb) (w 0x7ee11081fb0085 0x2d421acc32306b1 0x5046264701863e 0x77c189831f0646)) (q (w 0x3dc53c47078502 0x1c9e17280b08e33 0x1762394c1e3186d 0x9fc1894427884e) (w 0x1ec43d473183c2 0x1cce05486c480f7 0x10160c2801d0809 0xb7c17181ef02ae)))) (q (q (q (w 0x317c058899d133e 0x2462171c92d1516 0x2a2c05886c501a2 0x1d160428bee8e7b) (w 0x180e39881e10c05 0x1cc643086f50fc5 0xd9a3aaca650fe1 0x7e450147578ed6)) (q (w 0x1e3a1ddc3bb0ecf 0x1644528476b97de 0x186630c8c668f0f 0x452060c0c11559) (w 0x2f7a1ccc399073a 0xfc607439d8692 0x21402980cb013a 0x14e128874500ce))) (q (q (w 0xc2204ec41f03c9 0x1ad4355833b1232 0x7960ef83128197 0x16ca20fc5eb084d) (w 0xe02213c51b0a3a 0x102c40e478b8736 0x26604c8a328817 0x2bca3eec1971289)) (q (w 0x27e4425480d8aa6 0x206658685b6902f 0x1bc0418295002d 0x1d563aa87e8852b) (w 0x8e240ec1330975 0x2f0c3f94239921a 0x1dc4a74825916a 0x20de28c8baa9063)))))))) (q (q (q (q (q (q (w 0xb2c043828302e5 0x100434c8a629077 0x210612b80288d33 0x20723a9c3dd0ea5) (w 0x28b241fc133107e 0x25b2421c3dd07c6 0x1d52423c0090172 0x10bc143484f903a)) (q (w 0x143605c850c90cb 0x9a448cc231471 0x1752013c3dd07ca 0x175a1f2c60b0a5a) (w 0x1be427e8641021e 0x4cc1d88ba30356 0x175c17b8864821f 0x6ae56c860f0baa))) (q (q (w 0x1fc217bc2cd1291 0xffc45a43bf877e 0xc9c1958be090cb 0x209641288d6913f) (w 0x104c35586f718dd 0x2dbc53048a18616 0x21ec5b78750914b 0x22f658488b48ea3)) (q (w 0x22d21dfc81d077d 0x1fc2479c8b918ca 0x13e45d183eb1816 0x26dc4cf896b097a) (w 0x23fe3618763125a 0x2f82480c9c1099e 0x1a0c0d1867f0b4a 0x9dc3ef45a58046)))) (q (q (q (w 0x1cc437a88f70b82 0x3441138be10bb2 0x11f42dc85990c26 0xde42aa8523143e) (w 0x209420984270b7e 0x267c1fb83ff109e 0x1d8c4968705136e 0x133c4e089010606)) (q (w 0x23de12884088e63 0x1bd412bc2570ee1 0x82423e80d10e9a 0x16fc30985ed035e) (w 0x104c21385d50bb6 0xffc200884f104a 0x1d8c38289b707ee 0x270426787310a12))) (q (q (w 0x11dc29a44279202 0x184e28c851b13ae 0x3c606380f10221 0x302417187331515) (w 0x2044456888d0223 0x204a171c7e91172 0x2064050869b00ce 0x9440ae80f10666)) (q (w 0x22d43c18023007e 0xfdc1ff840116de 0x22e418185ad14c2 0x22bc43d82e30b7e) (w 0x19e26789c1084e 0x13a2078c58d035d 0x1d8428383e30a92 0x109e1ad857085c7))))) (q (q (q (q (w 0x22e443d81110fd1 0x44644688ad1022 0x1c222b8c3ff0fe5 0x107c27c82611496) (w 0x210c51684e907ee 0x1a6e21384cf0b1a 0xfac1ff8c0b0fe5 0x24b44db899f097a)) (q (w 0x1b0c34d87050ec6 0x159a34dc2e3099e 0x442398c58d04a2 0x4465b289c10d36) (w 0x1cce4e089cb0fc5 0x1bdc0688a851039 0x1ccc3b0c92d0dea 0x16340788209044e))) (q (q (w 0xfac56147339382 0x267c37b85711272 0x2704399892d0e0a 0x20dc2728367099e) (w 0x1cce033811109ce 0x22d4409c25101e1 0x8c20083ff0f06 0x1ccc4e087510e0a)) (q (w 0x139c272883706ce 0x19e03384cf0222 0x44631286291109 0x139623c850d12bd) (w 0x7fc0fc821f0045 0x14bc150833505fa 0xf9423e450d8e16 0xcec1df887a87cb)))) (q (q (q (w 0x1c2437f86b712e6 0x7fc0138ab909f2 0x104c22484e9066a 0x674179816507ca) (w 0x133c2a981110a1a 0x139416685e50c16 0x1d4a013c3030ce6 0x13a414c874d03fe)) (q (w 0x142444885490bae 0x308c3398427004e 0xa644ed40278bca 0x16fc2ab85090bae) (w 0x182c3398c23004e 0xb9a013c0670bca 0x32044f683d90cfa 0xb8c448858d0542))) (q (q (w 0x17946118673084e 0x1d842b8870485cf 0xf9638e8912877f 0xefc088887b116a) (w 0xe6c33982cd0222 0x9c17385bf0ab2 0x19cc611860b09ca 0xc0c26780670bca)) (q (w 0xd543108930804f 0x19e47f83031172 0x18844df810f0461 0x235a087c6211172) (w 0x2f3a118c8db0c3e 0x200c3d543558c42 0x178426285430052 0xefe3a9825904aa)))))) (q (q (q (q (w 0x14b42998b0d0b69 0xa6c14380b908fa 0x1d4c2748775083e 0xefc27444e5849e) (w 0x19a1dfc5eb0bda 0x139400b83bf021e 0x19e18185a1099e 0x142458a88470bb5)) (q (w 0x19e213830300ce 0x8c11c83bf021d 0x1d4c12c824f002e 0x133c033844909d2) (w 0xa1a033c5a1004e 0x112420f8329108e 0xb8c421823989d2 0x2d94013830300ce))) (q (q (w 0x278c47f4067884e 0x278c47f88f2877f 0x278c5b2869a89cb 0x14ce26784e50a5b) (w 0x160c194832d1901 0x244c381863d153a 0x22e445a88b10a7e 0x13941718b650a66)) (q (w 0xcbc0138067099e 0x8cc3ba4067804e 0x1396127875309d2 0x5c30b810f011d) (w 0x43e2d084cf09ca 0x2b3a272c621011d 0xb8c421858d0466 0x43e2138b65021e)))) (q (q (w 0x24840d182951815 0xefe26783be852b 0xbbc3418435058d 0xa543c142ef81ee) (w 0xa5c53d87091162 0x1fa412e82fb1812 0x223445688b9116a 0x16f426782ef077e)) (q (w 0x5a14ac9e316ca 0x278c19b8295036a 0x9c033810f0a5a 0x133c08789e3117a) (w 0x9c1978067004e 0xcf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,98967590404112),(11,1425454),(15,9003105606939157643476),(17,1425561),(19,73450397984372782437761083),(20,119858848432218),(21,16712081601),(25,125356406612139),(27,16309305525),(33,53198639705774138227523718),(35,117660227911766),(41,40047618304680856867353801497666265227),(42,1044953873154768926),(43,8080516174183870578843),(47,15052993570294320398402),(50,21475369008),(51,74962366929142210587451451),(58,1121528813870317752),(61,981890282352779328),(63,136352395264120),(71,106115154051119),(76,963870386016411671),(77,4722776354418281652238),(78,19109680895795185690677187267669344262),(82,132505178316830),(86,282270278373146871828672757766),(88,532536),(96,116010826260627),(98,1116992773347090489),(101,129361814882706616601763866),(102,1085473625417654417),(106,1121529913650462902),(117,864741160529420315),(118,118477903405421912725274630),(120,132506923376816),(130,1121521114201555097),(131,8892389114798721630353),(132,8120885328),(136,16107700353),(140,12322843926036473929742),(143,1116994972370542650),(154,123615100178952993743429638),(155,16175136941),(162,119859250954395),(163,3357699278565265350681),(166,1058448728716075162),(167,97315369525304),(176,869295894964707473),(184,91819019944070),(185,94018043199622),(186,842273747645841542),(187,124804368777350),(189,1058470169729679533),(194,14905419600110310195234),(195,95117554827398),(196,99515601338502),(200,1288061931101593614),(204,7933050312382290796692),(206,1121529912375042229),(207,10847144907794660253702),(212,100067236438150),(213,616567893005251421379734544570),(214,126456052375686),(215,132506990485680),(217,1558304301049438237),(218,100613904400431),(221,8486322025807343607942),(222,247616118703174372530829410332),(224,102258474082319),(225,864749958099198016),(227,70374851715098),(229,131953476337776),(231,1080990361923018823),(232,10994736874783114616842),(233,193522167414857),(237,1058465771280498826),(238,35737819283481),(242,842270998598467723),(243,532370438769445161236358684730),(244,8633918497494601515146),(245,1053944578930204810),(248,901329760518984575619112189995),(249,576523978181894170),(253,435807790716356105807384920198),(260,132506990485703),(262,1121529913650503862),(264,117660630597718),(265,601709891970937217669425119404),(266,576508584213602329),(267,8412557569709464322134),(269,576522881690370096),(270,767576023550124882096065527823),(277,1085496714625106064),(278,4722884455657577693222),(280,1117024664687747178),(281,1859777),(282,828762948696744074),(284,2709853638123383458789957389146676879645130908),(286,1026921882392625324),(288,123616834470152191827386402),(291,70374851739677),(297,136903694672053),(299,1085464828585426960),(301,1612380482799722566),(302,136349643128921),(305,891425031574052344718489354278),(307,14362878038),(311,1117010367413059673),(312,7626800101776696917023053826572344),(317,132502963724318),(322,1094477525197996179),(323,837769598330101906),(324,1089973376620331187),(325,133053122240658),(326,1089973376486105234),(329,112443752355270242096283730),(343,1085489020795486384),(349,1116998273120755879),(364,123617129618052973334986786),(369,73450914551756390441607324),(371,5050921701200904975519990632644758),(375,8966144558748336054425),(379,21476352065),(386,113652604392412726822567977),(392,1089973376754573478),(412,990912328102002771),(424,1085496718115152076),(426,136351522848897),(428,15302353035),(431,119859720724570),(432,7626800101776549144912080545464376),(434,963870386016215063),(437,70374583246870),(439,136905372303390),(443,100957333674372041076719688),(445,62129387044912),(446,136353804386393),(447,1103483076057931942),(453,8412697185146740506780),(455,7017998479299053705291418459914246),(457,133606502260949),(458,846853145309220565352855535686),(460,7416487435122425118868),(462,30226576990133040641015836),(463,9187573048776301379756),(464,963875879346765849),(465,1286202),(466,9187577548526832779416),(470,12619077197077225750535),(473,127007620407462),(476,1121529912375025817),(477,1085496717980680366),(478,1544784703926820886),(484,1612345298024849446),(486,576519582752784426),(488,8965959893569615552647),(493,129207784546474),(495,75264524642100620440240272),(496,435806883542358030672054009992),(498,576522880884940856),(499,1022435325195247754),(500,1085496716772614289),(509,3813882065300745560858799776979027927192846367),(514,16616688715104353277841031299877453839),(515,125357278863499),(516,1085494517279621265),(517,9150666051479267909830),(519,125356406571175),(520,1121529913180324012),(522,134704335896755),(524,9150404801458388541468),(526,8590860376),(527,133605092925618),(529,9187541523578440220872),(530,12470512453668838203410),(531,121510666248348),(534,9187582063123052830896),(537,12282405030),(538,125357279051955),(543,112443752355270242096021554),(545,7584055361),(546,9187573047676252913815),(547,119861331779735),(552,1103514962096447634),(553,136351992184860),(555,132505110683753),(558,576524531696156754),(566,1012721393541574235948121825294),(567,869296444452053046),(570,14564253847),(585,96768768655499),(590,981886983817895994),(591,1414216051008692274),(593,8043618117555973234715),(595,8043618171433854951451),(597,12765561280206010277917),(598,788225053955334286),(610,9664061455),(621,1085496717980950733),(622,16712007861),(623,828762948898070675),(626,106115153993775),(632,73148498426729669506531502),(633,136351656189982),(634,8929061902373466046630),(640,194620672491619),(641,122114716163302961300955174),(642,16242262243),(644,15705358563),(645,16242229475),(646,4949509652578552531364328980791452),(647,8120705079),(657,1085494518957662409),(664,10552519480646496935958),(672,1094503917570941109),(674,183624683593798),(676,133605831139541),(678,14942313105852398665794),(679,1080981568514555993),(680,963872585039945786),(685,136355549880550),(686,1288079525166833695),(687,136355080093896),(688,1117024664487215270),(690,1121523862846480534),(691,1117025214578606256),(693,32947139713123221101887532),(694,123615100178952993743429642),(696,16106790942),(697,1094498968963309715),(698,2028404386284037923462673126735878),(703,1504258906229702670),(707,1085497268138287153),(708,1121528812594897041),(709,1639371844329504812),(717,508957339790278703),(719,1288077325875011598),(722,74962367014717750265700505),(723,1062978716488294539),(724,23623311433),(726,8120926288),(735,125359158263965),(736,66524816007216),(753,1675405039931916340),(755,132506922590289),(759,3514711),(763,1504258906229186574),(769,71031291808897980798419078),(770,130307430187179),(771,136905372082206),(777,133606166798551),(778,126449676247070),(780,1085492869354709168),(782,3473536),(789,14351864145614343323654),(790,8633913992245169733770),(791,14499438098204019736582),(792,10551929455767118389273),(793,16375980125),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,3481969),(799,235859270959196),(800,3547451),(801,3383424),(803,15302353050),(804,134705476690092),(805,1914086472320417806),(806,828762946549137542),(807,3547409),(808,10884029409635961733186),(809,117570471193471488694116358),(810,188030850195478),(811,8080502667232071082118),(812,8523422707028030029996),(813,123615100291544634567647238),(814,4722762847470307696671),(818,9150639005139001606187),(819,576511335945879578),(820,2150183021712667094620374800023562),(821,1062978719844114637),(822,14794739135668052885538),(823,2434136767347830231678982132613144),(824,3539072),(825,136905506881720),(826,1026942225639629000),(828,837753101695549498),(829,8486484144393913065499),(831,9150666051479267631279),(832,3350827),(834,267427390867211961919565250574),(835,963872582959571002),(836,1117024663345430617),(837,1117010367815032890),(839,1117012562409136157),(840,508965587872342045),(841,1288077325875011601),(842,1876188),(843,8120893520),(844,576511331918888977),(846,105564726624314),(847,3547447),(848,1121496924475826326),(849,119857236893723),(850,539769061058762446553242501160),(854,8670811983992216232071),(855,80273610948675),(859,3547457),(860,950361788171845811),(861,2028448957264014187361744988487686),(862,594245071879327059109264850984),(863,9187559539074112348341),(864,14942313105852063088706),(865,85768014356507),(866,70372704010266),(867,133605830860978),(869,80273610948638),(870,11544010782),(871,576527279736946744),(872,6862891406993494630427),(874,3481935),(875,3514703),(877,282280555275775397087943393298),(878,119311374590104),(880,1504264404861640778),(881,576493191252230170),(883,133605830877365),(886,1094492919300546707),(887,777520040665255826518918438959),(888,1012735900393173226457181380626),(889,3948017612969421807630),(890,576510784042164246),(891,3514715),(893,1058442681200550027),(894,1035908187906162790),(896,864793944537784384),(898,8590688336),(899,73450656099160081296490635),(901,9003105606937009922230),(902,576519580135342127),(904,3383655),(905,3449191),(906,3481959),(908,6752197464743073595478),(911,963872585039691799),(913,9003105606937009897652),(914,1121530463137759433),(915,8120705049),(916,1058470171944280203),(917,127008761258150),(919,108207753244613107694452806),(920,9150670557278186627217),(923,1121530462130856089),(924,1116972981198831736),(925,13466420430076284846086),(926,6752084827468086894618),(927,3416435),(928,3449203),(930,1085463728873414795),(934,125356406628524),(937,132505983885488),(938,8634058081589755789342),(939,74962293182703809685225672),(940,188022327369750),(941,238052857880624),(942,2028466291749516060052333485178886),(943,72846488431799447537066040),(945,3408000),(946,3440768),(947,132506923581613),(948,576509136654090262),(949,73148904205551995882192912),(954,133605831188693),(955,9187573053174482428104),(960,3288653839),(963,9150670557278186627245),(965,128108541304966),(972,98967590469656),(973,100067639132214),(981,128654941454442),(989,1117025214175502509),(990,8929066404872709161106),(995,4722780864068981317663),(1005,1288059732078313497),(1006,93696215596106098189680687),(1020,1089990971155439762),(1021,1121528814205984976),(1023,819735405792378934),(1025,481935189988319246),(1027,864771402066083904),(1029,4722780858017908998166),(1030,9187564043226314383574),(1031,117659825176662),(1033,1085496716302868625),(1035,9150449851754151936057),(1036,72846414644858892733243558),(1038,12765561280206010277919),(1040,70373106712624),(1042,104580938887782971285930043),(1044,931027632500442595834974445593),(1046,12507189738243388162054),(1048,1288059732078305297),(1051,129207985979596),(1052,1117025764669882573),(1053,4929078672638548504493041449558154),(1054,12618090910408166268950),(1055,3394610782212584718367),(1056,8892312527214696603738),(1057,74962293182703810289180872),(1059,69521204589670402100715667),(1074,131956025802833),(1096,9187577558973267247304),(1102,136905372786861),(1103,15235293341),(1104,7784935859109933326362),(1106,9150566928850178768986),(1137,1540287703315832914),(1138,183626025746502),(1139,196819561537603),(1140,125359158403281),(1141,3383583),(1142,2629919),(1143,8486186887577791701081),(1144,11437373169657520209951),(1146,1288079525166702614),(1147,1085494517279613073),(1148,3449209),(1149,3088705),(1150,1085496714558021774),(1153,4464621029225822355481),(1155,968374537145409671),(1156,194065882857486),(1157,576527280542253112),(1158,2891904),(1159,8590655568),(1161,23623245916),(1166,3023183),(1167,3022976),(1168,3547423),(1169,576510784042164238),(1170,1058448728514674830),(1171,828762948495417479),(1173,1080983767806247005),(1174,3506304),(1175,576491542320398358),(1176,2351232),(1178,108205613165563492789141574),(1179,9187577556774378307793),(1180,1288079525166702606),(1183,911162559004888571988586995760),(1184,15200662114419358572592),(1185,1094477525801844870),(1187,109962371203209),(1188,21475369016),(1189,1085496714558021771),(1191,1288059732078305294),(1193,13872496542763753201720),(1196,1044962122311065775),(1197,9187564043226314105007),(1198,1121523864993988761),(1199,136905506832562),(1200,132506923581642),(1204,10536615966),(1205,3514721),(1207,2744448),(1208,576509136184361030),(1209,3383643),(1211,2842939),(1212,3416379),(1213,117570471175457090184601610),(1214,105565599572026),(1215,119859653386330),(1216,1040432131049119914),(1217,50583440990256),(1219,3449175),(1220,2810143),(1221,576517383058546710),(1222,3383639),(1224,792729753295634571),(1226,1040432131183337622),(1227,125359158419656),(1228,136345415245854),(1229,1117010367546597430),(1230,70372703944730),(1231,3514655),(1232,1121530462063755417),(1233,14315123807345938333762),(1234,133606032556210),(1235,16309330098),(1236,1058448728581857446),(1238,136905506963634),(1239,1094504467595583658),(1240,3383631),(1241,62128313155598),(1242,1292624905967648790),(1243,3416411),(1244,1094503917571162290),(1245,136905507012824),(1246,2744607),(1247,16644055070),(1248,16644571265),(1251,1044962120432017583),(1252,1040432130981970062),(1253,8590467120),(1254,842269348726947979),(1256,119853948690462),(1257,116560246309013),(1259,16309330130),(1260,842269899086766219),(1263,1035930179346415643),(1264,70370824732686),(1265,16644964481),(1266,16711983288),(1267,842274297670213779),(1268,132505715417264),(1269,13761568335255637671942),(1270,15772237997),(1272,70370824765457),(1273,102266796662930),(1274,2028404384168011861222355525255174),(1276,1116998270905163831),(1278,7584055384),(1279,129207784136843),(1281,132506923581610),(1283,1058448728581857422),(1284,134156593750236),(1285,864757652734271518),(1286,13651108582383788974135),(1287,1117027414004408500),(1288,3481963),(1289,15839494325),(1290,11745468558),(1291,1414193508872806426),(1292,3416427),(1293,126455918198886),(1294,132506923434160),(1295,1085497268072218825),(1298,74962256293719262832951494),(1300,9187564037178396377293),(1301,1080969475833340048),(1302,74962293209726508034818248),(1303,864793395117564060),(1304,842273192118280246),(1306,113643749955257344492765209),(1307,136903694680169),(1309,1914089222441615402),(1310,8486326530506415587462),(1311,106115020226720),(1313,1094477526070509718),(1314,1094477526070542490),(1315,55497419007053436558229601451265015874),(1318,9187527987483609186358),(1321,133052987965554),(1322,8412557571358731739286),(1323,122105197422654854925770786),(1324,1094498968359362743),(1326,134156726722611),(1328,8590688344),(1329,157232243359761),(1330,576519582350270546),(1331,1099011915513651410),(1332,1121530463808970968),(1334,1121528813870252208),(1335,128102769434758),(1336,132502963167313),(1337,8929066404873044705419),(1338,12765628834750780399645),(1339,3948044635120968810538),(1342,1288061931101593622),(1343,391851652568793113),(1345,70371898548250),(1347,1099011914909311159),(1348,134156593627341),(1349,70370824765462),(1351,1035929081647349934),(1353,70370824732689),(1354,8929061901822569136274),(1355,102266662387770),(1356,102816485294234),(1358,202317723697256),(1359,190773858107472),(1360,3506241),(1361,579421830598376856809151651854),(1362,3247018808627060531226),(1363,1288077325875011610),(1364,62129655578712),(1367,1121529913046130869),(1368,136905506963666),(1369,1044962122311319752),(1370,73146875099735434166681735),(1371,136905507045596),(1372,16107307089),(1374,14563672156),(1375,7302553858654636807934968194465862),(1376,1121529911972389045),(1377,12765561280205473407007),(1378,12618090908207934595091),(1379,12322825909438941159438),(1380,1026923531659845782),(1381,1085492868750647441),(1382,4722780858020794720273),(1383,1062978719844090060),(1384,14462706768234112671750),(1385,792729752825897095),(1386,183631797157902),(1390,193519952724033),(1391,74960485190089013101527190),(1392,13208386729564038815782),(1393,75264635322574957228515506),(1394,1085463729074946190),(1395,1121521666105204940),(1396,132506721845329),(1397,1085463728604979342),(1398,8590467128),(1399,601707171482019217629267410998),(1403,1085496717980942540),(1404,1121529913046163637),(1405,1099010266179010764),(1406,132506990543021),(1408,1121521666105114777),(1409,1121502421899804825),(1410,85771571306524),(1411,1288079523287638030),(1416,98416425255046),(1417,950329897300754523),(1418,8966135548799832473746),(1419,68613661539609205741576364),(1420,1040432681274695830),(1421,788210208669253766),(1422,1085495065357689003),(1424,15369437304),(1425,1878064824006098994),(1426,11437499272096421175334),(1428,133053390676114),(1429,127008760782983),(1431,1121528813870399654),(1432,8634058074443668545626),(1433,1121529913046163639),(1434,1121528814205796553),(1435,13577380161131920097297),(1436,70371898548246),(1437,12617969311018801094687),(1438,1080966175620202523),(1439,72542412068294092913311771),(1440,1085496717980590253),(1441,183626025746446),(1442,105557411618831),(1443,8929021365024385925136),(1445,1026919682899566764),(1446,12081004574),(1447,105565197271104),(1449,824256600088977543),(1450,981890279064297536),(1452,102816283992218),(1453,1040455773099180166),(1454,1035945574924869696),(1455,1860043827621675046),(1456,16376365229),(1457,6862977020473640075402),(1458,15369715868),(1459,1612345848116207654),(1460,129207784399021),(1461,129207784300717),(1462,576510782163099662),(1464,833266548525547670),(1466,132506923630768),(1467,1504261105521393734),(1469,96768767614991),(1470,119860794843274),(1471,8670987648018593210506),(1472,1058470170803527855),(1473,127008962789590),(1474,1040455770549117063),(1475,788210208870621214),(1476,1040432681274704047),(1477,842269349196734606),(1478,8744810635517526138919),(1479,136903694917816),(1480,4362534960),(1482,1067480117562171565),(1484,132506923532469),(1485,1121528814205984944),(1486,12550766622),(1487,16711876789),(1488,576519582283071502),(1489,1558304301117038618),(1490,125356406571179),(1491,136903694655641),(1492,233653804810310),(1495,15772459226),(1496,7121276478999942758446),(1498,16175112368),(1499,614091105974070521880817033383),(1500,136905507012792),(1501,1121529913986039992),(1502,125356876398771),(1503,601696894284350887331099623488),(1504,75264635363083714307678358),(1506,12953419806),(1508,1094504467058622643),(1510,68915413334124900717248646),(1511,136351522848888),(1512,1558304301049856026),(1513,1630361895557619754),(1514,6567734527056520831059),(1515,1026926830463353007),(1516,968375087236792473),(1517,132505111232685),(1518,9187564043225575653527),(1520,15235186860),(1521,1026923531660058796),(1523,113643749955257346237980728),(1524,123615100178952994481725446),(1525,1012654900665982928595003260938),(1526,1932092074401251350),(1527,1085463728873414798),(1528,8412557571358597554330),(1529,15052993575241854238749),(1531,12550832158),(1532,824254950485901447),(1533,968375087236792467),(1534,1040432681274720431),(1535,11437499272096421175318),(1536,15235227820),(1537,1121521114201645228),(1538,70373710807054),(1539,4722780864068981088282),(1540,981870484633411611),(1541,10552519480646496935950),(1544,1504242962169978911),(1546,11437373169657520111647),(1547,96218878656678),(1548,1441222257086570543),(1550,968367938397724810),(1551,134703060787329),(1552,157233317142550),(1553,16711983320),(1556,1099011913835569335),(1557,1116998273120706712),(1558,3394610777814538207258),(1560,29058670648),(1561,9187442420744721891414),(1564,1040432681274515591),(1565,6863017558368784269427),(1566,117660294938710),(1567,125356876398731),(1569,1914089222441812010),(1570,1040455773099180175),(1571,20106601885204116591857456178595725346),(1572,1062978718233125037),(1573,1121530463808970936),(1576,96768768655375),(1579,828762948562706598),(1581,8892357563211104788625),(1582,98414881103898),(1583,532528),(1584,1450049),(1586,8121098332),(1588,1067432284041068560),(1589,126456052375695),(1590,96768767647783),(1591,1558295504352665629),(1593,9187523509178923942041),(1594,68915671624574030218207382),(1595,15369650290),(1602,1531934),(1607,9150404794861318774800),(1609,1099003668169392307),(1613,1062978719373934731),(1622,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c2f282330355 0x2af2033c303004e 0x43e26780671382 0x6ae21382e31085) (w 0x6aa14ac9fd1189 0xaba14bc35109ce 0x12bc0878023049e 0x113c27483dd084e)) (q (w 0x278c53042fb80ce 0x19c23f84cf05f6 0xbec197810e85f7 0xbee08884f6821f) (w 0x1b0c24f8a5d0975 0x1bfc4b987090c82 0x14243fd82fa877f 0x11fc23585d5077e))) (q (q (w 0x113c27483e307ba 0x133c033810f0bca 0x14242228bc085f7 0x11ac3a6895e888b) (w 0xd8c17d8329065a 0x19c087844f09d2 0x13a41ee82ae85f7 0x133c23f8983044e)) (q (w 0xd8e43d8067089e 0x8dc00b8b890889 0xb544288363116a 0x1c2435b8949059a) (w 0x25fc4c184f7044e 0x179423f84cf10f6 0x43c17d84a50f4e 0x27f445a436380ce)))) (q (q (q (w 0x133c17d83630056 0xbee087806708fe 0x12e443f8c310df1 0x104c16683b1065e) (w 0x22bc4eb89e51182 0x128426782fb0b7e 0x176217dc067021e 0x27b45f0829b08d6)) (q (w 0xf8c1ec85e50af2 0x43c17d844f09d2 0x20dc2df436380ce 0x128417d836309ce) (w 0x1f6a033c067021e 0x1fdc42f810f8246 0x2b3217dc7b50fae 0x79c41d43638802))) (q (q (w 0x2e2410f82230926 0x2b4a0f3c2510346 0x250c0f441a5834a 0x111624786da83d3) (w 0x69e0d380fb1485 0x3a24fc9bd129d 0x36461044a18642 0x12e60ef8172895f)) (q (w 0x12ee22484551851 0x1f82296c9fd1109 0x14ce49686f714ea 0x13e427b83f90889) (w 0x1bdc0e98ba3015e 0x2994321892d0dfe 0x21a4267845b10ea 0x17520e9c97d10de))))) (q (q (q (q (w 0x111643785091626 0x150e3f081c11005 0x1e7c38482d51861 0x133c23f84a509ee) (w 0x19cc286860a8bc3 0x25f443088490bc2 0x2b9c392450d8bca 0x111428684e70b7e)) (q (w 0x133c4be81d30bca 0x19c433886b0b7a 0x24b437b81b283a7 0x219c3e087e10a1b) (w 0x19c43a862110de 0x6ca30fc1d3065e 0x133c3e087e1153e 0xffc312886f10ce))) (q (q (w 0x19f6033802b10e2 0x16fc57387250889 0x21c4312867d09ce 0x74c30f85e50056) (w 0x19c433886b099e 0xf961f2887083a7 0x188443584cf0356 0x27ca222c06710ea)) (q (w 0x112420f844f108e 0x109c171844509d2 0x212443082d703a6 0x8a222c06710ea) (w 0x100408f877b1026 0x1ad44b584f909ee 0x18840788227067e 0x16fc1f280f190ea)))) (q (q (q (w 0x133c43082d7088a 0x188442481d310d6 0x26a1f2c06710ea 0xa5c11c44458382) (w 0xb8c213886b0356 0x6ae03381d307ca 0x37c38886350a05 0x1bfc03e80810f02)) (q (w 0x244c04d880b06f6 0x6ac43883ff0a7e 0xb8c43687e10246 0x20042de84cf0f82) (w 0x74c2b1886310ce 0x19c43a86211092 0x21c20d5c3e5065e 0x18fc50e423998ca))) (q (q (w 0xcd419d81ff0d6a 0x19cc44882cd0542 0x179426784270bc2 0x19ca1f2c97d10c2) (w 0xccc5738be10542 0x212443583e509ce 0x354119820d01aa 0x35603381d30356)) (q (w 0x6ae3e186f31105 0x1f404080df0c6d 0x27443f841d380be 0xf641f1857887cb) (w 0x85a1ecc54909d2 0x2d9422d831f0646 0x257a227c0d507c7 0xc94227450388d6)))))) (q (q (q (q (q (w 0x188c29940d581aa 0x21843e0886f10ea 0x113e0338867099e 0x64c11380830d09) (w 0x102427e80170b06 0x15540f38a1f0a72 0x79e20683790a46 0x1b9c01187bb152d)) (q (w 0x1dec0f385090cf2 0x218431187e106c6 0x21d411c886f10ea 0x113c2df886f0762) (w 0x19c267886b10ce 0x185c54341e781aa 0xa8410b44098a12 0x61a206c24b17fa))) (q (q (w 0x85c61f83010dda 0x69c2068023063e 0xa0422d87530eae 0x2892206c3dd0976) (w 0x1c1c521847b07ce 0xa0456f444f8346 0x11ec07c814288f7 0x113c18f8c3f03d2)) (q (w 0x109c5b281a70b4a 0x109c274840d0812 0x3540f384bb16ca 0x5a0a1c1e7064a) (w 0x28b439883f7088a 0x2184311886b0b1a 0x69e3e087e110ea 0x1bfc1bd878116bd)))) (q (q (q (w 0xffc489853f0136 0x1a643bd81a710e2 0xb8c09184fd10da 0x133c3e083d9084e) (w 0x21d431188670286 0x69e03388610fc2 0x3dc5ec85d308f9 0x2b3c16682e50f3e)) (q (w 0x163407882970412 0x21d443580d5099e 0x139c2df823900ce 0x21ac43a8861034e) (w 0x3c60a18067099e 0x3c6078832507c5 0x25cc0d9832f0f81 0xbbc08f84f70dfe))) (q (q (w 0x21ac26787e10c42 0x2c5c62b414390ea 0x163412787bb176e 0x89c0c98c56834f) (w 0x240c2d58527059a 0x69c43883ff0a7e 0xf6417184fd10da 0x1c0c31e86ff0e22)) (q (w 0xbbc3cf811f09ee 0x21d431081b5002e 0x50c437886b066e 0x19c06a80f110ce) (w 0xc6c078832f099e 0x18142db40f181e2 0x11fc1288bef033a 0x244c27b83f710e2))))) (q (q (q (q (w 0x25cc03786ff09f2 0x150c53a8803002e 0x1f841b1877b10d6 0xe8c3e0411f8762) (w 0x133c437897d023e 0x19c43380f101aa 0x2b9c0ce8a96823f 0x50e43584e70666)) (q (w 0x169c47483e705cd 0x3c406a8251143a 0x84a0d3c58d07b2 0x26c1fb83e91806) (w 0x21ac0d380170382 0xb8c1ec87c110ce 0x1f8406a80f10286 0x2b0419a41a780ce))) (q (q (w 0x224433a846b13da 0x48c34c877b034e 0x25f421382e30fc2 0x219c08f81430f82) (w 0x35403384cf10d6 0xb1a08fc0f10bca 0xc8c6018673088e 0x179459982811852)) (q (w 0xca41968a968287 0x3540788143023e 0x3e40b9406780ce 0xb1a06ac2cb120e) (w 0xb45fc40f18542 0x189401588dc81f3 0x50e1108016823f 0x1f7a03cc06f00f2)))) (q (q (q (w 0x11a204cc3650132 0x1bcc3e041a79312 0x8820e0c86710de 0x1b420f3c21f18d6) (w 0x5620f4c15511ea 0x125c02f420980ee 0x13442b542138922 0xa5e2cb8b9a8473)) (q (w 0xb341138b89002d 0xb8e19e8c190676 0xb9e176837f0c1d 0x87c5ad81d90a09) (w 0x2fea177c249034a 0x20c1f9433584ea 0xfe426984f8867b 0x4f609e8bf086c7))) (q (q (w 0x3f6003800d01f9 0xd9621e80af0d75 0x29b21bdc59915f9 0x2e6a1bfc7fb0406) (w 0xbd452943a38b22 0xf6624c84f685eb 0x47e310811f11c1 0x21ea1f1c98d08c9)) (q (w 0x2145c543e7907a 0x68413f817087d3 0x14ea204c2c9058e 0xa84180440d8346) (w 0x111620d8666884f 0x13b2223c2eb058d 0x312c4e0444f827e 0x11f427644698222))))))) (q (q (q (q (q (q (w 0x10841db89ea88f7 0x31bc25e843f0336 0x1c5437b87410a4e 0x13fc35486ab0d4e) (w 0xdc4438269142e 0x27042fc88830a12 0xa3c4408877100a 0xede19887c30252)) (q (w 0x142c0df88a10bb1 0x4a41db85790afa 0x133c4cb867510f6 0xa6c509860f0f86) (w 0x2d3c15382a10662 0x16cc59a837b0a7a 0x44443f89c10ff6 0x284c474860e876f))) (q (q (w 0x1f8a25dc2a70542 0x1d0c3208a170242 0x9a444184ff0b8e 0x179456588870456) (w 0x21fc4e085dd0be2 0x31ac10f44e78222 0x183c17e802315ca 0xaac273861b11d2)) (q (w 0x7fc0fc887f0976 0x2274440832310c2 0xccc3e189c10222 0xafc1c0847a85fb) (w 0x6aa15fc21f0342 0x9c5a2850b0776 0x5c3f1814710f2 0x112417987a1057e)))) (q (q (q (w 0x23a443d83670c1e 0x186c267899707ba 0x6bc0fc83f710fe 0x2274191886103fe) (w 0xccc3e189c10222 0xfc2013c2fd1096 0x1c5c36b857f0386 0x1e444184ff0a4e)) (q (w 0x13d43be822b0326 0x17943048acb110e 0xbf442580270be2 0x22742da88810a7a) (w 0x4440fc81ff0646 0x270443f84bb07ee 0x21fc4e084bb169e 0xb1c23984ec804f))) (q (q (w 0x183c4cb83b71096 0xa8414d8a1310c2 0xdec5a7831f054e 0x21fc0888027166a) (w 0x29fa013c6291382 0x1f0c3f18b5d0242 0x1e8418f833110c2 0x11a45738b0110f2)) (q (w 0x270460f82a10c1e 0x9c08885970a3a 0x18a42cc8b4f0c52 0x282013c0270222) (w 0x84203cc1ff040a 0x1cec2c540a1987a 0x3c0058bcc8223 0x2b920d7c8fd028f))))) (q (q (q (q (w 0x2e920e1c24b163a 0xbe45d242058542 0xafe13488708457 0x4460e681c50221) (w 0x7363be85c10f21 0xae217ec0c5102d 0x341e143b784d2 0x62421584588787)) (q (w 0x7a4433442b854a 0x2c403d41e98a62 0x11a649881e888b3 0x11ee013833b00f5) (w 0x12ee2bc83d7159d 0xe5e55983970a69 0x24fa273c1d91749 0x13d630e88210c7a))) (q (q (w 0x1d8a256c1d90959 0xa6c2ec45239646 0x36c1044531854e 0x14bc10f45338f26) (w 0xf404f453f8b62 0x28ec30e409f810e 0x162e013892c8a87 0x1fc20e0c49d0381)) (q (w 0x1f843f987e90d22 0xc6c02345978f6e 0x16c656a85388b4b 0x2822d9c3ff09f5) (w 0x11e2d280470646 0x2bb22d2c1e11405 0xab413145bf8c42 0x150e1d8854284c7)))) (q (q (q (w 0x2d2a2e9c02715d9 0x21ea2f0c321063a 0x1aea2f8c0270676 0x2b0c055843b009a) (w 0x7437b81c70956 0x2a2c496899f02ae 0x1c14530838d0242 0x740e289f4809b)) (q (w 0x2a2c0ab830b0096 0x1d8c4bc892d133e 0x1204242805e803b 0x1ac43a788288097) (w 0x71e3ae8462838b 0xe3618f83230395 0x2212255c31b004d 0x28dc29245d38ba6))) (q (q (w 0x1d944c5871308fe 0x2182304c37109fe 0x21c230fc87505ae 0x9a311c8b50266) (w 0x16642b34629865a 0x19d613486e28c7f 0xd1c1a585691129 0x1f42ba83088cf3)) (q (w 0x2484545815701ca 0xcdc01386710c82 0x15d40bf801c8aeb 0x19c4490815501be) (w 0xcea00ec337004e 0x5fe19b8027036e 0x294a2bac1210fa9 0x36437a425584aa)))))) (q (q (q (q (q (w 0x1a0e07987188cfb 0x1a1608a80910225 0x167a348c05b16f9 0xaba0d3c0e9034e) (w 0x92c3a642af91d2 0x5d418780f88d37 0x1fbc30487f08d4f 0x182601387f50fce)) (q (w 0x9c312802b0fe5 0x1aa63ca84891316 0x34435484ab1671 0xac46844ab81e6) (w 0x1fbc59c8625004e 0x9c01588a68d53 0x12ac3f38b390c4a 0x5c07d80d10d52))) (q (q (w 0x2f8207dc1750d4e 0x9cc07d853b0646 0x3ee0ba80350582 0x21e2255c6370095) (w 0xd621f3c88707ce 0x3ee15e80fb13ca 0x1fca15ec44b086d 0xaf4307444b9552)) (q (w 0x26f460842bd8ff2 0x1a402146a79842 0x9c0da4069800e 0x1aa60f0857a836b) (w 0x2ec2355c24f1769 0xba61748bcf09ca 0x7a272c4eb00cd 0x7e3ba85d50982)))) (q (q (q (w 0xd065a583410479 0x1a5426786ab0529 0x9bc19683290682 0xca41a08b6509d6) (w 0x111a14ac32d065e 0x9dc22343418536 0x1aae1ff854e888f 0x17e41788b210479)) (q (w 0xca4196829505e3 0xbc619682f0852b 0x1aee0688c5d058d 0x233431482e90479) (w 0xa5400b808f0c42 0xfca047c32905e2 0x17a462542958806 0xca41aa42e985da))) (q (q (w 0x1aec54542f1865a 0x3ee07d82c886ab 0x2692017c02f07a1 0x29140fc820517c2) (w 0x1e82102c2a10502 0x1ac419d8889146a 0x9c33088eb11f2 0xa0410282c687a3)) (q (w 0x1aee24384f6840b 0x2041f6809d08c5 0x1b465f9846d00fa 0xb12376c48709f5) (w 0x147430240fb81f6 0x18160118300858b 0x10a62f584290bb1 0x56a2f5cbfd0045))))) (q (q (q (q (w 0x9a0adc6e91242 0x23c013411f823e 0x7e272801e8de7 0x16ca26fc2eb09bd) (w 0x2ed415745b38c4a 0x19a60b58668855f 0x10aa171c62705c5 0xd241b2442b854e)) (q (w 0x2761a4809c86cb 0x442029c15d00a5 0xbb435f411182d6 0x8c611882708c4f) (w 0x7ea138c6250839 0x4ec02941fb8492 0x1ac423f83e280a7 0xc8c18f8be087c7))) (q (q (w 0x7960a081e4883b 0x314235fca0b0fbd 0x19c30d46f9844e 0x19e28f851d1192) (w 0x76e0ed8baf001d 0x2ada251cc090945 0x13c4157c673055e 0x22740ff818b0646)) (q (w 0x2b2c04444f1840e 0x7fc10382ae8e0f 0x243c23f8b8e855f 0xfdc01380890b12) (w 0x2b9410381ff0b6e 0x13c40fc821f0342 0x62c146800d03fe 0x23c15782c70646)))) (q (q (q (w 0x9c4f0827a855f 0x2b9403782af01a2 0x13c40ff81f9011e 0x236c17287ae855f) (w 0x11cc0e482cd0ce6 0x1bcc065830b0676 0x30b2185c08f036a 0x1b0c0e483b109aa)) (q (w 0x1fa43f887b70fc2 0x25e4358830a89e3 0x302c32f88eb133e 0x5c27881c11812) (w 0x1ec0d5430b89d6 0xf643fb41ab90f6 0x16641b743d9937e 0x244c1ec87f3156e))) (q (q (w 0x1f8c17b8bb889e3 0x1f8454e831b0a7a 0x81c1b783bf0fe6 0x13542f28ab70b06) (w 0x18f438486b70f6e 0x26fc32142f78e06 0x162604787de877f 0x13c437f82f7077d)) (q (w 0x1e543f487b709aa 0x1d3217bc4e509d6 0x2dac0ed43bf8536 0x2df42be44f18a0e) (w 0x7644a5824b0b6e 0xcc2db463d8b22 0x12ee1ed858f0976 0x364428458f95ee)))))))) (q (q (q (q (q (q (q (w 0x20c185465f8f4e 0x2ef2185c2f7002e 0x102c23e46c38c26 0x2bec1b385d106f2) (w 0x242a1bcc61309ca 0x308400b440b85b6 0x14ec191840e8ba3 0x184c36185db08ee)) (q (w 0x265430282c68d87 0x4cc5e84605811e 0x123c2c286a48e07 0xffc1828a9d05a2) (w 0x214445a86010bfe 0x2a72168c7031172 0x22cc46b881d0472 0x311a11cc2d1112a))) (q (q (w 0xc1630084d309a2 0x23e43b189b70471 0x161632187350eca 0x1f7c3fb83050ea9) (w 0x1f943ec87eb0fd2 0xddc16c86c8860b 0x21c41d8860107fe 0x21a443788751092)) (q (w 0xc142c288671002 0x24b43b286d711f2 0x14841c2855513c6 0xbf423d42d98a7a) (w 0xbfc0b384f90332 0x25ac35b83f71596 0x24b4338837b065a 0x28941998629019e)))) (q (q (q (w 0x103c0f6845b05b2 0x104c23b853b0a6a 0x33e23c860509d6 0x26b406784f102f5) (w 0x11dc2ee853b081e 0x13ac2ed85d7085e 0x33e36186130a92 0x184c27284151925)) (q (w 0xde20bdc0cf0d86 0x16742ca85610582 0x8c18542d98b32 0x7fc4d7898105ff) (w 0x179416c833303f2 0x1b0c30985490e9a 0xb660bd85d5019e 0x5c2628aa30381))) (q (q (w 0x7fc0528acb043e 0x158425d837b03f2 0x1794130874d0666 0x1524275872b06ce) (w 0x175406786c30c26 0x10d415d40a582f6 0xdec3838a148577 0x302a182c74d0352)) (q (w 0x1a14062833b11da 0x2242cb81ab0382 0xaec1968a1500de 0xd6c1998a2508e2) (w 0x1d340d48b6b06f2 0x1794052830513c6 0x1754309854909d6 0x2e4059800d0012))))) (q (q (q (q (w 0x1b0c0bd82d9162a 0x19f43d840a5819e 0x1fcc42d88b510e2 0x3160ec81e68173) (w 0x129c0ab40cf83b6 0x11e42ed417b9816 0x144433741a98582 0x239c29485270712)) (q (w 0x2400680888577 0x2b614880ac85b3 0x104c3b189b70e05 0x2a5c5e78b150c42) (w 0x1eac0088029169a 0x179427585bd00ce 0x7fc31f42918e46 0x29439185e50522))) (q (q (w 0x7fc55b85668523 0xc1605284e50b32 0xc2e04783010479 0x3c18586830595) (w 0x116c185c40f0e9a 0xc1427585bd00ce 0x19c182839f0522 0xbda148c4eb0b7a)) (q (w 0x81c3a6430588d2 0x32a1bbc9ad156e 0x6ac0bd8c09133e 0x87c03781a90382) (w 0x7e417f85970442 0x1bcc275833303fe 0x24c40bd40cb811e 0xddc065830a8353)))) (q (q (q (w 0x16f403384e508b6 0x1802065c29109d6 0x1d9447c890b11de 0x22e433e87b48357) (w 0x2e40d5885f0fee 0x278c3b288f906c2 0x2942ee82fd0173 0xa4439185e509d6)) (q (w 0x28c58a41ab8196 0xb4420981c18db6 0x14540fa83d30ad6 0x244c1ff8a9d0b56) (w 0xd2411c42d18b7a 0x16ac54e81f505a2 0x1e0415d41f587fe 0xe242d483f311aa))) (q (q (w 0x2a742d583d303ea 0x23e436b8763136e 0x190c39a87650e26 0x244c138844107fe) (w 0x19ba0fac92d12d6 0x8e644d88b906c6 0xaee28985fd0722 0x2122168c6bf0fed)) (q (w 0x110415d42ff8c3e 0x25ac489827103ea 0xb5c46f42bb925a 0xaec185c85b110a) (w 0x721bbc2d105fe 0x237c31186010a8e 0x230c4118897110a 0xd843f988d110b6)))))) (q (q (q (q (q (w 0x721bcc76511f2 0x206c42b88810266 0x2f9c2a588b11126 0x8e4289876511f2) (w 0x8c40fa85130722 0x11043b288f906c2 0x24b44b5891304e2 0x1fbc5f387f68473)) (q (w 0x8c41bc8239070b 0x116c0d5810106ee 0x2943b288f90bba 0x32c39185e513c6) (w 0x23d20d5c4eb0522 0x215c1b1893903a6 0x144c45888931036 0x18045f38495091e))) (q (q (w 0x24b44b5899f1216 0x7020e9c76511f2 0x104c21e836d09a6 0x4cc3818b771746) (w 0x74c46a88cb1172 0x26dc2de838507fe 0x23e449686d70ec6 0xcbc49541c18eca)) (q (w 0xd840e081d3904a 0x23e43b189b70462 0x21c20e0c9e30eca 0xaec2cb41d383a6) (w 0x7040e98101065e 0x17944f18763136e 0x243a118c7230bba 0x1cd454e82398bfa)))) (q (q (q (w 0x127215dc3ff0c86 0x1264489859703ea 0x24b44b585a30bfe 0x7d64f1876511f2) (w 0xaec0fa82390b55 0x190c39a83ff065e 0x116c0e081d313c6 0x17944f18763136e)) (q (w 0xbea0e0c4eb0bba 0x21d445c8231065e 0x116c496899f0382 0x17944f180a50356) (w 0x13ac14880cb0e46 0x2b3c2ca81da814b 0x7e40ed40cb89d6 0x13ac05280cb07b6))) (q (q (w 0x32e13888de814b 0x2941918325042d 0x13ac2de845b00ce 0x33a052c41d00cf) (w 0xcb45f040cf8a0e 0x81c55b41ab80ce 0x16d40d485968383 0x285410f806f0a5e)) (q (w 0x9c19981f9040e 0x13ac01181ab0a12 0x7fc0338be1014a 0x33a0d4c06717c2) (w 0x13ac01181a903fe 0x2e2067c06717c2 0x186c0ff85dd0c7e 0x70427585090b2a))))) (q (q (q (q (w 0x16fc3fb40b989ca 0x22120d4c2fd0fc6 0x16fc2d9853d026e 0x190c37f84990d9e) (w 0x19f442f4137804e 0x9c09b88751172 0x190c358817e826f 0x1ed42e08133003a)) (q (w 0x1e743cb87a30f3e 0x1ebc3d487a10f4e 0xbf405c8507026e 0x2f840e081a9004e) (w 0x2940d580cf00ce 0xc1200ec4eb09ca 0x34401384eb0666 0x30ac5b085cf058e))) (q (q (w 0x265205cc4e50382 0x8c2728b951792 0x92437d40cf81ee 0x1fcc1218770826f) (w 0x42c03c417f8fc6 0x5c404480c3021a 0x7fc50a85a70d22 0x51416389070596)) (q (w 0xccc2ca85cf0b9a 0x33c2848b6113da 0x7405c802301ee 0x13ac5f080a50356) (w 0x2e7a00ec06709ca 0x19e00e829b0a06 0x66203cc3290039 0xa6c2ec82a1054a)))) (q (q (q (w 0x2e62f680a5803a 0x11e408a40c3803a 0x14c400e40cf88d6 0x42c15280ce8217) (w 0x25c00e82a1003a 0x59c05240c38186 0x742f680790186 0x740b380b8814b)) (q (w 0x29dc43740b980f2 0x30e3828865107e 0x30c24e8c091339 0x6fc0f18a890b2e) (w 0xf411083670312 0x10bc0678685007e 0x13f4209846b08f2 0x176418f82a1054a))) (q (q (w 0x13ac14d86c7083e 0x9c00e818f09ca 0x2e4052802300f2 0x199a01fc01d0bda) (w 0x9c45280b101d6 0x1764209845905fa 0x13ac17e85ed0536 0xfc17b8079003a)) (q (w 0xfe00e833100ce 0x7413b847901e1 0x17b42ec4067807e 0x7401f827700ce) (w 0x15e41628580803b 0x172c1308994807f 0x19e2de84fd0a16 0xbac26f89270c99))))))) (q (q (q (q (q (q (w 0x215c07487ee80f3 0x2e61338210814b 0x2212061c5410419 0x79c01140cf87fe) (w 0x3c629e825a81d7 0x42e1e58347148d 0xdc4052410d87de 0x19a20a2c46508c6)) (q (w 0xc24183804f03de 0x59e60484a6809f 0x50e03780830285 0x3a44cf8a630ef1) (w 0x7120ccca8b125a 0xb5443d41a9891a 0x2cc0a841ab8f4e 0x30e20a8c28d017a))) (q (q (w 0x14fc2bd41c585e6 0x51a0e9c5b50b6e 0x1cf20faca150682 0x4840478889004e) (w 0x1fa108c7d710ea 0x135402680270c52 0x2a9c05c84eb1172 0x20ac44d821110be)) (q (w 0x1f5c43a81211196 0x2b742428bf2809b 0xa84208407f89f2 0x183a108c6731846) (w 0x13fc43642178e16 0x192c331423190de 0x8e6104840100ee 0x56442580d10409)))) (q (q (q (w 0x70410842438b3e 0x16343358af68423 0x99e200890e84b7 0xefa148c4cf0d29) (w 0x121c23142a58d2a 0x228c37688d48577 0xbee2f7846485ef 0xbf607980091569)) (q (w 0xc162078be1165d 0x115a186c1bf0619 0x1bc503436187ee 0x1bc10c85b086db) (w 0xdde48e8b368433 0x5ac0b78bd3103d 0x22dc08f850c86f3 0x95612a8342870b))) (q (q (w 0x23c42e80d913c1 0x268a1a1c083023e 0xcf422083cb0712 0xffc1388b431226) (w 0xbd412a433d8106 0xcf446e832b064e 0x64432987d502be 0x1b5c4b580e502ae)) (q (w 0x1ecc49689e1133e 0x47c3fa80830686 0x21744638899104e 0x211418d8873011e) (w 0x1fd410a88a882bf 0x57c013884509d6 0xc943ea42158f66 0x243c268854c84ab))))) (q (q (q (q (w 0x295c31c821314c2 0x8a4117833b05ba 0x1ac44638899104e 0x24b44b583630c86) (w 0x22dc44387b3108a 0xbd60af8027042a 0x243c26883fd00bd 0x25ac1b1821314c2)) (q (w 0x8a44e54213925a 0x57c0138887108a 0xb7417a833e864b 0x190c35888270c72) (w 0xc9444c88c70426 0x1ecc10a88b7004e 0x208210ac15f110e 0x854117c22f05c2))) (q (q (w 0x221c3d98027108a 0x2ac25f415f82be 0x24b437b812d1516 0x57e011815e8157) (w 0x8561b8848708cd 0x31ca17acb110299 0xdb40ab432585f2 0x19c44e58921044e)) (q (w 0xcf630c8a088677 0x1fa1a1c11f1339 0x22a407084610de2 0x1c1426a88b709d6) (w 0x226441383ff04e2 0x1b5432186ff118e 0xcde19b80270c3a 0x9521a1c34310e5)))) (q (q (q (w 0x21721b6c4eb070a 0x36c07487b314aa 0x2a2c068836d1152 0xd0c0f081d511b2) (w 0x47c0af88c9037e 0x237419b82548687 0x50c3c78bef168e 0x267c0ab8a6300de)) (q (w 0x47c0af892d1516 0x317c5a342558686 0x248c5318143044e 0x13ac49688b7133e) (w 0x21cc1a1811f02be 0x1514025425584aa 0x1b5407084610de2 0x16cc489861d1516))) (q (q (w 0x231c44c882707fe 0x1bc3b54337823e 0x24c40af815714c6 0xe1608f890c86db) (w 0x47c1b6833711b9 0xd0c12a88a9070a 0xcc42ba887284ab 0xcde5298255063e)) (q (w 0x4cc3ea85e110e5 0xd0e0af88c90246 0xffc29e85b911b9 0xdc42bf852907ee) (w 0x3a442e81a311a6 0xd0c45b84eb1152 0x18744f087130daa 0x1bc10f81930eca)))))) (q (q (q (q (q (w 0x57c50a81ff03f2 0x47e19b8255023e 0x1fd20afc2991329 0x7fc600411f823e) (w 0xcde2d781e684ab 0x68c10f825517f9 0x21fc0ff8be284ab 0x23c0f081a3043e)) (q (w 0x3e44ff88068687 0x26540a68255016e 0x95604781e10686 0x56a10cc53d0431) (w 0x56e43d83e70266 0xd0e03789e10fc5 0x34404780271392 0x1aea1c2c99506db))) (q (q (w 0x222426684cf1212 0x9c5ad8c030aee 0x21e40ec80d117fa 0x2dc05d81a301aa) (w 0xe140f187e3100e 0xe821cfc08f132a 0x26e40ad43a1811e 0x954430839f0742)) (q (w 0x2ec0d180d501a2 0x201c07787a10fc6 0x23c4ca838503c6 0xef41f3415b80de) (w 0x1e8424687e310f6 0x133c29643a190f2 0x15dc3be84cd04a2 0xe841cf8b5b00ee)))) (q (q (q (w 0xa8c4448a67091a 0x56c1118ba505da 0x2dc07787e30f42 0x35440388790176) (w 0x21fc1c281d903c6 0x23c12a88610346 0x2ee5fe899501a2 0x300c444848d0d9d)) (q (w 0x14ec3d088790a7a 0x3cc4838b630a72 0x2ec0038035005a 0x9c4ca8bfd059a) (w 0x2ee12a81a3011e 0x16aa0adc96f0529 0x187439a86d50432 0x1df411384030c86))) (q (q (w 0x2d3c44289c90492 0x9c13a869b0066 0x23c41980bb10fe 0x20cc12a80bb1652) (w 0xa642734219811e 0x21fc10c8b89043e 0x23c41980bb0346 0x87c5c28bbe8433)) (q (w 0x26ba12ac1a3011e 0x9540198b4f0406 0x23c43f850704ee 0x23c41982190176) (w 0xfd42758b548177 0x2ec44181a316b6 0x23c419840d06d2 0x1bc013861d0daa))))) (q (q (q (q (w 0x23c05d85051656 0x103423a82528407 0x23c41980bb0a0a 0x248410487e28433) (w 0xe16128877d0ce2 0x2a5406882190ac2 0x88c3168033001a 0x68c43f80270406)) (q (w 0x23c41980bb0a0a 0x23c3804203861e 0x61c0778c2a8433 0x124a187c08f03d6) (w 0x9c2b0830f070a 0x2ff401a821901a2 0x14142068203132a 0x23c41981a30176))) (q (q (w 0xcc1a18222806b 0x68c43f802705da 0x80c5fe899501a2 0xd601a808f1066) (w 0xdb2101c3770529 0x8660478833006a 0x92444282030ef9 0x265414c8b4f0d36)) (q (w 0x1bc11382191632 0xda401a89c9043e 0x14144ac840d0a7a 0x20cc0d1887f004e) (w 0x3f201ac08f0176 0x92c00782eb003a 0xb443f80890926 0xebc02f402d811e)))) (q (q (q (w 0xf3432d848b0906 0x7443c86e30d9e 0x6fc5df84fd002a 0xa6434d821f04aa) (w 0x290c4ca886104c2 0x21fc013853d005a 0x220c43e8877100a 0x68c01a87e30176)) (q (w 0xb3404788891066 0x92c219800e802b 0x271c01880890926 0x20cc0d1887f002a) (w 0x9dc34d4015811e 0xf7a016cbfd1712 0xc141bf824b0766 0x21fc016801505d2))) (q (q (w 0x23c01a88330346 0x87c0fc8b4a802b 0x23c41981a310fe 0x14f448f8b368063) (w 0x3f63be8885004e 0x3f44e3836902b5 0x22144198027044e 0x56047877d002a)) (q (w 0x201c0c5802f03d5 0x5410f84930062 0x68c01a82d90176 0x97a00ac08f1066) (w 0x5411189c903ee 0xbe04788330346 0x1c2449081590fc5 0x9c200849909f6))))))))) (q (q (q (q (q (q (q (q (w 0xba4444877d011e 0x21fc01682eb0f42 0x2d3c13b899501a2 0x88c4e481f7005e) (w 0x20cc01a81a3002a 0x1dc3f14015811e 0x5604780150efa 0x2d3c017c1a30865)) (q (w 0x5404788330492 0x2ee04784268063 0x2e2405d81f91805 0x3545ad899501de) (w 0x124c01a88070506 0xc40d281a3043e 0x560478833002a 0x1762018c1290f85))) (q (q (w 0x2dda01ac4550892 0x31b418340bb92de 0x9a434f8641164a 0x134426989a281fb) (w 0x7de03b877882b7 0x1fda101c0770f21 0x188427d42198d2e 0x97e28f864884ab)) (q (w 0x47a14ac5db023d 0xbc401342e98bda 0x72a178c0270056 0xca419682f10c4a) (w 0x9941844027804e 0xd0e20982fa85e3 0x1f5a1b6c95f023d 0x24c21bbc7f70242)))) (q (q (q (w 0xe7e5538385804e 0x2f3a1d0c0270ce1 0x2e8445c43af8646 0x27821d9c02711b6) (w 0x9c338869f043a 0xef6113821e843b 0x874074801d1155 0x1fdc01389cb044e)) (q (w 0x2914189826110be 0x272a10ec31b1112 0x23c44481a1077a 0x2410e828b004e) (w 0x1fdc0d984528517 0xef6013892d0dee 0x97411286850111 0x1da4166819308fe))) (q (q (w 0xdc447880e9045a 0x22e427588ab0fee 0x47c46a88db077a 0x2cc5888261043a) (w 0xa2c39c827f10be 0x97601386710d3e 0x9743548207179d 0x1ce413c821d0a16)) (q (w 0x23341ac421d8516 0xeba10ec313043a 0x9c4f8425d9532 0x222408d833a8517) (w 0xc4e18d80270fee 0xc4c12ec1e104b9 0xcee20083b28627 0x1ed413f8b5918e9))))) (q (q (q (q (w 0x34407480db10be 0x13ac45589e1119a 0x9c03787f7027e 0x21c042873884ff) (w 0x217c56487b4875f 0x2a4c06880e901b6 0xebc3c887f7119a 0x9c27588ab04fe)) (q (w 0xc4c037833a84ff 0xa1408f433b84fe 0x299421d8a60850b 0x4c4315815b1346) (w 0x267c1fa8157004a 0x27841fe83f90daa 0x1bc1d9861d125a 0x1fdc41588cb1136))) (q (q (w 0x236c13f88b90762 0x1e441d780a30626 0x47a012c0270676 0x272c442427f803a) (w 0x48c6034313804e 0x55a19dc02709aa 0x12c07380e1026a 0x298454583f9133e)) (q (w 0x1f8c0138705125a 0x4d643e8877100a 0x12c121808117d1 0x24b453083f9133e) (w 0x46c09088610e0a 0x21dc40287e3026a 0x2fca09ac02710fa 0x2040a98be906d6)))) (q (q (q (w 0x2e2c52a4243804e 0x12c5ae8394875f 0x212c31b80150dbe 0x90c5458aa701c2) (w 0x1f8c5a2807d0102 0x21e443e8877100a 0x1d944c384d909ae 0xe56013892d133e)) (q (w 0x46c43082051095 0x55c0c8859f01a2 0x24b44cf839513c2 0x9c43c87e30b7a) (w 0x1f0c3f1833b026a 0x2a0a00ec01d10f2 0x26d42cf4135804e 0xcee074806f188a))) (q (q (w 0x51a1cac24d1605 0x9c10d43b38492 0x9a4167804e8437 0x16f4146404f836e) (w 0x9de13b811e851b 0x47a13ec27d023d 0x176408f43bd8bd2 0xf4e283811e877f)) (q (w 0x14121edc943023d 0x9c19f43df8b7a 0xf9e2de8436867f 0x13da201c02709f5) (w 0x179408f440d804e 0x107e0138600882b 0x13e2213c431023d 0xa0408f442f804e)))))) (q (q (q (q (q (w 0xa262de82888503 0x2782141c283023d 0x16f42854431804e 0x10de2de8a0e886b) (w 0x47a224c02714c1 0x9c4b8445394b2 0x115e013892e88ab 0x190a22cc0270cb9)) (q (w 0x9c4854469804e 0x11c6013876488d7 0x24b223ac0270ec5 0x9c30e4477804e) (w 0x11ee0138a6488f3 0x2a2a1c9c393023d 0x67408f4483804e 0x122e2de8838833b))) (q (q (w 0x243a246c5bd1529 0x2be408f4495804e 0x12ee2de8a72894f 0x8b2262caef023d) (w 0x9c22e422d804e 0x134e013870488bb 0x1b1226bc777023d 0x9c60244e5804e)) (q (w 0x13c6013870c89cf 0x47a27bc673023d 0x2abc08f44f98dce 0x836106811e89f7) (w 0x1f1a123c027048d 0x9c6564503804e 0x141e0138b388a0b 0xdaa285c0271339)))) (q (q (q (w 0x9c549436b804e 0xde01b811e8a1b 0x7ca04dc0270135 0x16f418841f3804e) (w 0x147e5dd811e8623 0x47a293c0270d9d 0x9c37a452d8ae6 0x14e601386988a6b)) (q (w 0xd8a29fc0270ccd 0x9c3ad4363804e 0x111601384448a83 0x47a2a3ca45023d) (w 0x26ec08f45499562 0xbbe2de82ee8a97 0x13d22a6c0270ce9 0x9c4c544f5804e))) (q (q (w 0x15860138b6c8aab 0x150a1e6c0270799 0x14c408f4543804e 0x15ae01386ba8a63) (w 0x1da22b9c5bd0c11 0x7c08f4575804e 0xaf62de82bc803f 0x47a1aac02706a9)) (q (w 0x16f43de4205840a 0x148e01385228af3 0x47a214c429023d 0x70408f457b934e) (w 0x66601381988383 0x102a208c411023d 0x9c03f440b804e 0x5462de815080ff))))) (q (q (q (q (w 0x8ba0a7c027029d 0x9c17b422f804e 0x84e013821285ef 0x47a17ec5bd05f9) (w 0x16f422842118422 0x85e10b811e88a3 0x2aa133c02704cd 0xb408f40ab804e)) (q (w 0xd601a811e805b 0x47a013c0270175 0x111c08f40bb8772 0x7600e811e8773) (w 0x1df2061c0c3023d 0x146c29b411f991e 0x3a223c74d17c2 0x13fc62145378492))) (q (q (w 0x2aa4526458588f2 0x167626784488b2f 0x11222d1c27110e1 0x9c442d45a788fe) (w 0x135427588508b57 0x16be3df847f0892 0x214c3ef85a90da1 0x100c26c884d0ffa)) (q (w 0xe8423b89210bde 0x1efc2d7804710be 0x28a41a845b188fe 0x215c04c855486a3) (w 0xf7c514880d1602 0x215442d85b106a2 0xfdc26785af008e 0x11fc2d9847f0806)))) (q (q (q (w 0x16be23486fe86a3 0x11c21a8c5a706a2 0x1bfc20145a7930e 0xc5c18a838a8b63) (w 0xc5e13083be862b 0x1321c5c71508f1 0x74279894905ae 0xc8c1d086b71242)) (q (w 0x16f619683330556 0x16ee2ac89370b75 0x105427081ff0846 0x16640c685bd0382) (w 0x6342dd89968b7b 0x16ee30b81ff0b32 0x171a2e6c11b03e5 0x8c457080b1055a))) (q (q (w 0x1c4c436886110de 0xce2156c4710e82 0x9a40f985c90236 0x17741bd83d7055a) (w 0x14f419684710e82 0x10d450185590846 0xc8c2cc889d03f2 0x16ec5b0818d0b7a)) (q (w 0xab62cc81ff0b6a 0xf5e43082ff0161 0x199444187dd119d 0xf5c134830709e2) (w 0x5c1d0869f0c82 0xaac21a87bb0776 0x16f41568323065a 0xb5c377833e8777))))))) (q (q (q (q (q (q (w 0x1a7c35b80170cca 0x108e1348641060e 0x16f41d081ff01f9 0x106409087f681fb) (w 0x7cc21180fd05ae 0xccc19182ab0742 0x7ca07ec5bd055a 0x3f43e1827b0242)) (q (w 0x16f40ff8333065a 0xc8c19682ab07ae 0x7e40e940fd855a 0x7fc07e83bb0b32) (w 0x308401183d083a7 0xcf42ee827b01d2 0xab40ff818d01fa 0x11c19681d3002e))) (q (q (w 0x8c4fc40fd8556 0xab40e984eb01fa 0x29bc08a40fd865a 0x1c84131843e83a7) (w 0xb4c33686390e8e 0x20040588263859e 0x1c4c0f685a110d2 0x79a156c4710e82)) (q (w 0xc8c15642cf83aa 0xab41918230855b 0x1a7421a87670bf2 0xc8c1eb42ad865a) (w 0xab4191886c85a7 0xab619682ab05a6 0x98a19ec67b03e5 0x6fc4568a031662)))) (q (q (q (w 0xc1c16b812902d6 0x7b42d08949142e 0x190435b8269086a 0x11c43a087130742) (w 0x3f419982ad067a 0x21ec09481f282d7 0xab407e832d02d6 0x98c27f87d08253)) (q (w 0x7e40588a0305ae 0x4a43dc87c30f96 0x11c43898741067a 0x7b42d08435055a) (w 0x4a607e832d0666 0x317c20c82271735 0x133c269416b8162 0xb5c018887a83e7))) (q (q (w 0x7cc5b085dd083e 0x16d41fb853d06ee 0x22740ff837b142e 0x190409483330b32) (w 0x3f423888f90742 0x133c2174031865a 0x25ac20f85dd0c36 0x252435986b511f2)) (q (w 0x14f443a82ff10c2 0x23ec4a441f38b6a 0xc40f94263883e 0xc8c0ff837b07ee) (w 0x16641558129113a 0xb5c1314031865a 0x16dc1fb84d28253 0x16640e081f3899e))))) (q (q (q (q (w 0x4a4347816a84c7 0x3f415584d300f6 0x16d429e832d0666 0x166431f85b707ee) (w 0x27b41e1828680f7 0x85c2748509006a 0x10541bd88e907ba 0xaac03d8b9b0382)) (q (w 0x3f42cc818d0316 0x7fc18180310666 0xcb415582d2806b 0x7fc1314035806a) (w 0x7ca018c031006a 0x17742cc861b03fe 0x48c09a40318062 0x1ee1968bc4806b))) (q (q (w 0xc5a07ec6d508f1 0xcc43cd41298bba 0x7ce1a8833302d7 0xa2210bc251052d) (w 0x2aa40e542638536 0x2d8429e847f0b06 0xe94306860f0c36 0xa5e3a08470850f)) (q (w 0x87c62281d907bd 0xab60d18b4b0446 0xf7a169cc4b1455 0xc5e58d8b5b03c6) (w 0x45a19ec5191705 0x15442d1403d807a 0x6d60da8014822f 0x3112156c33d0559)))) (q (q (q (w 0x87c11181e107be 0x29a41518304843f 0x251a1a8c24b00ea 0x10c1f0806d06b6) (w 0x10e0d2822303f6 0xcf41768c030cb1 0x7ee16b894880db 0x31da19ec2cd06a9)) (q (w 0xd560c7857b0d72 0x146c62f858709a5 0x2d3c34a84cf0a3a 0x2d3a1adc18d031e) (w 0x23140c6818f0886 0x1fb20c6c29106b6 0xcbc27287cd0242 0x21ac42a835504d2))) (q (q (w 0x6360c6808f0636 0x12fa0c7cbed08ed 0xa460998a1712ee 0x101a1aac4f30fc5) (w 0xcac5a5435b831a 0x6341b34377831a 0xdee0c6899686cf 0x3a008c18d0021)) (q (w 0x634005400f831a 0xe960c68b008017 0x2d2a1ddc18d0e99 0x6345f143c3831a) (w 0xf5e0c68bb687a3 0x135a1eec18d17ad 0x63432343e1831a 0x107e0c68a54880f)))))) (q (q (q (q (q (w 0x2e92083c18d020d 0x63411e4423831a 0xd660c68358847b 0x1282029c18d00a5) (w 0x63462d4443831a 0x6be0c681ae8943 0x2b2a115c18d0455 0x6340a344bf831a)) (q (w 0x4f60c6813c828f 0x103a019c18d0065 0x634208440f831a 0x135e0c6869a8823) (w 0x163a0fac18d03e9 0x63418244e9831a 0xc960c68324860b 0xeba1d9c18d0765))) (q (q (w 0x63401643af831a 0x13c60c68536805b 0xd4218ac18d0629 0x20b4212418d831a) (w 0x15540c7843b015e 0x120c024808106e2 0x104c1b640af8862 0x115c2f7826108ca)) (q (w 0x2d321a8c0dd08ee 0x2e42212c32b064e 0x7241e645198562 0x218c1a58347002e) (w 0x88403783f48393 0x11dc1e686d7037e 0x146e1a58347068a 0x72618d81c9049e)))) (q (q (q (w 0x160c2e087fb1135 0x28641f7867907ee 0xd1423b84750dae 0x72443b8563068e) (w 0x1f9228ec51b044e 0xd142c586d71822 0x72428e8017068e 0x93c19383768393)) (q (w 0x18f418e81da86ef 0x147414888628a3b 0xd1c25884ed04fe 0xa460e488950692) (w 0x69c0378331035d 0xa4444684eb1116 0x72444a8349068a 0x29f450388628523))) (q (q (w 0x1ba43bf892104a2 0x69c3ac806f00ee 0x69e1a4834501d2 0x223426a81230a7d) (w 0x1f140d3888b09d6 0x72444a83490522 0x304424f87a2834f 0x69c41a80230106)) (q (w 0x28320d3c347068a 0x30420e4c3490696 0xa461a3834501fa 0x1f920e4c2970391) (w 0x179c29241a7834e 0x1b9436a871507de 0xd1c1a28655093f 0x14760d388930696))))) (q (q (q (q (w 0xd2c1a38345093d 0x226c05d81ae893f 0x1cba29bc47f090e 0x1bc1fa86d30e26) (w 0x118c1a583470a6e 0x14de1a28349093e 0x89c127833f10ed 0x1c4c292853d16ea)) (q (w 0xfbc36c86d30d6e 0x3743d1853707ee 0xd1c1a2888b0a3a 0x9fc0d388930696) (w 0x218a0e4c1c90a3b 0x147421a81c90b4a 0x10d42d241c9834e 0x65c1c5852a8a3b))) (q (q (w 0xd140e48197906a 0x7260d388930696 0xac429e895d0ca9 0x11c4389852b0a4a) (w 0xb5c16a889b0f46 0x69c449834b068a 0x2dec1fa42b1859a 0x11e438986d50a56)) (q (w 0xd2c1a3834508e2 0x127c1588877049e 0x65c0e481a71126 0x69c449834b068a) (w 0xfbc1b085688393 0x1c4c36a8a110a4a 0xd1c1a2847108f2 0xac419f43618696)))) (q (q (q (w 0x89c1d086b7130e 0x1c4c292853d0b6a 0x15a42c1834508e2 0x22541a584791422) (w 0xd1c0d388930392 0xac412788768563 0x15a429e85830b6a 0x11e43898a110a4a)) (q (w 0xd2c1a3834508e2 0x69c44981c9112a 0xd140d38893032e 0x2ea423c41978696) (w 0xaea0d3c347068a 0x225a0e4c349068a 0x65e0cb81a7834e 0x312214bc2970b95))) (q (q (w 0x2f842c042b18b22 0xac615884230562 0x8c3d180db0d4d 0xaee1a38345106a) (w 0x11fc449849f11c5 0x21341a4819d0186 0x69c13f888b032e 0x6761e9895a8187)) (q (w 0x1a8449382830d5d 0x122406887a305e6 0xf0424f84630caa 0x30c0ce82b11126) (w 0x213415d8349068a 0x222c3f281a7032e 0x1b401640c384fe 0xd8428d88930496)))))))) (q (q (q (q (q (q (w 0x69c0cb884d0576 0x225413f888b0fca 0x169c0e440c38186 0x226a0cec27f1116) (w 0x1e8a061c19d0186 0x213423f84890e6e 0x72444d8415032e 0x222c2c585ef038e)) (q (w 0x2024447834f068a 0x23c1a680030002 0x30c4468197109a 0x9fc276400184fe) (w 0xd241a582968007 0x97c35040018002 0x98438989348187 0x21da000c00108e2))) (q (q (w 0x65c426808f18be 0x83c1118834833b 0x14ac0c9819d044e 0x11c4218871300de) (w 0x224c3f2834b068a 0xd14449800101a2 0x60cb884d0696 0x5620cec2910fc9)) (q (w 0x1adc490833f0df2 0x225c575877e834f 0xfd4472840100de 0x3f41a3834507de) (w 0x20d40cb884d0346 0x5c2000c001033a 0x6843948603027e 0x11bc0378a1481fb)))) (q (q (q (w 0x120c49080990322 0x48409a882f0742 0x23c3ef88490f7e 0x4c40ab419789d6) (w 0x34c5f5413180fa 0x4b42b6419d8002 0x4c40ce81550862 0x201443e87a10426)) (q (w 0x41d089210fc6 0x50c54c83b2838f 0x12fc2db41c980de 0xa462fa8366841f) (w 0x78450a8a99028d 0xac61ec8794852f 0xae460a80490159 0x248434f8aa70b3e))) (q (q (w 0xb2404c40ad8002 0x8bc31c42bb81a2 0x2e62117c0010426 0x7fc062425b84b6) (w 0x5bc1e4881a818b 0x13042a441ff82d2 0xc06285090422 0x10421a2c47f0046)) (q (w 0xd1623f83450176 0x952145c1210515 0x4243fb4255890e 0x2e455c8108868f) (w 0xa2c3c8434989d6 0xd2443a87f70fae 0x1fdc1c2804c8517 0x13ac05c81090693))))) (q (q (q (q (w 0x1d7c5ca84468697 0x2c644ca82cd05d6 0x3a43bc81a3002a 0x8c241820b01a2) (w 0xd363b884eb0172 0x1df419ec33d0161 0xdc45528779011e 0x1dc4090834d0f12)) (q (w 0xfdc58284010ef6 0x2e41a484870696 0x2f6a145c28b09d6 0xd265d380130496) (w 0x18bc0dc86450075 0x4bc073808d0116 0x298c10483d5014e 0x1ee43b781bd00ee))) (q (q (w 0x12c43db87cb0f82 0xe8432789210202 0x100c2408485085e 0xee00084eb0172) (w 0x1f43b987850955 0x64453180e701c2 0x29e000812114fa 0x2004025807708d9)) (q (w 0x405388690ef6 0x23c11d87e2814f 0x9a413287df0c72 0x15ca0dcc7eb0fb2) (w 0x23c17982ad0ac6 0xc1c3ef81ef03a2 0xe400d81b90572 0x23404582270032)))) (q (q (q (w 0x494093814b0c6e 0x8445d380230416 0x1f643f084eb099e 0xc2200cc0010d02) (w 0xcb43f1401b8372 0x6e00d823f169a 0x1943f18a170b11 0x8445d380190036)) (q (w 0x148a00cc7e1099e 0x49413682f10bc6 0x1c40398637013a 0x12c36087490032) (w 0x1f843ec87eb0ee2 0x84401d84d9014e 0x11fc2428481099e 0x13ac05c8403085e))) (q (q (w 0x248435b828b0bf2 0xe84320869f0c9e 0xdec51440198002 0x10041a484a9074a) (w 0x8c00c83f71572 0x1eda00cc5af0516 0x64438f401b8a66 0x125201cc0770412)) (q (w 0xe43ca84010912 0x6427580b90036 0xe624484028037 0x18c200dc3850035) (w 0x1dec3b8876f070a 0x2e400c801b0eda 0x1374182401b89d6 0x15c201dc37f0aa6)))))) (q (q (q (q (q (w 0x58c1ca40718c0e 0x22e090833c80e7 0x89c0df81430321 0x11dc62f850b133e) (w 0x25ec0ad408d8242 0x267c1fe80a78262 0x423b84950892 0x2dfc4ff84ba8243)) (q (w 0x56c1c48026824b 0x268a013c00109de 0x10bc23d83fd0876 0xd8c098897b004e) (w 0x11dc09086ff133e 0x10d409288cf08d2 0x13ac13f80231162 0x215c3f780a5008e))) (q (q (w 0x49e00088bb1036 0xfd431783fd15a1 0x10c436b80e507e2 0x13a20a5c00108ee) (w 0x46c14b41b984b6 0x7462cf8aa700de 0x28f211dc24d1109 0x2f405b80090416)) (q (w 0x12b4531878c847f 0x1ac4475819100de 0xb34151840f1292 0x23c44282c70596) (w 0x96c11f801684b7 0x46c2968509077e 0x1fcc05f80bd016e 0x4e43e9813f10e2)))) (q (q (q (w 0x6dc2028190816f 0xc4c4cf826503de 0x120c272850b0ba6 0x1fcc461882308ee) (w 0x2f600087d310e2 0x46c051808f016e 0x21c205bc139027e 0x2dc42d813f0b9a)) (q (w 0x9fc1cf88a6817f 0x2dc42d87f30236 0x5442d40b7817e 0x120c09a808d01d2) (w 0x1f4c05b84eb114e 0x4fc09c87f310e2 0xf3446b40158236 0x185c26683ab0aee))) (q (q (w 0xa141df84fd037e 0x3400483db052a 0x237a05bc427002a 0x133c27588a70ad6) (w 0x4e6213836c817f 0x15a41d683c70221 0x341d583c50ade 0x11dc2f786d70146)) (q (w 0x44600084791422 0x1a2408880bf0999 0x229c00a88d70272 0x13f405b887109d6) (w 0x109c14a84690dfe 0xb34161885a817f 0x854235845901a2 0x17bc45388df0d12))))) (q (q (q (q (w 0x14ac0c9836d08ee 0x2fc1e988d1039e 0x13f42ee84790e2a 0x229c2138295077e) (w 0x234205fc7f309d6 0xae40c98b5b015e 0x3a441184710c76 0x111a088c001114e)) (q (w 0x11fc2aa88d10666 0xae430787d30326 0x267c31d82cd14fa 0x105423b847108ae) (w 0x9f413080b710e2 0x2fc141885b01d2 0x4e627588a70fe6 0xc2c53e889f0fa5))) (q (q (w 0x3a423b8457133e 0x13ac45387f310b6 0xa0c42d81390222 0x12c400480bf04c2) (w 0x2dc43887f309d6 0xc2c18d8262816f 0x98422b82ab016e 0x13ac45387f301d2)) (q (w 0x1fcc0748456817f 0x98a088c4eb114e 0x8243c6824d07ba 0x67a09cc0e90556) (w 0xdc420b83cf0ca2 0x103420181b106e6 0x1bfc15c84671676 0x1984475863b130e)))) (w 0x984461836b0272 0x4e6000820b01d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1785970),(2,1338782651207984607975840436797446),(5,12081004679),(7,12081004683),(8,12081004691),(9,98967590404112),(10,1080984317495238768),(11,1425454),(12,986390583445758096),(13,120409006768272),(14,105563586183232),(15,134155587002482),(17,1425561),(18,1116995523670302840),(19,14315155341340563955801),(20,119858848432218),(21,16712081601),(22,8892371076209278574706),(23,127005875413167),(24,16174653495),(25,12081045675),(26,50030933434397),(27,15168086130),(28,193519885615129),(29,136905372786896),(30,65288783381669163635449991),(31,129207784521908),(33,4685672426233772590677307474165898),(35,14362787926),(37,15052993573043837698114),(38,10552654605134502756383),(39,52174531574135881825906638357912756270),(41,72845861093901949281116299),(42,1044953873154768926),(43,8080516174183870578843),(47,15052993570294320398402),(50,21475369008),(51,111834013960417611940257874),(52,53199119357152700186869899),(54,9187518997881440100524),(56,136898929106974),(57,1121502421832638609),(58,1121528813870317752),(60,824258249356419210),(61,1581086),(63,1010265461218737063579445895197),(69,824194469896380445),(70,35738087579677),(71,1581239),(76,117659959230487),(77,409871548636438542),(78,2332724718724998253256490438705158),(79,62870636662092568835793031),(80,117660630483030),(82,1035927976699158551),(83,47521929320555460649458875503546195991),(85,50032745373715),(86,8782565635006407006921443971874822),(87,282281462117727562099715203094),(88,532536),(91,1080984316958097520),(92,14362820694),(93,1121515066619011186),(94,594269254159215454343223525394),(95,74962256239649123967303735),(96,116010826260627),(97,9187582031232920395926),(98,1058472368484507821),(101,136355548954712),(102,1085473625417654417),(103,131954280898624),(106,64986515114354248252702858),(117,1035927981665894553),(118,118477903405421912725274630),(120,1612416770911297606),(124,824254950485975175),(125,1121499123901980838),(126,71032730817071915745009831),(130,1121521114201555097),(131,1085496716772671633),(132,8120885328),(133,55497419007054343473973257905394745414),(134,6774587281134563412350251209130054),(135,10551947467966604615705),(136,8855423505275388616754),(139,1080981570796585018),(140,12322843926036473929742),(143,9150449851753615007760),(144,30226503194134150566371351),(146,71032730812568316050530419),(147,8486344547102538645527),(148,115456573587507),(152,157236269932555),(154,3154370586),(155,1058442131310518411),(156,326703143500483868848422097420298922418207),(158,986391135013650589),(161,96768432005135),(162,12618608874393092939858),(163,98967791960206),(165,2069018727626384426508081032183818),(166,1058448728716075162),(167,11878801464),(168,544749838977813500052443857011),(173,14315123812294747291714),(175,8523229028602338467990),(176,869295894964707473),(179,981886983817388059),(181,100067102138422),(184,91819019944070),(185,94018043199622),(186,842273747645841542),(187,124804368777350),(189,10552519497145680912398),(191,1080969473349263390),(194,14905419600110310195234),(195,95117554827398),(196,99515601338502),(198,9187564043225642967215),(199,47834259308566),(203,8080543201279863914550),(204,819734302857355290),(206,15089589791725851959306),(207,10847144907794660253702),(210,1040428282691068039),(211,130872677081342682534764566),(212,124528251687765581784162329),(213,8043645190834743615543),(214,126456052375686),(215,1085496714893582478),(217,1558304301049438237),(218,127006479409216),(220,132506923581658),(221,8486322025807343607942),(222,247616118703174372530829410332),(224,136903963025522),(225,1085495065290580110),(226,1121523313090437255),(227,105563317559360),(228,56523739193106321039941647),(229,131953476337776),(230,9150449830856921317392),(232,86446866914429972905386015),(233,576945347090337350419834077318),(237,129207247470764),(238,35737819283481),(242,986391134678147211),(243,1035927981665935530),(244,10552519497145680912406),(245,1053944578930204810),(248,901329760518984575619112189995),(249,119309226369078),(250,824254949345116302),(251,819734300642762767),(253,175929981149239),(255,196828017123363),(257,1116971880478400527),(258,842273745968218226),(260,157232243326993),(262,1121525515335155826),(263,1085497266796888209),(264,136903963377778),(265,1837523629655998489),(266,1540297599927115798),(267,9187564043224904753297),(268,136345348079646),(269,62129386946608),(270,74961887160650264221007992),(271,69823362131478281614311539),(277,1121498023584948377),(278,517972787932479526),(279,247615513317783230397890707481),(280,8634112156672665083962),(281,1859777),(282,828762948696744074),(284,463918592455524369),(285,8855234388731628486720),(286,101167352152236),(288,123616834470152191827386402),(289,2028471243509045823101202283585551),(291,6107562013),(297,136903694672053),(298,193522167373904),(299,1085464828585426960),(302,9150643509288452178040),(303,16443138220),(305,102266796662899),(307,720913),(311,1117010367413059673),(312,925784),(315,100617462112370),(317,132502963724318),(320,102816619585650),(321,100617327632498),(322,842266599142613106),(323,75264635363100207049244824),(324,837769598330101875),(326,837768498751094899),(328,1121531011081502901),(329,112443752355270242096283730),(330,124258908258418),(331,1058448728514576526),(338,14765416620),(342,69823362113466082195267699),(343,1121528810715930797),(344,1585403418477559838),(349,963871486468358167),(350,9187460449436949430387),(351,8855274888140710928435),(354,15906275499),(359,8486344547104082747565),(360,1116998272918429726),(361,616567892562376423628906832016),(364,9866182799),(369,1441278886633414721),(371,1121515066753458342),(372,16443154546),(375,69823362077433436214272115),(378,71031291772857638706036870),(379,12987624847057311547472),(381,1932092624492707862),(382,6863013050369298194547),(383,9150449853955188408377),(390,1414224295198343194),(391,5030616993865876554747850454548614),(392,837770698042949747),(394,119859720970396),(395,4685766509677164152980518955171955),(402,1121523864255766681),(410,968375087236817043),(411,72846525437937515333279914),(412,990912328102002771),(413,571996610354504439678615568415),(415,175926222979120),(416,100617461899414),(417,1932160244524965910),(418,9187514476687478636633),(419,136345280970782),(420,616566985314681443090095538192),(424,75259838525024071626186777),(426,136352328237086),(428,1532043),(429,12953297035),(431,119859720724570),(433,23623065677),(434,2028471242300489109506482273075206),(435,14228750536),(438,136903291977842),(439,136905372303390),(443,132504104591517),(444,199027308847139),(445,14832853192),(446,136353804386393),(454,16107659376),(455,7017998479299053705291418459914246),(457,129757070663794),(459,1044962122311319761),(460,7416487435122425118868),(462,30226576990133040641015836),(463,47832447049754),(464,432),(465,9187564045425672847533),(466,136903761952921),(471,56524034363528949110284430),(473,810745251450986638),(475,11437499272096353927190),(476,824258247879999602),(477,12081062060),(478,136905640812658),(479,134154512908402),(481,98967859093676),(488,102816619585708),(489,129208120270962),(491,74962293209700666021634215),(493,842271545871089778),(495,15705333875),(496,1121526064285810802),(497,1445774783236685846),(498,128657490796574),(499,981901281160478835),(500,842269349196734603),(509,3813882065300745560858799776979027927192846367),(513,23623041104),(515,1532058),(516,6899911046515867697290),(517,544999332492271641),(518,23623073880),(519,12081004711),(522,16712114290),(524,9150404801458388541468),(526,1859771),(527,842273747176202390),(529,12081004715),(530,12953296926),(531,120410684416114),(532,120410818887794),(533,66499000725603519040667782),(534,9187582063123052830896),(535,23623073872),(536,2080555022),(537,12282405030),(538,15436898419),(539,1117027412326383731),(543,112443752355270242096021554),(545,102816418078859),(546,517964540790104090),(548,753752),(549,1080923291176861726),(551,117660294799507),(552,1103484175300837491),(553,1017928977057505394),(554,48383880937542),(555,30790016974870),(556,396364600662482975),(558,63779392733266),(564,413),(565,66528238829624),(566,1012721393541574235948121825294),(568,420),(570,416),(571,428),(572,424),(577,2080587798),(581,1117025213504659571),(582,6863013045421294633075),(585,96768768655499),(586,720976),(590,981886983817895994),(592,1085466478256726161),(593,8043618171432042995739),(595,1121520564580032626),(598,1058442131310518414),(599,1288059733152096281),(604,842269349062525062),(605,6899902034917157068915),(610,559615093345517799776568885302),(617,753744),(619,1085466478256726191),(621,1085496717980950733),(623,100617461899411),(626,3959832602),(627,4966629390),(632,810745251450986635),(633,136351656189982),(634,4464621021529241034800),(635,136903694680178),(636,124257096343666),(637,1121520564311597170),(640,194620672491619),(641,414381199336103967),(642,206716307021912),(643,3154370582),(644,15705358563),(646,2080555025),(647,8120705079),(652,292764215570391063),(654,8892389115896823930995),(655,1121528264047132786),(657,63779392602162),(659,66527433523256),(662,1017933924591100018),(664,14094344306),(666,50031738740758),(668,50579615465489),(672,29058670640),(673,59380809293866),(674,183624683593798),(675,842273747041992818),(676,136904365981810),(677,136904768684146),(678,517946396431958042),(679,1080981568514555993),(680,963872585039945786),(682,56630755123222),(685,136355549880550),(686,1288079525166833695),(687,136355080093896),(688,50029859676174),(690,1121523862846480534),(691,1117025214578606256),(696,16106790942),(698,48384350666774),(700,6899902032168378056819),(703,1504258906229702670),(706,517973337956999210),(715,616564566208213217820673769526),(717,508957339790278703),(718,1810520),(719,1288077325875011598),(721,131953878302778),(722,1085496717980688559),(724,23623311433),(725,131953609867318),(726,8120926288),(727,353),(728,27649572944),(729,23623245912),(735,8120705080),(736,66524816007216),(744,157241839968278),(757,1040432681274720409),(759,3514711),(760,1441271740411625528),(763,1504258906229186574),(778,126449676247070),(785,8855419042361449373723),(787,1121528264047124661),(789,14351864145614343323654),(790,8633913992245169733770),(791,14499438098204019736582),(793,16375980125),(794,14942159955973048975366),(795,15089733908562725388294),(798,1085496717443719341),(800,3547451),(806,828762946549137542),(809,117570471193471488694116358),(811,8080502667232071082118),(815,8043600154838469697559),(831,9150666051479267631279),(833,824242854582894678),(834,65288783350142316842197135),(835,963872582959571002),(836,1117024663345430617),(837,1117010367815032890),(841,1288077325875011601),(847,3547447),(848,1121496924475826326),(849,119857236893723),(853,1080981568514367569),(854,8670811983992216232071),(859,3547457),(862,594245071879327059109264850984),(864,14942313105852063088706),(869,80273610948638),(870,11544010782),(874,3481935),(875,3514703),(878,119311374590104),(880,1504264404861640778),(888,1012735900393173226457181380626),(891,3514715),(893,1058442681200550027),(894,1035908187906162790),(905,3449191),(915,8120705049),(916,1058470171944280203),(920,9150670557278186627217),(923,1121530462130856089),(924,1116972981198831736),(927,3416435),(928,3449203),(930,1085463728873414795),(960,3288653839),(963,9150670557278186627245),(965,128108541304966),(972,98967590469656),(973,100067639132214),(989,1117025214175502509),(1023,819735405792378934),(1031,117659825176662),(1036,72846414644858892733243558),(1038,12765561280206010277919),(1048,1288059732078305297),(1056,8892312527214696603738),(1074,131956025802833),(1102,136905372786861),(1103,15235293341),(1137,1540287703315832914),(1141,3383583),(1144,11437373169657520209951),(1147,1085494517279613073),(1161,23623245916),(1168,3547423),(1170,1058448728514674830),(1171,828762948495417479),(1173,1080983767806247005),(1184,15200662114419358572592),(1188,21475369016),(1191,1288059732078305294),(1193,13872496542763753201720),(1198,1121523864993988761),(1200,132506923581642),(1204,10536615966),(1205,3514721),(1212,3416379),(1213,117570471175457090184601610),(1216,1040432131049119914),(1219,3449175),(1220,2810143),(1224,792729753295634571),(1226,1040432131183337622),(1228,136345415245854),(1229,1117010367546597430),(1231,3514655),(1232,1121530462063755417),(1233,14315123807345938333762),(1236,1058448728581857446),(1240,3383631),(1241,62128313155598),(1252,1040432130981970062),(1254,842269348726947979),(1257,116560246309013),(1260,842269899086766219),(1263,1035930179346415643),(1267,842274297670213779),(1268,132505715417264),(1270,15772237997),(1288,3481963),(1290,11745468558),(1291,1414193508872806426),(1293,126455918198886),(1294,132506923434160),(1303,864793395117564060),(1304,842273192118280246),(1311,106115020226720),(1329,157232243359761),(1334,1121528813870252208),(1336,132502963167313),(1351,1035929081647349934),(1355,102266662387770),(1358,202317723697256),(1360,3506241),(1363,1288077325875011610),(1372,16107307089),(1375,7302553858654636807934968194465862),(1378,12618090908207934595091),(1379,12322825909438941159438),(1390,193519952724033),(1393,75264635322574957228515506),(1396,132506721845329),(1397,1085463728604979342),(1405,1099010266179010764),(1411,1288079523287638030),(1416,98416425255046),(1420,1040432681274695830),(1438,1080966175620202523),(1439,72542412068294092913311771),(1440,1085496717980590253),(1446,12081004574),(1449,824256600088977543),(1452,102816283992218),(1453,1040455773099180166),(1454,1035945574924869696),(1456,16376365229),(1457,6862977020473640075402),(1459,1612345848116207654),(1460,129207784399021),(1461,129207784300717),(1464,833266548525547670),(1472,1058470170803527855),(1475,788210208870621214),(1476,1040432681274704047),(1477,842269349196734606),(1478,8744810635517526138919),(1480,4362534960),(1484,132506923532469),(1486,12550766622),(1487,16711876789),(1491,136903694655641),(1504,75264635363083714307678358),(1506,12953419806),(1511,136351522848888),(1513,1630361895557619754),(1514,6567734527056520831059),(1516,968375087236792473),(1518,9187564043225575653527),(1520,15235186860),(1527,1085463728873414798),(1529,15052993575241854238749),(1531,12550832158),(1534,1040432681274720431),(1535,11437499272096421175318),(1547,96218878656678),(1550,968367938397724810),(1561,9187442420744721891414),(1564,1040432681274515591),(1565,6863017558368784269427),(1573,1121530463808970936),(1579,828762948562706598),(1583,532528),(1584,1450049),(1588,1067432284041068560),(1602,1531934),(1613,1062978719373934731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a409c8507002d 0x14bc19d4139914e 0x2ae40e58b8b05de 0x9e42aa849511a2) (w 0x1ec401188a701d2 0x1fcc09c888505aa 0x98408880b709d6 0x183c306847f04c6)) (q (w 0xaac05f8111059a 0x2f0205fc261016e 0x1252088c02305e6 0x153c09cc57507da) (w 0x229c3d880db0862 0x92416c8b62827f 0x64600682ad0346 0x133c035815d02a1))) (q (q (w 0x42422487d31572 0x72c46f86890116 0x2214438813f0222 0x216c047817504ea) (w 0x13ac45387f3017e 0x240068b11016e 0x1ae00a84068013 0xa2205ecb3d0179)) (q (w 0x2fe05b8009053e 0x171c27f8b6b11ad 0x234421a84750e7e 0x4fc011825f0322) (w 0xa7c13087f3016e 0x2fc27580090bba 0x31c5ea400980d6 0x5405180bd0a46)))) (q (q (q (w 0x2600480b700d6 0xfe41b8854509a5 0x18dc33b804b033e 0x4bc04081390c6a) (w 0x1b5c28384830862 0x2f4a00ac00108ee 0x29a05bc3b103e2 0x431a40a78002)) (q (w 0x2fe0008636817b 0x1b02063c0010379 0x44d1412f8002 0x17e000805e827f) (w 0x18ba0a8c0010c55 0x437841758002 0x67e00083fa8323 0x194a0d8c00112f5))) (q (q (w 0x45f941b78002 0x73e000846c837b 0x1fa025c0010095 0x4109407f8002) (w 0x16000800483df 0x90a0adc00102b5 0x405741f18002 0x11ac09484568003)) (q (w 0x4a618180b8815f 0x6d20a4c1490945 0x80403141b5811e 0x120406341d783ae) (w 0x134c56e8545090a 0x11a437f84790daa 0xcc18b82768403 0x2c645c485eb01de))))) (q (q (q (q (w 0xbcc4e481a3038a 0x1552019c02309d6 0xfdc22a41c581d2 0x8fe07482388427) (w 0x644121c5450095 0x38e071846104b7 0x115c23b85c305f5 0x98e16d80dd0816)) (q (w 0x841c383cf06c9 0x2a9c01c84490092 0x267c23486ff129e 0x11dc2f780dd08ca) (w 0x3760438aea8073 0x18541b889df02ad 0x1f40a8426587ea 0x94411d426d82b6))) (q (q (w 0xfe5f0803e8477 0x139a13ac1930459 0x78c64d427986e2 0x9fe15f885a84fb) (w 0x23c3f182cd1721 0x95c2b84289844e 0x7743ef42578802 0x183c12f8a8e83bb)) (q (w 0xac40ee828900ea 0x96401187e30f2a 0x10042b8877104a2 0x16bc206842f08fe) (w 0x95c26941dd844e 0x317c4b441dd83ba 0x89c0ee84d50f6e 0x1520eec4eb0fd2)))) (q (q (q (w 0x2504166847f0a7a 0x11a45c882710436 0x13544b487b680ab 0x2f1212bc57109a6) (w 0x95e3f1825704f6 0x77427587e918be 0x95e12b87e884b3 0x91c3db83330d99)) (q (w 0x97e27587e90ae2 0x9ec1b784f304ad 0x13fc4c087ee8513 0x28442a18569037e) (w 0xf5c219428b88f2 0x1fc41f2828a853f 0x1fa414f85830b1a 0x1e52145c27b06de))) (q (q (w 0x5c0118229045e 0x1fa45a6828f0516 0x9ec12b87d90fd6 0x96412f82890006) (w 0x3520eec4eb03ba 0x14bc4d440d58532 0x30743424229824a 0x57e0af8b18845f)) (q (w 0x76e31e831f03b5 0x7ba12bc31d0885 0x1ff44298259817e 0x141c25780d701a6) (w 0x34e23b899f0262 0x120c040812d017d 0x214c0f7819d0862 0x11dc4cf81310ffa)))))) (q (q (q (q (q (w 0x1e143b9825884bf 0x9ec126816084f7 0x120c04081c7025a 0x364418894f05aa) (w 0x4c4069801704be 0xb3423b899f0202 0x21441af81aa82c3 0x6aa0b0c10102c2)) (q (w 0x197c42881e90636 0x6ae23b899f0202 0x1f2c3dc812d04b1 0x253c08784830102) (w 0x6ac098825f01b2 0x43e23b899f02c2 0x69c13d824d038d 0x2040c9826b0446))) (q (q (w 0x253c15b845700de 0x97c00b80d91062 0x267c080813101a6 0x34e1d0869f08ee) (w 0x88c0d3824d10f5 0x5c03787830326 0x141c2188209056e 0x43c069865f10a2)) (q (w 0x1a7c23b899f0202 0x23c2f840d38742 0x13ac19887c881b3 0x5240ef81c8821f) (w 0x8f419a8171021e 0x22b405e818503da 0x8243c1811b1022 0x36417082dd059a)))) (q (q (q (w 0x120c218807d0102 0x11a43588477133e 0x5c0d0808f10f6 0xc0ee80d30a0e) (w 0x95c43340bd89d6 0x47409581710f92 0x120c0d080bd0146 0x7740698507002e)) (q (w 0xb9a05ec4eb0006 0xb24087cc3b08e6 0xb9445c80bd01f6 0x11a435880d9059a) (w 0x774069808f10f6 0xb2205ec4eb0006 0xcc40b340d996e2 0x34c15082c704e6))) (q (q (w 0x2f406884eb0006 0xf2c269414983ba 0x11dc36b83f907e2 0x5c6081894882c3) (w 0xa20c2c08f10f6 0x1e0c42085b70b32 0x100c13388b507ee 0x1ac40a481850b66)) (q (w 0xc06984690dfe 0xa60ee80bd09d6 0x52645985851161 0x28740d181bf0b06) (w 0x2bac1288bef0b6e 0x16cc20188b507ee 0x1e0c037801702e2 0xa45318157026a))))) (q (q (q (q (w 0x1bfc358887b017a 0x23c23b899f08d2 0x13ac00181dd01a6 0x20409681508053) (w 0x4c40ce84310906 0x10fa05ec477133e 0x2f40b6816f02f2 0x7bc097813f0e92)) (q (w 0x1bfc1b184710e82 0x125c248849908d2 0x14d40408004825f 0x11dc4cf81310862) (w 0x1574531824482e3 0x1419f868d0266 0x5c406b810302a2 0x2a742e3845d0842))) (q (q (w 0x6040be8183102a 0x145c28985110a2a 0x11a439a86b1025e 0x4c415584710e82) (w 0x1492002c477133e 0x12d445d815707da 0x230c22e88cb0076 0x145c28985110a0a)) (q (w 0x11dc4cf84690e9e 0xee1fb84710e26 0x208c3b98b99020d 0x7bc09f80bd06f2) (w 0x13441fb83fd0076 0x16cc2018267099e 0xd8c0e380050892 0x2844069808f0052)))) (q (q (q (w 0xc23484790dfe 0x1608081dd09d6 0x2c1c014c081071d 0xa40ab403b8246) (w 0x2c6407d810e8053 0x2f627580030346 0x1e62069c02305e6 0x1e4c19880d78666)) (q (w 0x1e9c1ff809b0203 0x774041800509d6 0x159444e840e8207 0x1ec45ee85530592) (w 0x34c05e80170206 0x22743cc40bd800a 0x1405e82ed0207 0xbb406b410781a6))) (q (q (w 0x43e0698005017a 0x1db41d980690085 0x166c29c806f002e 0x1e4c26a81230136) (w 0x1ec41ff810f02ca 0x6d404781dd020e 0x1e6416684eb0f4e 0x34c00280bd05da)) (q (w 0x2041ba83f48087 0x2dc055872d02a2 0x6e43d783b109fe 0x284436b87970f62) (w 0x11dc4cf813108f2 0x35c3c940698f4e 0x16841ff8627048e 0x11a437f836300d2))))))) (q (q (q (q (q (q (w 0x26e21a87a70f5a 0x1e2c23e80c10579 0xbcc493895d094a 0x10c04d802301ee) (w 0x140ee84eb0006 0x59c18682308087 0x5741d782210df6 0x4540208091012e)) (q (w 0x19341ae844d0226 0x104c06085cb07ce 0x110c1464041924e 0x2cc4e9829d0c9a) (w 0x11f41c0835d0732 0x2f6449382610082 0x3dc01184eb0006 0x246191841e8083))) (q (q (w 0x2c443d813310c1 0x25e23b899f02ae 0x8c04b806f03e9 0x1041668091011e) (w 0xe8423886410e82 0x10607b81dd09d6 0x2c6416680b10369 0x106020802301ee)) (q (w 0x107c008840f0919 0x11241a084370c66 0xc07b804108fe 0x1a2008c04309d6) (w 0x1063d6843504e2 0x11dc4b5836300d1 0x2463d684350f4e 0x9042ef82df12a5)))) (q (q (q (w 0x17c04883ff09ea 0x1ea43d68041091e 0xd8c234874f0f2e 0x1e9c23b896b0b52) (w 0x1adc17140418f6a 0x91c08040918742 0x4400284eb0f4e 0x124c06a8300812f)) (q (w 0x1db41288b891302 0x2443d880970802 0x77400180410346 0x4404787a109d6) (w 0x16b2020c0050086 0x81c3cc40918232 0xc7404883f70b6e 0x8dc3c9879f0f62))) (q (q (w 0xd409a855d044e 0x10400b80830a82 0x11dc1d0899f0dae 0x443d387a10f6a) (w 0x774275808f0086 0x1a43d64011800a 0x1bfc1b18a6d086a 0x1ec41fb87a708d2)) (q (w 0x143c63087b507fe 0x1e7c3c983190f42 0x1e9c3ce81330246 0x120c0538028806b) (w 0x1ea41fe80350053 0x11dc37b899f0f2e 0x1e6201ac7a70f3a 0x16a43da8333173e))))) (q (q (q (q (w 0x1ea424181b1027e 0x11a437f83630f2e 0x110423b899f0262 0x10626a879308fe) (w 0x841c4815102b5 0x4b425b83ef07e2 0x134c24a80410043 0x267c36b8131006a)) (q (w 0x1e9c3d4879708ee 0x4c401040358f3a 0x64c16b82b68043 0xecc197822310f6) (w 0x126c26c87c90662 0x10622086eb027e 0xb340ae8c1d0079 0xad43e484bb0972))) (q (q (w 0x9ac08e88670af2 0x1040a881b70146 0x1f404081530f06 0xd4011806f00ee) (w 0xc0ee80050022 0x11fc1d0869f08b6 0x2fa01ec4eb0236 0x39406f805f00a2)) (q (w 0xf4218816107e2 0x267c36b80210882 0x774269849508ee 0x317c3c082b8807b) (w 0x1061d0869f04d2 0x8ac4d082a7028d 0x1044338a150392 0x54c3c1807310f6)))) (q (q (q (w 0x22e41f9806f00ee 0x8401e85a90712 0x4401a80230236 0x13ac00181dd000a) (w 0x11a437f849509a6 0xf623b86d7133e 0x2e2c0118ba7028d 0x7ec45c40438046)) (q (w 0x1400880350086 0x11a4358800303ba 0x10e275849508fe 0x10c43d83190629) (w 0x285c433404389d6 0x13ac00187830086 0x1bc53183a10c82 0x77423b899f02ae))) (q (q (w 0x1dec18d877c8087 0x14640df823b0a9a 0x1e0411182250436 0xa4c28085290326) (w 0xe241c883ef0966 0x10c0ad80270b52 0x2fc0a8870f0e96 0x39406f806f00fa)) (q (w 0xf4241815714c6 0x1400880350046 0x1bfc275800303ba 0x11dc36b899f08d2) (w 0x110423887410e26 0x3b2013c49509a6 0x2a4272403d82ea 0x2045188849007a)))))) (q (q (q (q (q (w 0x4c4010848302ae 0x14008802710a2 0x125422d84eb03ba 0x134c23b86d7133e) (w 0x17744d0882a8043 0xacc2e382cd0bf6 0x5b40b4816f0ffa 0x22fa013c4eb0006)) (q (w 0x1af42b4886903b6 0x171c54e84b304d2 0xd4c42988ad0b8a 0xd5c0c0817d0306) (w 0x145c28985110a2a 0x284422080270042 0x125439a869f0e82 0xe84238847909a6))) (q (q (w 0x4401a802308d2 0x13ac00181dd000a 0x6cc0b587be8043 0x11dc37b8a1d10b2) (w 0xd4011825110a2 0x13ac00181dd000a 0x216c1fb84010ef2 0x81c008802107fe)) (q (w 0x216c3bc82510b6e 0x1400880350046 0xfdc275800303ba 0x9e010840107fe) (w 0xf61e182510025 0x72a021c1fb1109 0x81c2008023007a 0xa8408a406987fe)))) (q (q (q (w 0xc23e83e7016a 0x3072041c35d09d6 0xe9c04180f50376 0x79c2af89e90736) (w 0x1a2041c02304a2 0x4401a80210662 0x13ac00181dd000a 0x6fc2a6849c8123)) (q (w 0x5ec1f58143097a 0x11dc37b899f02ce 0x8401182510122 0xc0028035004e) (w 0x2460ee801109d6 0x52c1d8831d0fa1 0x11dc4cf81310ac2 0x28c23c8a1106f2))) (q (q (w 0x26e2478448812f 0x236c45f826d027e 0x50c0a881bf0a86 0x62405180970102) (w 0x24411489d906f2 0x16e40418521034a 0xff41fb802304a2 0x4c423c8a1107f2)) (q (w 0x1a42c18477133e 0x1401a8021004e 0xc0ee801108b6 0xcc43b7408389d6) (w 0xffc0418c690366 0x1a423b86f70802 0x4400280350042 0x20e275800303ba))))) (q (q (q (q (w 0x230c3e9892b0075 0x123c09f403b9046 0x10a048c1b10242 0x20c46f803b064e) (w 0x14008803500d2 0x1ac401083fd07fe 0x267c0ee86f708d2 0x13ac001802708ee)) (q (w 0x267c09880908087 0x26c02f406988ee 0x20409680bf04da 0x208c03484310906) (w 0xff41ff88df1186 0x11dc4cf813107f2 0x94412781cc80bf 0x10c02f85b7044e))) (q (q (w 0x1400880350046 0x8420083f703ba 0x10e2758003004e 0xfdc01182510691) (w 0x10c25280210802 0x7740028011006a 0xb1202fc4eb0006 0x16e45368337174e)) (q (w 0xfdc011805f0b6e 0xd402184a50042 0xc0ee80050022 0xc840e5404389d6) (w 0xff4014405f863a 0xa623b86f7133e 0xec014805f0c45 0x77402188c31046)))) (q (q (q (w 0x267c01083fd07fe 0xc01384770dee 0x6fc0a4402989d6 0x160c21a8337024a) (w 0x143c066887a8077 0x16dc103803d0542 0x1e0c1288a6d1172 0x16dc2dc803b07ee)) (q (w 0xfdc200878304a2 0x6fc0a1403b90ca 0x11dc4cf81570a9a 0x124c064822e807b) (w 0xb140fe822b0446 0x12945368337035a 0x21ec0fd809f1172 0xf4351837702ba))) (q (q (w 0x16dc2dc803b10ce 0xa4432878304a2 0x100401384690d62 0xd4011802107ee) (w 0x13ac00180050022 0xa641df400383ba 0x9c43d840058546 0x125453885268023)) (q (w 0x9e01c84588043 0xa62d080030d55 0x64201ac3330f25 0x55201cc0e108c2) (w 0x6f401c81cf03e2 0x134c4cf86d7006a 0x1ea4014879508ee 0xc3d284850f2e)))))))) (q (q (q (q (q (q (q (w 0x28bc21682ae8053 0x16643ce83330646 0xa42a7832d0062 0x1e64001837d0be6) (w 0xa6001837d0be6 0x1e9420d881d0f29 0x101c2a840318006 0x11dc08d86f70062)) (q (w 0xc3d287a7088a 0x2e7c5b087988063 0x156435584d2806b 0x133c305803106f6) (w 0xc1be8029006a 0x140c3ca403188fe 0x11fc0148035099e 0xc3d2879f06fa))) (q (q (w 0xf620e801e8077 0xc401e803b0f4d 0xdf4014847f006a 0x27b4284403b8006) (w 0xdb400285570776 0xec26084c306f6 0x183c01a8031003e 0xdf423f80290c16)) (q (w 0x94c02340058006 0xc8c05c401f8006 0x122400f880f0006 0xc23f837d000a) (w 0x7e00184ec800b 0x8442a5855706f5 0x1bc50a80168053 0x21e200bc4310a0e)))) (q (q (q (w 0x23c00188ab0e4e 0xd609c84308063 0x6a42b8403b8fee 0x8643fb87e307ee) (w 0x6d45ae403d88d2 0x36c2ba803b0e4e 0xc40478003007a 0xd43ef4031800a)) (q (w 0x26401d8263007b 0xc0028031008e 0x10e00088d48077 0x17e23b8343015d) (w 0x26402380050079 0x17a01ec0310006 0x9c3fb405f85b6 0xf402f88cb1056))) (q (q (w 0x264023803b000a 0x1742013c0310006 0x1664152403183a2 0x1db414d84a10b6e) (w 0xfdc20084cf058e 0x1ec40688099059a 0xd42df84950892 0x1e943da800504e2)) (q (w 0x1e8401387950006 0x1401a403b804e 0x9c04c87950f4a 0x9e01d808f0006) (w 0xee00180170141 0xc8c61983d1058d 0x34405c8047004e 0xd201dc03b0006))))) (q (q (q (q (w 0xee002803b01b6 0xef427d827715c5 0xf6001806d047a 0x1dc202fc1d5182d) (w 0x1a624a826700e2 0xee01d8027000a 0xaec036c0f10ac9 0x11c42aa871301a2)) (q (w 0x9c17680050006 0x702038c5550132 0x20e01380050b3a 0xae40c982330a75) (w 0x16ac1b4869f04d2 0xc6c2ba83a1022e 0x11c01380050056 0xc04c8003011e))) (q (q (w 0x65a048c03b011e 0xb3457d835109c6 0xca401482870dba 0xac20a831b041a) (w 0x23c0238027000a 0x7c04880030076 0xd430a85748057 0x26402380050123)) (q (w 0xec015808f0006 0x3442b280988057 0x154c01a80270006 0x9c00282710f62) (w 0xac3ca80030f4a 0xac08180268077 0x26604c8034812f 0x1401d80970021)))) (q (q (q (w 0x14413c40118056 0x238c04e807d02ae 0x261c36a854507fa 0x112424a80e71242) (w 0x15541d0847108f2 0x443d6803b86e2 0x1e5c3d480050f2a 0x4601580030f4a)) (q (w 0x9c002803d0131 0xac3ca80030f4a 0xdc403840278316 0x1e9400280270f5a) (w 0xac3cc802b0006 0x1932002c0110106 0x1bc16689cd13ce 0x460028159034e))) (q (q (w 0x21e40d18c61043d 0x9e00180470172 0x30e458c80ef062d 0x69c03782cd1392) (w 0x68c002800302b2 0x19fc26b82ac8057 0x117c0af899500ce 0x8c0da802b01a2)) (q (w 0x51a01ec003000a 0x1a2c0378a15063e 0x3a424388890082 0x1cfc01e899b0b3e) (w 0x11dc4cf83a108ea 0x140118003004e 0x1401180271332 0xab4166814e807b)))))) (q (q (q (q (q (w 0xac0688b1902be 0x140118003036a 0xae23b899f0742 0x4fc0a880450855) (w 0xd9c2cc84390f36 0x23dc24581a50b6e 0x16a4200877904a2 0x16ac0f987fd10a6)) (q (w 0xfdc26783cf10be 0x112407480e101ce 0x140118035092a 0xac27684690dfe) (w 0x8c013803d0006 0x2e241684027800a 0x1dc41288021059a 0x1fdc10c84010ae2))) (q (q (w 0xf40028023004e 0x46c0e481f6804f 0x7840aa81590062 0x68c07d83108057) (w 0x9c002802305e6 0x6341cb8a6c8063 0x51a01ec0030aa6 0x10c40378b9f142a)) (q (w 0xf41d18104808b 0x146002818d00ea 0x216c1ff810d1225 0x19e429856300a2) (w 0x216c1ff825b1225 0x1ff403383df007a 0x118407480e110a6 0x1bfc2408485008a)))) (q (q (q (w 0x11c23b86d708d2 0x13b4258847f0006 0x9c00180310046 0xd40234067800a) (w 0x1c603380030062 0x2b742a9818d15d1 0x3a442581f30b56 0x9c002802300e2)) (q (w 0xc402384690dfe 0xb4a018c0670006 0x3bc2288c3b170e 0x2c645fe8b8901f6) (w 0x1417981a30066 0x19e0278bfe8067 0x1540338c850fc1 0x158c02887f30ae2))) (q (q (w 0x25e43f580230416 0x141d0869f08ea 0x1f842f98bf680a3 0xae416682690c1e) (w 0x6945ad8193056e 0x15c402a822702fe 0x1441ef803d0fe6 0x1f7c1d0869f0fc6)) (q (w 0x9c00184ed0066 0xf601880050046 0x100453682510ee1 0xf2028c3f70ae2) (w 0x100c269847f01c6 0x13b401987df00a2 0x1fac01380050046 0x11a437f87e70fb2))))) (q (q (q (q (w 0xc01884770dae 0x2e4341841e804f 0xc02380050006 0x3e404489248063) (w 0x2a5c0f080fd083e 0xce394800500f2 0x21b4424823f0ef5 0xa5c16c8578807b)) (q (w 0xf40f08b810996 0x1ca40188033086a 0x1e40d74033886a 0x1417e8089000a) (w 0x214c01d403d8e52 0x167c05280679336 0x7fc23b899f0862 0xd2038c4710e26))) (q (q (w 0x1c40a98203090e 0xc0c01e80758332 0x1ca43c380310066 0x9c21a800309da) (w 0xca041c0050046 0x10d4002802316d6 0x15fa019c00309da 0x42436b88d50406)) (q (w 0x2ae4019812908ee 0xce00180270106 0x258450e83ab0425 0x21b443a868706e2) (w 0x13b439487870062 0x1401184350006 0x1403c83c28107 0x3a41db40978e52)))) (q (q (q (w 0x26403388568133 0x1c4c57581ff0326 0xe84238806f0d3e 0xc002802300e2) (w 0x1ca40188067804e 0x1e1c2d280970106 0xc276803304a2 0x140118027086a)) (q (w 0x21a4400803a80e3 0x21b4041c8750d0e 0xbd204fc0b90137 0x3f420f84cb0d5a) (w 0x1ca40028b691702 0x10d40028023013e 0x1aa04fc00309da 0x15e4243806f1366))) (q (q (w 0xeac265825d052e 0x8c04d81e11702 0x11c2768435000a 0x9c0198071013e) (w 0x15140cf40338006 0x1ae48983ff06e2 0x26e243868911aa 0x17bc36b81ff04e2)) (q (w 0x27e238871308ee 0x26c46888c30075 0x17bc36b81ff013e 0x1bfc238871308ee) (w 0x1c4019812908d2 0x13b42588563004e 0x2d0404b40338006 0x1564148407184a2))))))) (q (q (q (q (q (q (w 0xbe404bc3250c1e 0x26e00283a5152e 0x1e2201ec0710079 0x17da038c8570d26) (w 0x5204fc77903ee 0x26411c81950f0a 0x7fc038809f01d2 0x267c36b869f0e26)) (q (w 0x11dc1d084710256 0x1c604d80158332 0x215c05280410b3d 0x26623b899f1102) (w 0x3ac1e1822b012d 0x25e0028023074a 0xf404b825100e1 0x2d0426d80310a3a))) (q (q (w 0x1401187290066 0x9c21a800309da 0x8d45b583ba80e3 0x10d400282f300f2) (w 0x1204242810a812f 0x1b841b8891307fe 0x21c443688690b46 0x23c40278c5e8137)) (q (w 0x2214461827f10b6 0x82c04c81ff00d6 0x1bfc05c80050046 0x11dc2f786d708d2) (w 0xe8434f847512f2 0xc01384710e26 0x2e425885630136 0x11dc36b84690dfe)))) (q (q (q (w 0x1ca40198071012e 0x9c21a800309da 0x532019c0050046 0x13e265831f0776) (w 0x13b40198b691702 0x10d400280230006 0x10d40dc4033804e 0x14011803d004e)) (q (w 0x8201ec027086a 0xb4424385c1044e 0xf43ef87e30fee 0xdbc00180b90066) (w 0x9c21a8b410066 0x8c2d280050046 0x860138435000a 0x120424286d70219))) (q (q (w 0x15c4138847709a6 0x12c43f587f30c2a 0x158c00180b9003e 0x8601380210066) (w 0x2da45c0804f003d 0x10d400280230042 0x1e45e74021804e 0x14c3c44033800a)) (q (w 0x22c20080790f9e 0x220443682f71436 0x1401180030fde 0x2e404187e0807b) (w 0x80c2fb8790809f 0xcc3fb804d00a6 0xce00180b9000a 0x2d34026c27501b1))))) (q (q (q (q (w 0x85401d80d10fe2 0xdc401984870a0a 0x11a43a780b903fe 0x11dc2f786d7133e) (w 0xf400184710e26 0x11a437f80050046 0xce0138021003e 0x1dc2868ac70929)) (q (w 0x1f3c02987890802 0x220443686fd0116 0xc05c80050fde 0xb9a01ec4770dae) (w 0x14179861101e2 0x34403680d880a7 0x1c4c029847f0122 0x1b61b8805388e2))) (q (q (w 0xbcc11e84df007a 0x8c17e80b90066 0x9c00f8003000a 0x15fc53885288067) (w 0x9c3dd407186e2 0x1de00280230066 0x1dc00282f3055d 0x14f40e140338066)) (q (w 0xdc4038852900de 0x79427640718496 0x8c001803107a2 0x87203bc323000a) (w 0x1e639c81df0282 0xbcc39b82a70479 0x13b423f848700f2 0x34407780f30122)))) (q (q (q (w 0xc0028023083e 0x20e179840880f3 0xcc03b832300f1 0x2644364033804e) (w 0x1de00180470fde 0x13c3fb80670029 0xcc03b8003008e 0xaa40e9404f804e)) (q (w 0x6b4307861115d6 0x121c027822b001e 0x9c002802308fe 0xcc00680ff008e) (w 0x16602c8003000e 0x11240a284cf0671 0x11c02e806100b2 0x9c23b85ef0066))) (q (q (w 0x184202cc01f0006 0x3c17c80c903a6 0x11c23f8487009e 0x1c019800d01fe) (w 0x1643a2801b0006 0x3600f80050046 0x133402d81ad0449 0x11240a284cf0826)) (q (w 0x1d1400d813b001a 0x14011800700b2 0x11dc2f78033008e 0x3600f8003004e) (w 0x3e0d680890c59 0x6a027c1e704a2 0x13c128800b0662 0x7c00681eb03ce)))))) (q (q (q (q (q (w 0x9c01980050046 0x7e4075400d8042 0x14011800d0496 0x10c2006c033004e) (w 0x64c57540418082 0x1fdc1b88075045a 0x8c46a802511b6 0x960018047000a)) (q (w 0x3a4027cb9f0f35 0x11fc0018047008a 0x8c2438025173a 0x960018047000a) (w 0x214c07487fd0075 0x49c5ce805981d2 0x9c00280250122 0x3401980470042))) (q (q (w 0x92c16740258006 0xcc0028023004a 0x42006c027001a 0x1c0f280d10582) (w 0x2e40028031083e 0xd6420440078006 0x5c4a480d1059a 0x2e443c87e7000e)) (q (w 0x11a435883a10006 0x2352003c477133e 0x272008ca1b0c4e 0xdc4040818f0a8a) (w 0x1a2441588cb1226 0x11dc36b84690dfe 0x120c0248485090e 0x51c03680258862)))) (q (q (q (w 0x14011843100de 0x13413740318006 0x8f2019c00311b6 0x118401982f300a6) (w 0x121c008803101a2 0x8400684ed000e 0x140118003004e 0xc613888d08023)) (q (w 0x11c438981ff0075 0xc4234874f0a0a 0x32c06181108067 0x4404880d10066) (w 0x9c00684ed000e 0x4600280230006 0x18545a68053068d 0x1c00887ef0ae2))) (q (q (w 0xc013800d09da 0x1f3a008c0050046 0x2204436808d0666 0xe412189128077) (w 0x20ac46583ff08c2 0x11a437f8689004a 0x9624384770dae 0x30ec29e819316cd)) (q (w 0xec01282f30c22 0x11c4389800508fe 0x62c0018027001a 0xa342d980088077) (w 0x2f0435085dd04c2 0x34401980cb05e6 0x11a437f803b0122 0x9c00684ed000e))))) (q (q (q (q (w 0x62c00280230006 0x1e0411640098022 0x1fc430a857f00aa 0x1f8c3f785710fe6) (w 0x1fa008c4770dae 0x1f3c1ff80170072 0x220445d881b0062 0x11dc36b84690dfe)) (q (w 0x184423080f0802f 0x94179804501f6 0x14011800308fe 0x20a012c4710e26) (w 0x34455c80cb07d2 0x9404884950066 0x1e40ea813d002e 0x1c0088009071a))) (q (q (w 0xc002802309da 0x1e0138021001a 0x102004c0590121 0x2214438885b01d2) (w 0x4fa00bc003008e 0x20429281510a26 0x2b141da857f09fe 0x1b841ff806b0a8a)) (q (w 0x960ff891306e2 0x242408485002e 0x1dc00f84b10022 0x17bc36b84690dfe) (w 0x34238871308ee 0x1c0238021004e 0x11446a40098006 0x1c6a00bc005024e)))) (q (q (q (w 0x2afc0cd807d02a2 0x216c27f822d0b3e 0x9456288d71186 0x1204242801706e2) (w 0x14011847f090e 0x1b5c4cf84690dfe 0x12c400484770bde 0x1c4c0ff801f0022)) (q (w 0x11c010800d08e2 0x260138003000e 0x2404880590061 0x84013800d0022) (w 0x1e0018007008e 0x16aa004c0e90089 0xcb41e1400d9336 0x641268163147e))) (q (q (w 0x5e00380050023 0x86005840f16b5 0xc193832b113e 0x9418d8016804b) (w 0x860018020804f 0x8c0038027003d 0x93400a4027800a 0xc9c19583c3152e)) (q (w 0x23c023801f002e 0x8c0138003000e 0x56003831b000a 0x1e00a807b000d) (w 0x1417c83bd1895 0x9441074015800e 0xbfc0468418802f 0x1c00e84f30162))))))))) (q (q (q (q (q (q (w 0x14011802f004f 0x165c59f839e8067 0xf8201dc53d0896 0x12a4306803b0b06) (w 0xef400a82f908fe 0x8c01780330176 0x1429080030172 0x8200ac01f000e)) (q (w 0x8c00383d316d6 0xa0c4ca402f800a 0x2604019c187061e 0x94406e83c30926) (w 0xb60d18007005a 0x315c4c081a50065 0x19fc5f082490926 0xb600381a3005a))) (q (q (w 0x166400bc393002d 0x7c0028023000e 0x1401182510786 0x865f080208067) (w 0x8c017802d004d 0x5400f80050032 0x70427083a4805b 0xb400380050052)) (q (w 0x5600f80150042 0xccc010402d8662 0x19200ac015005a 0x25404983a907c6) (w 0x164c113806306ce 0x1bec0f184130992 0xe0c1e0827d010a 0x5dc0688429077e)))) (q (q (q (w 0x9dc27c82e9124e 0xc17584df0772 0x7c0028023000e 0xfc26382948043) (w 0xb60038be10776 0x1ac447589b104c9 0xa0c11a82cd1292 0x1bc04381770756)) (q (w 0x165425681370afa 0x8401681d916d6 0x6400e87310ab6 0x7c0028023000e) (w 0x6600a80030172 0x6419883330059 0x8243c84019803e 0x11dc084899f0fee))) (q (q (w 0x10c42438202803b 0x1fdc10183f28043 0x125408486d708c2 0x5a00ec477003a) (w 0x1401180070b1a 0x3140114017803e 0x64013402f800a 0xbc00f802d0662)) (q (w 0xf8200cc0150032 0x13dc25483a50b26 0xbcc013c007000a 0xee00f8019000a) (w 0xbc01382f90059 0xec013c01f000a 0xd200cc0150032 0x1eec00940218042))))) (q (q (q (q (w 0x2ae400280230802 0x5400180b9003a 0x1c01080d10772 0x4e00180b9000a) (w 0xd4243882b0085 0x862588007003b 0xbe001801f0172 0xc440c81a10079)) (q (w 0xbdc243824907ee 0x1401188d51436 0x1c284852d0172 0x7c00c847712d6) (w 0x1c201dc0150006 0x9441e18567171a 0x80201fc0030172 0x232c44483ff0116))) (q (q (w 0x12c434584870d12 0xec01f80b906e2 0x11dc36b84710e26 0x34400383b90006) (w 0x6400f8013005e 0x1060028023002a 0x21c421e808b018d 0x14142d483f9019e)) (q (w 0x1254224827111c6 0x12c401f80410196 0x25ac2f786d70172 0x1c4c234874f08ee) (w 0xec001801f08e2 0xbc06880070772 0x1401180150032 0xee401940138026)))) (q (q (q (w 0x15c420080d10ee2 0x1fbc24382190aaa 0x1400380130fee 0x4e00a80030172) (w 0x5142d483f90739 0x217c04684950892 0x212c42988491336 0x742f7896b01d2)) (q (w 0x2e4258800708ee 0x4c00a8003003e 0x51a009c01306aa 0x7604284f11322) (w 0xf4018847f09ed 0x5400c85090a5a 0xbcc493801f000e 0xbe00280230026))) (q (q (w 0xeec0c980710a3d 0x406886a10592 0x12c401181ff005e 0x1417980030172) (w 0x1b5c003850909f6 0x64238871308ee 0x60098015003e 0xeac0a381d71321)) (q (w 0x10042bf83ef00de 0x1b5c00d87710cae 0x18543658477003a 0xc05c80010fde) (w 0x64284852d09f6 0x249c00f8007002a 0x14011801305e6 0x51420985488003)))))) (q (q (q (q (q (w 0x2e40038005068a 0x423b85ef0a12 0x4c00a80190006 0x114c26485468003) (w 0x4e003817702e6 0x4c077844f0409 0xc14081e516a6 0x7c0028023000e)) (q (w 0x22243c080648027 0x2044cd8487015a 0xc0c0038431006a 0xc02383a10d6e) (w 0x108a00ac0010026 0x113c142805f0a62 0x13143ff852f084e 0x9444ec81a50b72))) (q (q (w 0x2c41fb8401023e 0x212c4cd800d092a 0x8c003801501d2 0xc023801f000a) (w 0x4c1aa80010026 0x7dc21840158002 0x1400480228033 0x260018013008e)) (q (w 0x26004847f0069 0xc00980470032 0x2d6200cc0150002 0x924043805707b6) (w 0x1c0ea83e91716 0x7600f80050046 0x7401a847f009d 0x240018013008e)))) (q (q (q (w 0xc00980470032 0x12a004c0150002 0x58424a86d70072 0x1de40fb84011542) (w 0x6607487fd10a6 0x11fc1d282170b55 0x212c00c801d009e 0x14011800901d2)) (q (w 0x40018013008e 0x11fc0144009802a 0x8c0048051092a 0x54003801f000a) (w 0x8544c4802a8013 0x4c02380050046 0x5c00c40158006 0x360018047001a))) (q (q (w 0x26c420086ff04a9 0x5200bc09f0ef2 0x4c42f8857001a 0x142401b879a801b) (w 0x215c00b801d001a 0x11c003884b10be 0x2400180010026 0x24010801e801b)) (q (w 0x4c023800d01d2 0x4c1aa80030002 0x10042d8400d8002 0x5604f87791362) (w 0x1e6a00bc013004d 0x5c00e8509094e 0x1442b8345002a 0xc0048047000e))))) (q (q (q (w 0x5600680010026 0x5407483450069 0x240238007000a 0x3400080130006) (w 0x541a28068802b 0x4c0048007000a 0x8a000c00d0002 0x400f80050022)) (q (w 0x4012831b000f 0x1e6c13781c48013 0xc9c19584251436 0x23c0018009008e) (w 0x3a001c0070002 0xcac1ad800b005a 0xc039801b064e 0x23c00f80050046))) (w 0x418d80090002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h84 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3985,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1114 82),(R u48 (R u39 Z2020 39) 48),(R Z3093 u59 59)⟩,⟨⟨(R u39 Z318 39),Z4073,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1274,(R u48 Z2224 48),Z3525⟩,⟨Z565,(R Z1446 u84 84),Z2511,Z3760⟩,⟨(R u18 Z896 18),(R (R Z1795 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),Z2083,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,(R u94 (R u82 Z1325 82) 94),Z2257,Z3582⟩,⟨Z621,(R u94 Z1534 94),Z2594,Z3800⟩,⟨Z960,(R u98 Z1837 98),Z2859,Z3925⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4029,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1200,(R u34 Z2128 34),Z3339⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,(R u111 Z2303 111),Z3637⟩,⟨Z664,(R u94 Z1643 94),Z2653,Z3837⟩,⟨Z1025,Z1898,Z2921,Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4050,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2179,Z3463⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,Z1411,(R u126 Z2363 126),Z3716⟩,⟨Z817,(R u98 Z1739 98),(R Z2699 u84 84),Z3881⟩,⟨Z1064,(R u98 Z1944 98),(R Z2990 u62 62),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),(R u48 Z2031 48),Z3112⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4077,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1283,(R u48 Z2230 48),Z3542⟩,⟨Z598,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2537 u97 97),Z3764⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R Z2778 u62 62),Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,Z2096,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1334 82),Z2269,Z3594⟩,⟨Z628,(R u126 (R u94 Z1539 94) 126),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R Z964 u84 84),Z1850,(R Z2883 u55 55),Z3932⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4034,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R u98 Z2148 98),Z3375⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,(R (R Z1392 u95 95) u123 123),(R u111 Z2315 111),Z3651⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2664,Z3848⟩,⟨Z1038,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z276,Z4057,Z276,Z276⟩,Z1248,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨Z531,Z1421,(R Z2377 u112 112),Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z1072,(R u39 Z1959 39),Z2995,(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2059 u103 103) u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z384,Z4088,Z384,Z384⟩,(R u18 Z1290 18),(R u48 Z2236 48),Z3559⟩,⟨Z613,(R u94 Z1479 94),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u34 Z1813 34),Z2783,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,Z2109,Z3321⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1349,Z2276,Z3614⟩,⟨Z633,(R u126 (R u94 Z1545 94) 126),Z2630,Z3817⟩,⟨(R u18 Z972 18),(R u39 Z1866 39),Z2904,Z3936⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u98 Z2157 98),Z3417⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1398,(R u48 Z2330 48),Z3680⟩,⟨Z719,(R u34 Z1720 34),Z2673,Z3860⟩,⟨Z1046,(R u34 Z1917 34),Z2948,Z3956⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4061,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1260,(R u111 Z2201 111),Z3495⟩,⟨Z542,Z1427,(R u48 Z2452 48),Z3733⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1763 39),Z2732,(R Z3897 u79 79)⟩,⟨(R u18 Z1083 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u126 Z3003 126),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4003,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1161,Z2070,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,(R u82 Z1316 82),(R u48 Z2242 48),Z3575⟩,⟨Z617,(R u94 Z1529 94),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨Z936,(R u98 Z1827 98),(R u126 Z2794 126),Z3921⟩⟩,⟨⟨⟨Z147,Z4024,Z147,Z147⟩,Z1192,Z2117,Z3328⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨Z651,(R (R Z1628 u30 30) u31 31),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u18 Z982 18),Z1877,(R (R Z2910 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4045,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1228,Z2166,Z3456⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,Z1403,(R u48 Z2344 48),Z3688⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2690,Z3866⟩,⟨Z1053,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4068,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1267,(R u111 Z2209 111),Z3506⟩,⟨Z554,Z1436,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3741⟩,⟨(R u18 Z887 18),Z1780,(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u48 (R u39 Z2013 39) 48),Z3071,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3986,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1115 82),(R u39 Z2021 39),(R Z3094 u59 59)⟩,⟨⟨(R u39 Z320 39),Z4074,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1277,Z2226,Z3536⟩,⟨Z575,Z1447,Z2512,Z3761⟩,⟨(R u18 Z898 18),(R (R Z1798 u97 97) u103 103),Z2753,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),Z2088,(R u63 Z3271 63)⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,(R u82 Z1329 82),Z2258,Z3589⟩,⟨Z622,(R u126 (R u94 Z1535 94) 126),Z2597,Z3801⟩,⟨Z961,(R u98 Z1838 98),Z2872,Z3926⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4030,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1202,(R u34 Z2132 34),Z3341⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,(R Z1388 u95 95),(R u111 Z2304 111),Z3639⟩,⟨(R Z666 u79 79),(R (R Z1657 u95 95) u128 128),Z2654,Z3841⟩,⟨Z1027,(R (R Z1900 u97 97) u103 103),Z2922,Z3946⟩⟩,⟨⟨⟨Z244,Z4051,Z244,Z244⟩,Z1236,(R (R Z2191 u47 47) u59 59),Z3464⟩,⟨Z528,Z1412,(R u126 Z2365 126),Z3719⟩,⟨Z820,(R u98 Z1740 98),Z2700,Z3882⟩,⟨Z1065,(R u98 Z1948 98),(R Z2991 u62 62),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2053,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4081,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1285,Z2231,Z3543⟩,⟨Z603,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2538 u97 97),Z3765⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R Z2779 u62 62),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1185,Z2097,Z3317⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,(R Z2270 u112 112),Z3595⟩,⟨Z630,(R u94 Z1540 94),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R Z966 u84 84),Z1852,(R Z2884 u55 55),Z3933⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4035,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R u98 Z2151 98),Z3395⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,(R (R Z1393 u95 95) u123 123),(R u111 Z2317 111),Z3654⟩,⟨Z680,(R u34 (R u1 Z1669 1) 34),Z2665,Z3849⟩,⟨Z1039,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,Z1251,(R u111 Z2197 111),Z3489⟩,⟨Z534,Z1423,(R u127 (R u111 Z2420 111) 127),Z3725⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1751 39),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨Z1074,(R u39 Z1962 39),(R u126 Z2997 126),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3998,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1153 u31 31) u55 55),Z2064,(R u126 Z3220 126)⟩,⟨⟨Z391,Z4091,Z391,Z391⟩,(R u18 Z1297 18),Z2239,Z3560⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨Z917,(R u34 Z1814 34),(R u126 Z2787 126),Z3918⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,(R Z2112 u97 97),Z3323⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3616⟩,⟨Z634,(R u126 (R u94 Z1546 94) 126),Z2636,Z3823⟩,⟨(R u18 Z973 18),(R u39 Z1867 39),(R (R Z2906 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4042,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1222,(R u98 Z2158 98),Z3422⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,Z1399,(R u48 Z2331 48),Z3683⟩,⟨Z735,(R u34 Z1721 34),Z2678,Z3861⟩,⟨Z1048,(R u34 Z1922 34),Z2958,Z3957⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4062,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1262,(R u111 Z2203 111),Z3496⟩,⟨Z546,Z1430,(R u48 (R Z2456 u47 47) 48),Z3735⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1764 39),Z2733,Z3898⟩,⟨(R u18 Z1088 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u126 Z3004 126),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1167,Z2076,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,(R u94 (R u82 Z1319 82) 94),Z2247,Z3577⟩,⟨Z618,(R u126 (R u94 Z1530 94) 126),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z937,(R u98 Z1828 98),Z2795,Z3922⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4026,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1196,(R u34 Z2119 34),Z3333⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z653,(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨(R u18 Z983 18),Z1886,(R Z2911 u128 128),Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1229 u84 84),Z2170,Z3458⟩,⟨⟨Z519,Z4160,Z519,Z519⟩,Z1404,(R Z2354 u62 62),Z3697⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R Z2695 u84 84),Z3868⟩,⟨Z1058,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z314,Z4069,Z314,Z314⟩,Z1268,(R u111 Z2214 111),Z3517⟩,⟨Z558,Z1439,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3745⟩,⟨(R u18 Z891 18),Z1782,(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨(R u82 Z1108 82),(R u39 Z2014 39),Z3087,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3987,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u94 (R u82 Z1119 82) 94),(R u48 Z2025 48),(R Z3096 u59 59)⟩,⟨⟨Z329,Z4075,Z329,Z329⟩,Z1280,(R u48 Z2228 48),Z3538⟩,⟨Z581,Z1464,Z2513,Z3762⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,Z2756,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),Z2089,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u1 Z415 1),Z4119,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u94 (R u82 Z1331 82) 94),Z2259,Z3591⟩,⟨Z624,(R u126 (R u94 Z1536 94) 126),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨Z962,(R u98 Z1839 98),(R Z2880 u55 55),Z3929⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,Z1205,(R u34 Z2134 34),Z3352⟩,⟨⟨(R Z483 u2 2),Z4146,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3641⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1663 1) 34),Z2655,Z3843⟩,⟨Z1032,(R (R Z1901 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4054,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1242,(R (R Z2193 u47 47) u59 59),Z3465⟩,⟨Z529,Z1413,(R u126 Z2374 126),Z3721⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1742 98),Z2710,Z3883⟩,⟨Z1069,(R u98 Z1949 98),(R u126 Z2992 126),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1130,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4083,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1286,Z2233,Z3545⟩,⟨Z605,(R (R Z1473 u31 31) u61 61),(R Z2539 u97 97),Z3773⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),(R u126 Z2781 126),Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1186,Z2102,Z3318⟩,⟨⟨(R u1 Z423 1),Z4125,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1343,(R Z2271 u112 112),Z3596⟩,⟨Z631,(R u126 (R u94 Z1541 94) 126),Z2623,Z3810⟩,⟨(R Z967 u84 84),(R u39 Z1854 39),Z2897,Z3934⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1216,(R u98 Z2152 98),Z3397⟩,⟨⟨Z501,Z4150,Z501,Z501⟩,Z1394,(R Z2327 u125 125),Z3661⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1714 34),Z2670,Z3854⟩,⟨Z1043,(R u34 Z1911 34),Z2946,Z3954⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4059,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1254,Z2198,Z3491⟩,⟨Z536,Z1424,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3726⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1752 39),(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨Z1076,(R u39 Z1965 39),(R u126 Z2998 126),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4001,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),Z2065,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z395,Z4093,Z395,Z395⟩,(R u18 Z1302 18),(R u48 Z2240 48),Z3572⟩,⟨Z615,(R u94 Z1527 94),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z926,Z1824,(R u126 Z2788 126),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,(R Z2114 u97 97),Z3325⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2283,Z3618⟩,⟨Z637,(R u94 Z1547 94),(R (R Z2641 u119 119) u123 123),Z3826⟩,⟨(R u18 Z974 18),(R u39 Z1868 39),(R (R Z2907 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4043,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1223,(R u98 Z2160 98),Z3424⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,Z1400,(R u48 Z2333 48),Z3684⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1723 34),Z2679,Z3862⟩,⟨Z1051,(R u34 Z1923 34),(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z308,Z4063,Z308,Z308⟩,Z1264,Z2205,Z3503⟩,⟨Z547,Z1432,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3738⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1765 39),Z2736,Z3899⟩,⟨(R u18 Z1089 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3007,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2077,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,(R u82 Z1322 82),Z2252,Z3578⟩,⟨Z619,(R u94 Z1532 94),(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z938,(R u98 Z1829 98),(R u126 Z2799 126),Z3923⟩⟩,⟨⟨⟨Z172,Z4027,Z172,Z172⟩,Z1197,(R u34 Z2122 34),Z3335⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨Z654,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2647,Z3832⟩,⟨(R u18 Z985 18),Z1887,Z2912,Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4047,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1231 u84 84),Z2172,Z3460⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,Z1406,(R u126 Z2361 126),Z3703⟩,⟨Z814,(R u98 Z1736 98),(R Z2696 u84 84),Z3875⟩,⟨Z1059,(R u98 Z1942 98),Z2965,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4071,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1271,(R Z2220 u123 123),Z3521⟩,⟨(R Z560 u79 79),(R Z1441 u84 84),Z2488,Z3756⟩,⟨(R u18 Z893 18),Z1792,(R (R Z2750 u119 119) u125 125),Z3903⟩,⟨(R u82 Z1109 82),(R u48 (R u39 Z2016 39) 48),Z3091,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3988,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u48 Z2028 48),Z3111⟩,⟨⟨Z332,Z4076,Z332,Z332⟩,Z1282,(R u48 Z2229 48),Z3540⟩,⟨Z597,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2525,Z3763⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),Z2757,Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2093,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u94 (R u82 Z1332 82) 94),Z2265,Z3593⟩,⟨Z626,(R u94 Z1538 94),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z963,(R u98 Z1841 98),(R Z2881 u55 55),Z3930⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1210,(R u98 Z2145 98),Z3353⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R (R Z1390 u95 95) u123 123),(R u111 Z2313 111),Z3644⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1666 1) 34),Z2656,Z3847⟩,⟨Z1037,Z1905,(R (R Z2934 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,Z1247,(R (R Z2195 u47 47) u59 59),Z3467⟩,⟨Z530,Z1418,(R u126 Z2375 126),Z3722⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2719,Z3884⟩,⟨Z1070,(R u98 Z1950 98),Z2994,(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1135,(R (R Z2058 u103 103) u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z378 u16 16),Z4087,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1288,(R u48 Z2235 48),Z3546⟩,⟨Z612,(R u94 Z1478 94),Z2541,Z3774⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),Z2782,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,Z2106,Z3319⟩,⟨⟨(R u1 Z424 1),Z4126,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1344,(R Z2275 u112 112),Z3613⟩,⟨Z632,(R u126 (R u94 Z1542 94) 126),Z2624,Z3813⟩,⟨(R u18 Z971 18),(R u39 Z1855 39),Z2898,Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1217,(R u98 Z2154 98),Z3399⟩,⟨⟨(R Z510 u66 66),Z4153,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1395,Z2329,Z3670⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1715 34),Z2671,Z3858⟩,⟨Z1044,(R u34 Z1916 34),Z2947,Z3955⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,Z1256,Z2200,Z3493⟩,⟨Z541,Z1426,(R u48 Z2446 48),Z3729⟩,⟨(R u18 (R u1 Z840 1) 18),Z1754,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u18 Z1077 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3001,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1155 u31 31) u55 55),Z2067,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z396,Z4095,Z396,Z396⟩,(R u18 Z1303 18),(R u48 Z2241 48),Z3574⟩,⟨Z616,(R u94 Z1528 94),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨Z935,(R u98 Z1826 98),(R u126 Z2793 126),Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,(R Z2115 u97 97),Z3327⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3619⟩,⟨Z643,Z1606,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u18 Z981 18),Z1872,(R (R Z2909 u119 119) u128 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,(R u98 Z2163 98),Z3445⟩,⟨⟨Z517,Z4158,Z517,Z517⟩,Z1401,(R u48 Z2342 48),Z3686⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1724 34),Z2681,Z3864⟩,⟨Z1052,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4065,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1265,(R u111 Z2207 111),Z3505⟩,⟨Z548,Z1433,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,Z2745,Z3900⟩,⟨(R u82 Z1103 82),Z2011,Z3015,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2080,(R u63 Z3269 63)⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,(R u82 Z1323 82),Z2253,Z3579⟩,⟨Z620,(R u126 (R u94 Z1533 94) 126),(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z940,(R u98 Z1836 98),Z2802,Z3924⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,Z1199,(R u34 Z2125 34),Z3337⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z663,(R (R Z1631 u16 16) u31 31),Z2652,Z3835⟩,⟨Z1023,Z1888,Z2920,Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1234 u84 84),Z2174,Z3462⟩,⟨⟨Z524,Z4163,Z524,Z524⟩,Z1407,Z2362,Z3706⟩,⟨Z815,(R u98 Z1737 98),(R Z2697 u84 84),Z3880⟩,⟨Z1063,(R u98 Z1943 98),Z2969,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z317,Z4072,Z317,Z317⟩,Z1273,Z2223,Z3524⟩,⟨(R Z564 u79 79),(R Z1442 u84 84),Z2499,Z3758⟩,⟨(R u18 Z894 18),(R (R Z1794 u97 97) u103 103),(R Z2751 u125 125),Z3904⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u48 (R u39 Z2019 39) 48),(R Z3092 u59 59),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
