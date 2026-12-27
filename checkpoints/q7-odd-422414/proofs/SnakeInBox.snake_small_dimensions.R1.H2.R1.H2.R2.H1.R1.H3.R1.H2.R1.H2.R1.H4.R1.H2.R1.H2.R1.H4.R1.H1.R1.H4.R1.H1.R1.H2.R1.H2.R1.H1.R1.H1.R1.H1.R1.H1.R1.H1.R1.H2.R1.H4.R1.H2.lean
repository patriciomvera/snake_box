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
private def s2082397 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 1540279456911474710) (lf 3309867)) (node (lf 25840603750411) (lf 101717107957911) (lf 6241853521) (lf 3244381)) (node (lf 118209782161559) (lf 1630279) (lf 129758144512202) (lf 100065222246416)) (node (lf 106113677893777) (lf 5436432455) (lf 136905641238745) (lf 15435874339))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 26941189365777) (lf 8120901719) (lf 3522871)) (node (lf 114909770817677) (lf 66524816023577) (lf 16242229475) (lf 3178857)) (node (lf 7969714099905612644488) (lf 5973286983) (lf 70926084186217) (lf 100065759117336)) (node (lf 56628003266567) (lf 7583965201) (lf 1056881) (lf 136351119769646))) (node (node (lf 900803498022609030) (lf 16174686353) (lf 1117012018962530504) (lf 3195205)) (node (lf 10403111059) (lf 172627285393434) (lf 127558852821158) (lf 3506545)) (node (lf 50029859659795) (lf 8560262142083443769480) (lf 64329148424243) (lf 102265050841116)) (node (lf 1515687) (lf 102157552558725185994768402) (lf 3211529) (lf 12483076154))) (node (node (lf 13624369291) (lf 102266796662930) (lf 6241869909) (lf 3162451)) (node (lf 30238247673875) (lf 12953526433) (lf 136905372803273) (lf 3539321)) (node (lf 51129237069837) (lf 6241755211) (lf 13724918087123332661300) (lf 548894)) (node (lf 58827026554891) (lf 5973385237) (lf 3359007) (lf 14630469699)))) (node (node (node (node (lf 9799024774) (lf 15704342629) (lf 9799024774) (lf 9799024774)) (lf 1360113478899417126) (lf 119311441748167) (lf 3457327)) (node (lf 3154370575) (lf 101167352135830) (lf 193520221225040) (lf 3473761)) (node (lf 963853893275631750) (lf 6912925767) (lf 129207784521898) (lf 117657408552976)) (node (lf 105563922071696) (lf 183623811153934) (lf 136905573990584) (lf 16643981347))) (node (node (lf 11208417415) (lf 35737416605713) (lf 5973385241) (lf 3440955)) (node (lf 7674638256168252850316) (lf 136902151184567) (lf 893029) (lf 3359083)) (node (lf 7969822190145161560200) (lf 7047159881) (lf 13577380161132188794928) (lf 117657945423896)) (node (lf 10847144912192639614982) (lf 114912656949392) (lf 3187075) (lf 117659958689846))) (node (node (lf 2885804043) (lf 63225878454323) (lf 51133398278219) (lf 3342661)) (node (lf 14161436819) (lf 12550824091) (lf 1908841) (lf 3424627)) (node (lf 50031738707987) (lf 7181393995) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 1450121) (lf 133605361361107) (lf 3375377) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 3825639475) (lf 6241820701) (lf 3424599)) (node (lf 47832447000599) (lf 614467) (lf 1117024664621465800) (lf 3359103)) (node (lf 10537361557) (lf 7315628109) (lf 16712114389) (lf 15435874334)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 3490079) (lf 16241279043)))) (node (node (node (node (lf 2617319431) (lf 128658296356966) (lf 2617319431) (lf 2617319431)) (lf 97318524477583) (lf 119311441649815) (lf 3162419)) (node (lf 95667109314694) (lf 35737953558581) (lf 1585337443753328720) (lf 3162467)) (node (lf 10330573028832560988168) (lf 127008023060679) (lf 13429720636300764741676) (lf 128652524994576)) (node (lf 811043) (lf 663629) (lf 2007277) (lf 11677491246))) (node (node (lf 1122313) (lf 12953460911) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 1812127763) (lf 12953526425) (lf 57731273252903) (lf 3539307)) (node (lf 32437673631771) (lf 14564270279) (lf 132507057660081) (lf 128653061865496)) (node (lf 12282290311) (lf 50033618231379) (lf 3293443) (lf 128655075131446))) (node (node (lf 5033517067) (lf 63225878437907) (lf 1558296054712647754) (lf 3162443)) (node (lf 29139004497941) (lf 1532061) (lf 66528037642313) (lf 3277173)) (node (lf 120407060603019) (lf 129207314784459) (lf 133605898215603) (lf 131951865233436)) (node (lf 1908873) (lf 981902380739747986) (lf 3162391) (lf 119859653066816))) (node (node (lf 1171471) (lf 1499191) (lf 121510733455517) (lf 3178841)) (node (lf 47830836371463) (lf 827465) (lf 1630362445917470794) (lf 3473791)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 66528306077785) (lf 16643981342)) (node (lf 129205167022219) (lf 14564368533) (lf 3227941) (lf 126458199326806)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 972895731106496662) (lf 3408183)) (node (lf 10035389090457605750792) (lf 66524816023607) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 101715631349911) (lf 126457260597382) (lf 15906726093) (lf 85772107743256)) (node (lf 827445) (lf 663569) (lf 3129472) (lf 126455514972206))) (node (node (lf 10268778631) (lf 132504104607919) (lf 119311441666201) (lf 3506497)) (node (lf 5570256915) (lf 1116998273120780440) (lf 1612345298024710182) (lf 3285391)) (node (lf 32437539397643) (lf 15638077641) (lf 132506722107568) (lf 10469228572)) (node (lf 127005875364007) (lf 63228026216531) (lf 3482023) (lf 105565599039546))) (node (node (lf 10403045515) (lf 102816619585683) (lf 14698569931) (lf 3440975)) (node (lf 116558702747794) (lf 1441222253865271344) (lf 132506789404873) (lf 3375481)) (node (lf 981870491076804746) (lf 119860459298954) (lf 133605831098546) (lf 11677319198)) (node (lf 58827026571307) (lf 5973385299) (lf 3375389) (lf 131954281152576))) (node (node (lf 1140973575) (lf 1396146674501828646) (lf 14832738461) (lf 3391835)) (node (lf 100615582834835) (lf 1679561) (lf 130307900334283) (lf 85771570872336)) (node (lf 157232243326990) (lf 15906611405) (lf 13872528070710125199448) (lf 12885426211)) (node (lf 3288703019) (lf 1761367) (lf 3260711) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 1540279456911376406) (lf 3359023)) (node (lf 2080497675) (lf 100617327796375) (lf 8657805393) (lf 3318163)) (node (lf 118209782145171) (lf 5839069255) (lf 129758144512170) (lf 102264245534736)) (node (lf 106113677861009) (lf 5436432399) (lf 136905641107641) (lf 15704342563))) (node (node (lf 10134610055) (lf 35737416622097) (lf 5973401625) (lf 3211577)) (node (lf 6493974569610265067656) (lf 11511308765289750364184) (lf 16242262243) (lf 3211625)) (node (lf 7969822190145161576596) (lf 7047028807) (lf 62129722695729) (lf 102264782405656)) (node (lf 56628540137479) (lf 132505178579089) (lf 8657969217) (lf 102266795671606))) (node (node (lf 1138699) (lf 132504104607889) (lf 977398781112287384) (lf 3227973)) (node (lf 12013723795) (lf 172627285327898) (lf 1044962122311188646) (lf 3539313)) (node (lf 32437673615371) (lf 1663051) (lf 1666395641519816786) (lf 105563585773596)) (node (lf 1368201) (lf 102158438002440724053245970) (lf 3227913) (lf 126456320278586))) (node (node (lf 13624500363) (lf 133053390700723) (lf 6241869901) (lf 3277139)) (node (lf 17044108140551) (lf 12953460897) (lf 16712081641) (lf 3187075)) (node (lf 1279072873654468628) (lf 7315497035) (lf 16712114419) (lf 14362001438)) (node (lf 58827831861259) (lf 7852499029) (lf 3408159) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 16107044965) (lf 1105927) (lf 1105927)) (lf 1360113478899417102) (lf 119311441748119) (lf 3506479)) (node (lf 96216999387275) (lf 101167352037526) (lf 193522637176920) (lf 3490145)) (node (lf 963870385950048390) (lf 5839052807) (lf 1941613) (lf 119856431841296)) (node (lf 319523) (lf 183623811121166) (lf 136904768684216) (lf 100067235512366))) (node (node (lf 13355901063) (lf 62126769446957) (lf 8120901705) (lf 3473723)) (node (lf 7674638256168252850312) (lf 12416639129) (lf 958565) (lf 3391851)) (node (lf 1269787) (lf 5973286921) (lf 13577380161131920359472) (lf 119856968712216)) (node (lf 12282355879) (lf 131955422757008) (lf 3195139) (lf 119858981978166))) (node (node (lf 5033287691) (lf 32439284424723) (lf 51133398278171) (lf 3211591)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 66528037642343) (lf 3473779)) (node (lf 50031738707979) (lf 6107521035) (lf 134706483716307) (lf 10469810204)) (node (lf 1908913) (lf 120410953375891) (lf 3457297) (lf 136351925076026))) (node (node (lf 112710479093899) (lf 7852171315) (lf 6241755165) (lf 3473751)) (node (lf 30238650327059) (lf 680003) (lf 1925227) (lf 3383707)) (node (lf 10537361549) (lf 6241755149) (lf 136355885498580) (lf 15704342558)) (node (lf 102816082649227) (lf 14295916693) (lf 3522847) (lf 16643981379)))) (node (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 792729753094504590) (lf 14430134471) (lf 3277107)) (node (lf 1187857) (lf 31339772813337) (lf 1859683) (lf 3309923)) (node (lf 101715094462613) (lf 127007083520135) (lf 13429734148748914294828) (lf 131951059927056)) (node (lf 434211) (lf 663625) (lf 2007261) (lf 117659421818926))) (node (node (lf 1188989885655097350) (lf 11879702673) (lf 136903762043093) (lf 3375425)) (node (lf 3422740499) (lf 16711688377) (lf 1612345848116297798) (lf 3178861)) (node (lf 50029859676187) (lf 15638012103) (lf 132506990739664) (lf 131951596797976)) (node (lf 15503646887) (lf 63227757764691) (lf 3326211) (lf 131953610063926))) (node (node (lf 9597722763) (lf 92484965266054652776169490) (lf 1558296054712647706) (lf 3244363)) (node (lf 46731190542357) (lf 1581213) (lf 13282160193960349040712) (lf 3309941)) (node (lf 120409073868947) (lf 120410282221707) (lf 134156727894226) (lf 133051376877596)) (node (lf 1044936280432230536) (lf 1089988771796639890) (lf 3211543) (lf 12885729344))) (node (node (lf 25839664226315) (lf 31339772796967) (lf 14832853197) (lf 3211609)) (node (lf 47832447049751) (lf 696397) (lf 1630362445917470762) (lf 3506559)) (node (lf 17044242358287) (lf 13758980237) (lf 66528305946681) (lf 11677319203)) (node (lf 102266259726474) (lf 16443482325) (lf 3309861) (lf 128657222615126)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 1777753) (lf 3424567)) (node (lf 79724190736521) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 119307817394327) (lf 126458200121478) (lf 16175177933) (lf 10200793112)) (node (lf 1315106070263595042) (lf 7583965201) (lf 8658034801) (lf 128654538260526))) (node (node (lf 10268844169) (lf 132503030849681) (lf 136903762043033) (lf 3522881)) (node (lf 10134659219) (lf 1531963) (lf 128108608643271) (lf 3375473)) (node (lf 50029725442059) (lf 14027399305) (lf 1085497268139327664) (lf 10469269532)) (node (lf 127005338427527) (lf 50033618214931) (lf 3514795) (lf 12482797626))) (node (node (lf 11476787339) (lf 133603213631667) (lf 14698504347) (lf 3457359)) (node (lf 116558702772373) (lf 175930450911288) (lf 16175145191) (lf 3424633)) (node (lf 981886983818403986) (lf 128656552321162) (lf 2007157) (lf 12214255646)) (node (lf 58827831877675) (lf 6241820755) (lf 3391773) (lf 133053792796736))) (node (node (lf 25840603766799) (lf 1396146674501828630) (lf 995415378645057692) (lf 3473755)) (node (lf 118207768879251) (lf 1745097) (lf 130307900334251) (lf 9663922192)) (node (lf 1288046537603203086) (lf 14832738445) (lf 13872528070710125199416) (lf 14362001443)) (node (lf 3020251149) (lf 48934106587159) (lf 3309863) (lf 14630559834))))) (node (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 1540278906820018198) (lf 3408175)) (node (lf 25840603750407) (lf 828762948696850582) (lf 8657772625) (lf 3375457)) (node (lf 118209782145159) (lf 6912811079) (lf 129758144315562) (lf 105562780467216)) (node (lf 88521156264080) (lf 5436399631) (lf 136905574121688) (lf 16107044899))) (node (node (lf 11208351879) (lf 62126769446959) (lf 66526426882073) (lf 3359035)) (node (lf 7674566190327676371080) (lf 12953526455) (lf 827491) (lf 3309929)) (node (lf 7969822186296669536392) (lf 5973352521) (lf 13577380161132188991568) (lf 105563317338136)) (node (lf 10846928735012479320070) (lf 132505178546321) (lf 1056833) (lf 105565330604086))) (node (node (lf 1006739467) (lf 1466419) (lf 1117012018828214424) (lf 3260741)) (node (lf 14161207443) (lf 1414162721943142426) (lf 127558852591782) (lf 3359091)) (node (lf 50029859659787) (lf 6107537483) (lf 1666395641519816754) (lf 10469531676)) (node (lf 1908903) (lf 102158438020455122562727954) (lf 3326217) (lf 128655343566906))) (node (node (lf 7453250302387237781643) (lf 133053122240658) (lf 6241869853) (lf 3342675)) (node (lf 30238650343447) (lf 106115221553312) (lf 16175145161) (lf 3219847)) (node (lf 1279072873654468620) (lf 6241787981) (lf 136905641320661) (lf 14630469662)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 3440927) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 16241279077) (lf 1006706695) (lf 1006706695)) (lf 1360113478899384334) (lf 14564384967) (lf 3522863)) (node (lf 96216999387271) (lf 100617260679318) (lf 193522637176912) (lf 3514795)) (node (lf 1253401) (lf 6912794631) (lf 62129722712141) (lf 9664503824)) (node (lf 352291) (lf 183623408467982) (lf 1121530463204868280) (lf 102266258800686))) (node (node (lf 13356032135) (lf 62126769446929) (lf 5973286937) (lf 3506491)) (node (lf 7674638256168252833928) (lf 16711622839) (lf 1892455) (lf 3457387)) (node (lf 17044376608787) (lf 99135754527527676485877768) (lf 132507057856721) (lf 10201374744)) (node (lf 11745419399) (lf 131955422724240) (lf 3227907) (lf 12214640694))) (node (node (lf 2885902347) (lf 63225878470707) (lf 51133398212635) (lf 3342663)) (node (lf 1220629) (lf 12953542813) (lf 62129454243913) (lf 3539315)) (node (lf 85232590957988797898440714) (lf 7181262859) (lf 134706483716275) (lf 126454307012636)) (node (lf 1515657) (lf 133605092909203) (lf 3490065) (lf 12885450816))) (node (node (lf 85771571798154) (lf 3825639445) (lf 12839352759550854397980) (lf 3490135)) (node (lf 47830836371475) (lf 811075) (lf 59930564976683) (lf 3408255)) (node (lf 10805813397) (lf 14027432139) (lf 2039929) (lf 16107044894)) (node (lf 129205167055019) (lf 14832836821) (lf 3178789) (lf 119861129461846)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 14430134423) (lf 3309875)) (node (lf 10035389073414974177288) (lf 66524279136309) (lf 63229100089443) (lf 3342691)) (node (lf 119307280507029) (lf 127008023044231) (lf 16175177963) (lf 133050571571216)) (node (lf 434221) (lf 7583965257) (lf 1941725) (lf 119858445107246))) (node (node (lf 84122371432583) (lf 16174686383) (lf 119311441764505) (lf 3440961)) (node (lf 5570224147) (lf 136902151184537) (lf 1612345848116297766) (lf 3244397)) (node (lf 32437539397651) (lf 13490512009) (lf 132506990739632) (lf 133051108442136)) (node (lf 15503515783) (lf 47834460741651) (lf 3350935) (lf 133053121708086))) (node (node (lf 11476770955) (lf 92487031301390908245950482) (lf 1558296054712582170) (lf 3342667)) (node (lf 86321931657363) (lf 12886425756) (lf 13282196226605860028488) (lf 3342709)) (node (lf 120409073868939) (lf 129206375243915) (lf 134156727894194) (lf 136349911810076)) (node (lf 1400875) (lf 1089990970819895442) (lf 3490073) (lf 126456722931776))) (node (node (lf 1140973579) (lf 31339772796951) (lf 14832853149) (lf 3277145)) (node (lf 84023517438318590189256710) (lf 827469) (lf 1630362445917274154) (lf 3539327)) (node (lf 157232243359766) (lf 14832771277) (lf 70926621024313) (lf 12214255651)) (node (lf 128654538793098) (lf 16443416725) (lf 3326245) (lf 131955757547606)))) (node (node (node (node (lf 4764917767) (lf 133057014022256) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 5973401685) (lf 3473719)) (node (lf 88520417992841) (lf 35737953542169) (lf 133606435250403) (lf 3506535)) (node (lf 119307280507017) (lf 1646665) (lf 131957302051020) (lf 10200834072)) (node (lf 1368103) (lf 7583965261) (lf 1056889) (lf 131953073193006))) (node (node (lf 110511187435657) (lf 12953460881) (lf 136903762026649) (lf 3547567)) (node (lf 12013707411) (lf 32439015923739) (lf 127008828350631) (lf 3457393)) (node (lf 50031738724379) (lf 15638143177) (lf 1990771) (lf 95667980976156)) (node (lf 127005875298439) (lf 63227757748243) (lf 3547567) (lf 117660227125306))) (node (node (lf 13624270987) (lf 133602945163411) (lf 990912328639266970) (lf 3490127)) (node (lf 1237015) (lf 175930450911280) (lf 136904835915977) (lf 3449251)) (node (lf 981886983818403978) (lf 1679437) (lf 66528306159669) (lf 12482723870)) (node (lf 32438747488267) (lf 7852433491) (lf 3490077) (lf 136352327729216))) (node (node (lf 2080514063) (lf 1396146674501730326) (lf 1794263) (lf 3490139)) (node (lf 100615582834823) (lf 1745101) (lf 130307900137643) (lf 9663963152)) (node (lf 88521223381137) (lf 15906480269) (lf 13872528070710125068344) (lf 14630469667)) (node (lf 7315234859) (lf 48934106488855) (lf 3162411) (lf 126458467762266))))) (node (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 26941189316623) (lf 14564384979) (lf 3440943)) (node (lf 2080497671) (lf 101167352135846) (lf 1585337443753328720) (lf 3440993)) (node (lf 819738705199775878) (lf 56630687899719) (lf 1062978719843958954) (lf 9664225296)) (node (lf 105563922071704) (lf 183623811153990) (lf 136905574121656) (lf 16241279011))) (node (node (lf 13355835527) (lf 62125695688721) (lf 8120901717) (lf 3391803)) (node (lf 7674638247921714299016) (lf 106115288719513) (lf 860261) (lf 3342697)) (node (lf 7969822190145161576584) (lf 7047094345) (lf 13577380161132188991536) (lf 10201096216)) (node (lf 10847144907794593103878) (lf 131955422757064) (lf 3162371) (lf 12214362166))) (node (node (lf 1812062219) (lf 32439284441139) (lf 1794139) (lf 3293509)) (node (lf 12013756563) (lf 12550824107) (lf 127008761233574) (lf 3391859)) (node (lf 50031738740763) (lf 7181279307) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 1515697) (lf 133605092925651) (lf 3244301) (lf 131953878499386))) (node (node (lf 9887797121271134789642) (lf 133053390676114) (lf 51133398229021) (lf 3359063)) (node (lf 47830836387863) (lf 581699) (lf 16712016073) (lf 3416479)) (node (lf 10805813403) (lf 7315529805) (lf 16443662549) (lf 827422)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 3473695) (lf 16107044931)))) (node (node (node (node (lf 1543577607) (lf 16643981413) (lf 1543577607) (lf 1543577607)) (lf 1360112928808026126) (lf 14564384919) (lf 3178801)) (node (lf 79174434898054) (lf 1515577) (lf 193522637144144) (lf 3539297)) (node (lf 48932092846103) (lf 98531217821732469624815622) (lf 62129722712109) (lf 126453501706256)) (node (lf 417827) (lf 1712209) (lf 16443613405) (lf 105564793733166))) (node (node (lf 7305658333200028598407) (lf 11216124826914795126800) (lf 8120901657) (lf 3522875)) (node (lf 1204243) (lf 136901614297241) (lf 57731273482311) (lf 3506539)) (node (lf 17044376608779) (lf 14027399367) (lf 132507057856689) (lf 126454038577176)) (node (lf 15503581351) (lf 1728595) (lf 3260675) (lf 126456051843126))) (node (node (lf 5033385995) (lf 63225610002451) (lf 50033349713947) (lf 3424585)) (node (lf 15944596496403) (lf 1581243) (lf 66527500755017) (lf 3195253)) (node (lf 120407060603027) (lf 99740291233316286277107722) (lf 134706483585203) (lf 128653330300956)) (node (lf 1908921) (lf 133605361344659) (lf 3522833) (lf 117660629778496))) (node (node (lf 112160656171146) (lf 7852204085) (lf 14832853205) (lf 3539287)) (node (lf 30238650327047) (lf 696393) (lf 58830516477995) (lf 3441023)) (node (lf 10805813389) (lf 14832738507) (lf 70926621122617) (lf 16241279006)) (node (lf 129204361715851) (lf 16443449557) (lf 3195173) (lf 14362124374)))) (node (node (node (node (lf 2617368583) (lf 131957099724906) (lf 2617368583) (lf 2617368583)) (lf 96768768688270) (lf 14430036119) (lf 3359031)) (node (lf 10035389090457605750796) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 88520954929289) (lf 117661167575174) (lf 132507057873101) (lf 136349106503696)) (node (lf 827437) (lf 925777) (lf 16376496348) (lf 11677769774))) (node (node (lf 9731907719) (lf 106114751783057) (lf 136903762043081) (lf 3473729)) (node (lf 3422773267) (lf 16711622809) (lf 1612345848116068390) (lf 3342701)) (node (lf 50029725442067) (lf 14564335817) (lf 132506990543024) (lf 136349643374616)) (node (lf 100617059360903) (lf 63228026200147) (lf 3449251) (lf 136351656640566))) (node (node (lf 13624254603) (lf 92487031319405306755432466) (lf 1558295504352788506) (lf 3359055)) (node (lf 117108525703317) (lf 1581121) (lf 136905372803303) (lf 3252619)) (node (lf 837755303000948874) (lf 129207314768011) (lf 134156727763122) (lf 286750)) (node (lf 32438747504683) (lf 1744981) (lf 3244315) (lf 128655746220096))) (node (node (lf 17043571204103) (lf 31339772698647) (lf 14832803997) (lf 3359067)) (node (lf 84023517546404981246148614) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 157232243359758) (lf 15906513101) (lf 66527500640313) (lf 12482723875)) (node (lf 128655344099466) (lf 9003002018649834406036) (lf 3211559) (lf 133055269191766)))) (node (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 5973401673) (lf 3506487)) (node (lf 114909770817679) (lf 66524816023605) (lf 15705358563) (lf 3539303)) (node (lf 6789122479188201341064) (lf 5436416071) (lf 1974385) (lf 95667712540696)) (node (lf 56628540203047) (lf 7583965257) (lf 8658034753) (lf 133052584837166))) (node (node (lf 13490069641) (lf 16174817457) (lf 136903761928345) (lf 3178821)) (node (lf 14161191059) (lf 172627285393450) (lf 127558852821190) (lf 3482023)) (node (lf 32437673615379) (lf 14564270217) (lf 64329148555347) (lf 100066027552796)) (node (lf 1450151) (lf 63228026183699) (lf 3383707) (lf 119859250413626))) (node (node (lf 11476885643) (lf 133603213598867) (lf 1810525) (lf 3539279)) (node (lf 17044108140563) (lf 1441222253865271344) (lf 16712016103) (lf 3473785)) (node (lf 1286173) (lf 5436448843) (lf 13724904574675183108148) (lf 12885426206)) (node (lf 58827831894059) (lf 6241853525) (lf 3522845) (lf 14362001475))) (node (node (lf 3154255887) (lf 1396146124410372118) (lf 1786070) (lf 3539291)) (node (lf 118207768879239) (lf 14228750536) (lf 129207851638955) (lf 95667175669776)) (node (lf 106113677893785) (lf 8707854109071898132620) (lf 13872528070709319761976) (lf 827427)) (node (lf 3288702989) (lf 1540279456911474758) (lf 3244331) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a411c4a90a21 0x1c12412c227045a 0x209641286ff044a 0x12ca413c397070d) (w 0xbfa414c2e705da 0x1bac34b482b866e 0x20b637585e08d2f 0x1b74303482f8c66)) (q (w 0x10bc39746078d32 0x18ca419c4cb1063 0x20bc16e48358dd6 0x207c2178732906f) (w 0x20ee0a381749073 0x20f640287710f96 0x205231dc5bd0c75 0x16ec31c48319062))) (q (q (w 0x1b6a41fc5e905be 0x210e31a88418dba 0x12fa422c3370889 0x10e417f4847893a) (w 0x212e37586029093 0x1b6c343c6dd0d0d 0x15f4426c48f0db7 0x21462658578909f)) (q (w 0x5e4429c82d0d09 0x16fc374859890ab 0x215e37586e88b7f 0x123c42cc5990d0a) (w 0x1896375862490b7 0x66c32386830be5 0x16e434d485d85ee 0xa2242fc4b90d37)))) (q (q (q (w 0x218e14688618382 0x166442bc8570db1 0x180a433c85110cb 0xa3c1444603906a) (w 0x21ae1b6882a90d3 0x1ba4436c6eb0d75 0x21c62de85ea90df 0x166437a814702ee)) (q (w 0x190c36b86b490e7 0x1732288c2f70a22 0x7b410d45cd8d1a 0x21de0cf820890eb) (w 0x21e607e81b70515 0xb7a43dc54b0a01 0x11943a8487d844a 0x1bcc2cc487f9002))) (q (q (w 0x16642de86f49103 0x179a442c5eb1107 0xa32443c6090d7e 0x123a444c4b9033a) (w 0x51c0bb488b8742 0x223e0ef820a911b 0x14aa448c7590eba 0xb7c24788938aee)) (q (w 0x225631986850d76 0x184244bc25f0011 0x66c12a85ed0dc6 0x226614c82788c23) (w 0x226e10b805d0a09 0x5e244ec88702ed 0x1894319489f81ca 0x228e16d82bf1143))))) (q (q (q (q (w 0x162a452c5150a65 0x158c2ab48a78876 0x22ae28a85009153 0x22b616e882f02f1) (w 0x22be16982d10f71 0x1d7a458c4e10b09 0x1a3434548b385a6 0x196a45bc639116b)) (q (w 0x22e6378865b8d7e 0x197245dc23f05c9 0x22f6305865d8d1a 0x12322dbc5b70c35) (w 0x1bac33b461b90a6 0x18b245fc6850cef 0x1b9c31348c18b76 0x19f2462c5e31187))) (q (q (w 0x16943dc48c19182 0x23262d287d0918f 0x1882377c6ef0b31 0x10d442448839106) (w 0x232e45b82dc9093 0x834466c5b90c11 0x1c0ad48cf8c6e 0x1bac30b415b82ba)) (q (w 0x2346421857c82bb 0x19a2469c15d0c65 0x235e2f288d58dba 0x1bac33348d98806) (w 0x178246ec6d911b7 0x16dc2f248df90da 0x182435f86f091c3 0x238e10686098b32)))) (q (q (q (w 0x1962306c5bd0c19 0xe2c20188e591aa 0x1ea414c87f891cf 0x6e414648e98f9e) (w 0x23b623982fe91d7 0x1eda477c4210ee1 0x1a12478c7a90842 0x16ec2f448f391b6)) (q (w 0x23d621d85888b77 0x66c31186e50bdd 0x188e31f82f68bdf 0x16d60cd85b50be9) (w 0x8522fac5630b11 0x7b428248f783da 0x23ee461861891f3 0x155247ec27f0582))) (q (q (w 0x127428148ff8ac6 0x240e37586569203 0x241e1c589058d0a 0x1562484c6e70cf1) (w 0x158c2c2490b893a 0x166c2d187dc921b 0x244632d85e6921f 0x135c3f849138716)) (q (w 0x16743b849158fea 0x246628d8536922f 0x246e2d2859d0fb9 0x24760d784db0989) (w 0x5e248fc59d0f6d 0x239c3b1492191b2 0x24960dc84c49247 0x1ba2493c1b90435)))))) (q (q (q (q (q (w 0x24a62cc82dd106a 0x1f62495c1eb0435 0x5e2496c7dd0996 0x244c0bc483f907e) (w 0x17bc15149239246 0x239c3e742a3901e 0x1dbc24a876a8bdf 0x24be2ce881491cf)) (q (w 0x5e2498c1eb042d 0x14e2499c20d110e 0x4c43a64935838a 0x1bca49bc7c30ed2) (w 0x17a62f486f38d1a 0x207a49cc88502f1 0xa2249dc5a10b3a 0x14e249ec0f904b2))) (q (q (w 0x1af249fc337067a 0x10843d049418b72 0x1bac35449438f26 0x251e0ef82c2928b) (w 0xb7a4a4c22305bd 0x1b74364494b919e 0x25362a286290d93 0x253e02a805b0145)) (q (w 0x1aa2362c6eb0d89 0x2072354c2db106a 0x18cc16d48358a6e 0x228645082c092a3) (w 0x17b44a9c6e30b4d 0x15f24aac19b0002 0x1b9c3634957885e 0x256e0ef820e92b3)))) (q (q (q (w 0xb724aec3f101b1 0x2301c20b0c06 0x12422d3c5a90b4e 0x1b9c3024491885e) (w 0x1cda313c6270b53 0x1e824afc2970532 0x1e3a4b0c7cb03be 0x18ba4b1c78b0532)) (q (w 0xa6c4ab45bd8b7a 0x255e0cf84b88c5f 0x18602f80610a11 0x259602d805d0a11) (w 0x195a4b3c5150a05 0x16e431b486d90da 0x25a62ad85968b73 0x1af24b5c1ed042d))) (q (q (w 0x23ec13c45b98b72 0x25b628a859691f7 0x15224b7c2990ebd 0x11bc4764971849a) (w 0x234e469827a91db 0x66c33086e30bd9 0x16a62d486c692e7 0xb02363c6bf0d59)) (q (w 0x77c27a4975849a 0x1aae37386aa92ef 0x8cc10c49798c32 0x25f619f81d292f7) (w 0x130a4bfc5bd057d 0x1b8c3304981833a 0x15f24c1c63f0cc3 0x132425949858ab6))))) (q (q (q (q (w 0x19463718650930f 0x262619a833303a5 0x262e3ce82230e25 0x262a4c6c203044a) (w 0x236c35d498b904a 0x264614d87dc931f 0x12e234cc6dd0d31 0x14da4c9c7d5092a)) (q (w 0xbfa4cac5330396 0xb2a4cbc3ef067e 0x13242c54999848a 0x16140e785889337) (w 0x267e36384f4933b 0xbdc00089530c7d 0x91c12589548c7f 0x2686249855492a7))) (q (q (w 0x161a4d1c25b0519 0x96c16549a58992 0x26a610e853a934f 0xb024d5c3ef0b2d) (w 0xfc17f49ad8b7a 0x26be1988316807f 0x1b024d8c8cb0915 0x96c43146c18d1a)) (q (w 0x26d61f985529367 0x26de27384370b09 0x26e608181050011 0x26ee0ba88530915) (w 0x55e06382c902ad 0x15624dec0e702e9 0x1b9c2f149bf84b6 0x270e46281769383)))) (q (q (q (w 0x215c2be49c58582 0x216424548578b32 0x114448486ec938f 0xd2c31f49c98b32) (w 0xcbc2624345868a 0x231416149cb8672 0x273e09889bd139b 0x238613d88e102f1)) (q (w 0x23462cf88d105b5 0x274627b82bd0a91 0x121a4e9c23f0a69 0x27561cb8389120a) (w 0x123a4ebc4d70a71 0x19e24ecc40311e6 0x115441d86799382 0xec431f49c1828e))) (q (q (w 0x132429c49db8776 0xb7c2bf821d13bb 0x4cc22a49df8542 0x1afc33d49e18692) (w 0x214c247467b8d5a 0xe644f1c1770d5b 0x4c40ba49e580fa 0x10bc426857e93cf)) (q (w 0x108c46c484d8996 0x15f24f4c9bd01ce 0x17a40bb49eb851e 0x27b604485e98b32) (w 0x1a2a4f7c5190a01 0x96c2aa46c18d82 0x13341cf852493e3 0x27ce2c88552899b))))))) (q (q (q (q (q (q (w 0x140c18b82fb07a2 0x71426349f5893a 0x12744fcc4bf13ef 0x154c2b382fe93f7) (w 0x27ec4fa84130622 0x1274284835706aa 0x7c413049f5800e 0x1c24e89f50ab2)) (q (w 0x106421a871e93eb 0x9ea4fdc0dd01ca 0x155c34682450c3e 0x106408883ef0baa) (w 0x1c7c083842f0536 0x4463c5875913f6 0x9ea2eac2450aad 0xec37f48839106))) (q (q (w 0x1c088893900fa 0xc643ac89fb0062 0xc623f878b13ea 0x4462478905070d) (w 0x1a424584650e79 0x1bac03286ff0d0a 0x238430b807100fa 0x155c27d824504f6)) (q (w 0x106420d83ef0aa6 0x156c2ea461781ca 0x1b6430f857d04f6 0x199c33686eb0d1a) (w 0x1e4c18484250806 0x1d6408380e50c2e 0xa6c4fa8799000e 0x58a2eac78b0e3e)))) (q (q (q (w 0x5d42f086eb0bb2 0x35c39e813308ca 0x22140ba40cd819a 0x27f639e81330c2f) (w 0x336066812902fa 0x28c0528531074d 0x155c12288e0814b 0x5c405283f300e2)) (q (w 0x4644fe82fd00d2 0x1e2c066828f0226 0x33628a879c814b 0x1f449c41138996) (w 0xc405286ff0233 0x10d43ac841913f6 0xc643ca85d50f16 0x1e3a018c47f13ea))) (q (q (w 0xa3c13d40a58486 0x1a7425984c90b0e 0x100c336868d0c3e 0x14c6122878b074f) (w 0x14c421e80e90e3d 0x106c21987930612 0x154c2ab8493133a 0x14c63cc878b0aca)) (q (w 0x122a2eac59b0199 0x3cc20186690d0e 0x1d6422f83091286 0xc423e845d0f26) (w 0x1e6429887a10baa 0x332018c78b13ea 0x106c42d40cd8b42 0x19a635681748a63))))) (q (q (q (q (w 0x1a1e2b284331339 0x132c4fec3970a49 0x1bac35d85150f3a 0x5d42f0c50b0bc2) (w 0x27ec34387a113ff 0xe9a500c7990eb2 0x106c21e871f01d2 0x15942ab8245133a)) (q (w 0x271a1d3c78b0f32 0x23640ba4a0388ca 0x1d64502c0f311b3 0x281e3c989430256) (w 0x44e34e81130965 0x1e4c18483a7140d 0x124c095878b1402 0xc64018805f0a12))) (q (q (w 0xe9a500c9f50f32 0x1e8434387930612 0x14242498a010baa 0x27d43cc803100be) (w 0x1cf403480648063 0x5dc23286ff00e2 0x178427d89c713ca 0xfbc3c68553028e)) (q (w 0x1e543ac84191366 0x7c44d343a788fa 0x106420d83a693eb 0x1e340a3817501ba) (w 0x1e544fa85e10eb2 0xc43cc831908fa 0x13021d3c6870f42 0x154a4fac1b309b6)))) (q (q (q (w 0x281e24e8a018ace 0x1a14504c393091d 0x118c32486eb05ee 0x16644e386310dd2) (w 0x38c06f80010b66 0x106420d84350e3e 0x1e5c3b9879101ba 0x11f43ca875907ae)) (q (w 0x28362b385569417 0x4ac3ac8a0b13fd 0x1a1c3d08319074e 0xe9e50387990086) (w 0x145424783970f39 0x166437486eb0d0a 0x282e223847e93ff 0x282c3ca846f08b9))) (q (q (w 0x27a43ac4a0f874e 0x15944ce843d0e3e 0x281c3cc83090256 0x1a740d284b89423) (w 0xf141ff866d0d1a 0x1a0c31885fb0cca 0x3b400085b10b66 0x23643b9879101e2)) (q (w 0x10c3ac847f088e 0x250c3c983090256 0x124c13883d70a7a 0x281c3cc805f0a12) (w 0xe9c3c98a0f1422 0x2802018c0cd0062 0xc601883a789f2 0x100c2cc86f30cd9)))))) (q (q (q (q (q (w 0x3a4507c3090de7 0x1e6420d843d0e3e 0x154c3c9849d133a 0xb2a508c5650d0e) (w 0x4ac44b855909f6 0x178441d81750f1a 0x1d6418c879513f6 0x17863cc803108fa)) (q (w 0x27fa4fdc8851075 0x1bb42cc4a139286 0x1e842f08a128ddb 0x225c0f945e19422) (w 0x2832508c5590a12 0x3342f0878b04ba 0xc40048a11093a 0xb4439e4031874e))) (q (q (w 0x27a2506c4650bc3 0x1e5422e87590256 0x1c7c3c983091416 0x1a1c4ce843d07da) (w 0x48a505c7990aca 0xa2a508c71f01ba 0x285e0d88a158556 0x26e44ff842f0e3e)) (q (w 0x1ba50cc0310006 0x90405380ab02fa 0xe5c1cc879d0dfe 0x984506848d071e) (w 0x124c089868d0d16 0x9c2b385530aae 0x3fc20c83010042 0x27fc20d842f0e3e)))) (q (q (q (w 0xbf423e87951432 0xc601880050006 0xe44089c64905ed 0x27fe091871e8c93) (w 0x282c3d080311425 0x281c06683a70f32 0x33624985088063 0x27621d3c1010e3d)) (q (w 0x1a343364a0781d2 0x282e07986f28cdb 0x1bd2509c1f1112d 0x16641628a198b7a) (w 0x188631e86209437 0x2876074829b1105 0x149250fc9df0f1d 0x21b61cb882710da))) (q (q (w 0xbfa510c3970a51 0xc60188a238a32 0x1c7a512c8bf0919 0xfa44ce4a27855e) (w 0xc428c82ff07ca 0x14944c783fe9453 0x263e2d083970612 0x1af435f8689091d)) (q (w 0x250c4c74a2b8a4a 0x146417f83c70f26 0x1e7451487a10996 0x1e6401883af0a16) (w 0x3cc0ba498f8a2a 0x21be4378598945b 0x157c32386830da5 0x15fc1ce826f05ee))))) (q (q (q (q (w 0x13342928a2f8af2 0x132c2d086bb0db2 0x28c626584b2899b 0xa22519c1c70515) (w 0x7042c54a35818a 0x28e626f84c1146f 0x137c51dc1b30981 0xbfc1f2899c947b)) (q (w 0x1e2a51fc5190ac6 0x190c17b4a27944e 0x130401683168c87 0x19ac1ff4a41897e) (w 0x131c35e83010d7e 0x290426481c50a4a 0xf1c3c98943072e 0xc41d7850b1446))) (q (q (w 0x28a43ce898f093a 0x28fc3d046bd8a2a 0xc601886bd0baa 0x121a2eac5630aa5) (w 0x158c2cb46bd90b2 0x7541a18504931f 0x28fe0a382c49453 0x117c521c41b138d)) (q (w 0xc42b1898f133a 0x1152522c79d0b42 0x23cc2434a47828e 0x191c17b4a498806) (w 0x292e22f85968c8f 0x2144526c45f12d1 0x166c34286d9090e 0x29461008510949f)))) (q (q (q (w 0x1494295842b084e 0x1e5c3c886bb149e 0x15e2527c4cb0b36 0x166c2cc46db8db6) (w 0xe5c52786eb0dd2 0x13ac3cc835d0f3a 0xc417f8a450f42 0x291626a84b28dd3)) (q (w 0xdd4527c4e30a65 0x24142464a53931e 0x294a52ac07d0712 0x295e37482ff0062) (w 0x51c09985e10f19 0x1d6403e85e90bc3 0xd1252cc7a10b3a 0x133c00d83bb0762))) (q (q (w 0x12cc25c838707fe 0x1bac34e86570cce 0x292434586850d1a 0x195e184859d090e) (w 0x26541d18a590dfd 0x1ba417f803114ae 0x1bae4c182f68ccf 0x1bfc03e8907091d)) (q (w 0xe8c210859d0612 0x26543c98759071e 0x1e5452987a108fa 0xc417f86e90cce) (w 0xb743c746678f32 0x19f6346867c8dd3 0x26724c1ca190b31 0xc44c78a1987da)))))))) (q (q (q (q (q (q (q (w 0x9ea2b2c6670aca 0x219c3ce4a5381e6 0x35c1fb4a578f32 0x11be237859694b3) (w 0x140c280806306b1 0x260e4c182c094b7 0x28c63cc8a310f39 0x1e3c4b182a1074d)) (q (w 0x1e445258656874f 0x271a32bc7970ee6 0x16742cb8a5d88be 0xc42b287a11286) (w 0x106252fc6670ace 0x28c40ba830101ba 0x1a3431e869d0bd6 0xfb4246868b0d1e))) (q (q (w 0xe5c2cb85e108be 0x12322f5c59d0f3a 0x165c22f868b90b2 0x16742f58995071e) (w 0x124c2b387590f42 0x297c23e879514b6 0xc433382fd0aca 0x17ae12282be8acb)) (q (w 0x7ca333c309104d 0x13242bc4a31858e 0x297e3d08a411286 0x24042ac80631461) (w 0x1594018849d0a02 0x28c626b85328acb 0x5da45cc8b90b31 0xc041c54a6180fa)))) (q (q (q (w 0x299614b82de94c7 0x299e1448029050d 0x5da534c2c30f19 0x1622535c07d1226) (w 0x2f406c4a6d8552 0x262e16b898a94df 0x21420f3c18d03cd 0x129c26948518b36)) (q (w 0x157e255855e89a7 0xc3a538c5a5091d 0xba41a7430f85ce 0x7a60c681e8869f) (w 0x158226ac4a709a9 0x63c12b45618956 0x9560c7825484af 0x692129c18f04a5))) (q (q (w 0x12a428941a58316 0xf1617583c48a27 0xf0a1e0c2eb0781 0x6340f243c385d6) (w 0x6a60c581a883cb 0x12620d3c18b034d 0x64424b44998322 0x126e0c8849a892f)) (q (w 0x285a317c59d0c5d 0x16844454a1781fa 0x18460c786109117 0x2752151c7890545) (w 0x168443649d58b42 0xd16174834490db 0x276a4d8c5a51361 0x167442649db85d6))))) (q (q (q (q (w 0x281e2118a06909b 0x244ac59f1129 0x16cc00045b18b62 0x16ae2d580008b67) (w 0x22d6c5ad0001 0x17b40cd40018b5e 0x17b62f8819a8b5f 0xbda0cdc5f30335)) (q (w 0x191417b45f18c82 0xcb6327832c85ef 0x16622f9c6f50b31 0x1b9c2ed45998de2) (w 0xcb636e832c8bb7 0x17722e5c6bf0b95 0x18f42e745dd8d1a 0x177e31e85de8b9f))) (q (q (w 0x174231ec6e30d21 0x1b8c2fe45d18dc6 0x190637286ce8bfb 0x17c22d5c6e50b55) (w 0x1b5c2e145f18dca 0x16b636b85ac8b87 0x190a2f6c6d70bd9 0x1ae42fc46438dae)) (q (w 0x635c80008bf3 0x16c217bc6b905ed 0x1a0c32345b18d06 0x171631885c48c8b) (w 0x12622d9c6310b65 0xbb424b449985da 0x126e176849a892f 0x125a24cc4a50931)))) (q (q (q (w 0x129424d4497894a 0x18c601383188937 0xb2a323c3790a6d 0x16fc319464f83ea) (w 0x1a3631d82dc8d07 0x1852348c5b90a51 0x237420046158b62 0x23941c646b98afa)) (q (w 0x1b3e28d89948d7f 0x156236bc3e71369 0x5da36ec55507d2 0x1b961c686e39222) (w 0x18042d3814903c9 0x7f41b486450c46 0x115c024830b0606 0xe1c27884f708a2))) (q (q (w 0x196c363867d0712 0x1e443cb85991102 0x16ca373c3490ee6 0x1bc60bc80f101da) (w 0x18fa37ac30113f1 0x14a246ec30b0606 0x124c27848e59282 0x29ce06283d0936b)) (q (w 0xb7253ac0c907a1 0x1a0c16f46918d22 0x270e4e182c294ef 0x155a53cc5b30cc9) (w 0x26f253dc245075e 0x9144d04a7d8266 0x21a612288689343 0xa1a53fc3150011)))))) (q (q (q (q (q (w 0xefc1a24a81837e 0x2a1622984551507 0x1ae2543c63b05b5 0x1a0c16d46b981d2) (w 0x2a2e28585009513 0xa3c1d382a113fd 0x9400449ff8f1e 0xe240238456951b)) (q (w 0x1ae614d86b8951f 0x1a9a548c6450d49 0x145452d4a938b66 0x2a5e2b4899c952b) (w 0x15a454cc51d0b2d 0x289e5168a269537 0x16e616f85b90a55 0x14722b5c56b0b2d))) (q (q (w 0xbfc2b38a4b0062 0xe5c3cf86bd153b 0x1244ed4a9f8f3a 0x13dc41383890616) (w 0x1dcc3cb83490dce 0x197437686ab072e 0x127452f46e79102 0x1a4c24c86e70f36)) (q (w 0x121c26884610c8a 0x220442088b50af2 0x1e443cb87930dde 0x12b41cb879f0f42) (w 0x17c4325830e9543 0x209c1c484d10032 0x2204420865d0af2 0x1184551c3970dde)))) (q (q (q (w 0xd743ce87910f2e 0xfe43d08a57095a 0xf0a552c7950692 0x1934332830f05de) (w 0x6402380b90b66 0x19dc413845108aa 0x121c4ea86851206 0x1dcc3c88349154a)) (q (w 0x1e5454f879d072e 0xfe43d08a57095a 0x27e41aa8a7e85df 0x159424e83cd0a02) (w 0x2a84177879b0062 0x1e743cf87a114ae 0xbbe3ca8a9f06ba 0xd2405480710711))) (q (q (w 0x1e6c3c7821d1316 0x14641bb82d30a52 0x292c39e850b06fa 0x22d435d848708ca) (w 0xe5c44085bf0cba 0x17843ac464d8f3a 0xdbc28049d588aa 0xbbc2ad864c94ff)) (q (w 0xb72177c795153e 0x2a8629a8a9f843a 0x1cf4552c2d30f1e 0x271c28d879508ca) (w 0xffa553c5f30c76 0xebc3228499060e 0x16bc2a9819b0c7a 0x1e3c0ed8493053e))))) (q (q (q (q (w 0x1e3416984f509e2 0x292c506873d0a16 0x1e443cb846308ca 0x134a183c79f0ee6) (w 0x154c351849f095a 0xc9c1c883af0be2 0x159c183848708a2 0x132455382ff07ae)) (q (w 0x242435588b50af2 0x220442b88d51082 0x1e6c1a486ef0dda 0x1e7c3ca87910f2e) (w 0x7cc28143078a3e 0xc9e525854b141a 0x195a351c3431391 0x152c3cc8995071e))) (q (q (w 0xc43d08493093a 0xc9c35146578aca 0x195c52d850106aa 0xc1c0188565075e) (w 0x1e4c3cf87950f42 0xffc0a488dc860f 0x154c12283af0582 0xbfc0f184930dba)) (q (w 0x146c3c684f509e2 0xf8c5258a0d0a16 0x1dcc3c8879708c6 0x144a46ec3490ab6) (w 0x13dc553c4f103fa 0x190c24986b51553 0xec41c983910aa6 0x23742288487075e)))) (q (q (q (w 0x235448486ab116a 0x1bbc37688810b7a 0x1e443cb83490be6 0x296a46ec55b0a3e) (w 0xc432b896d14fe 0xc1c2ad88dd0f36 0xc1e3cf87950f26 0x119439e851b1549)) (q (w 0x154c28589b48caf 0xbfc2b383c71496 0x124c50049b58cae 0x142c28d84f105fe) (w 0x121c1d7838f0a66 0x15e426489b508a2 0x210448486ab116a 0x1bbc37688810c76))) (q (q (w 0x123a4dac3490be6 0xe3c5508639116a 0x1e3c26d8a7f8a66 0x119439e851b05a6) (w 0x1ac41508a86954b 0x35c278878f0e3e 0xfdc28582d30926 0x159c1e38a4b0aa6)) (q (w 0x119439e8aa505fe 0x136c2994aab88be 0x1a1433b89d4955b 0xe3c5564aaf890e) (w 0x1bac1e14aad955e 0x2e41c983910dd7 0x22d42288455090e 0x142c27886af0cfa))))))) (q (q (q (q (q (q (w 0x26d64da879e955f 0xc9c2a583550a01 0xdd44b643279496 0x1402558c54b132a) (w 0xbfc1938ab10d46 0xc42b283af078e 0x1e7c3d089b50f36 0x2aac24f85528d47)) (q (w 0x1e6c17f8349078e 0x117c525896d0a36 0x165c1ba8994936b 0x2abc5564ab18a36) (w 0x1e6c249849f0692 0xf5c1e385650aa6 0x156c4da8ab105fe 0xbbc18383f90d46))) (q (q (w 0x1e543d087910f2e 0xa244b142ef8f3e 0x151c169828f048a 0x374364896910ae) (w 0x1e4c37788d50802 0x26d605885b28d47 0xd2427a8457009a 0xd1454785b2955b)) (q (w 0x2ab424b85490166 0x1cf434986a30a16 0x118423286450226 0xc0c185845f08c6) (w 0xffc20084870612 0x2424355865d116a 0x1bb444088d50d92 0x1e5c3ce83970dde)))) (q (q (q (w 0x1e4c1dc87730f22 0x118c55681128d47 0x100422883030616 0x235448486ab07fe) (w 0xf5c1a486ef0dda 0x146c28a82ff0f36 0x1dcc3c887970a16 0xa845088400951f)) (q (w 0x1bbc42b88d5051e 0x1cf41fa82d30f1e 0x1194525856b12d2 0xee4547853d08be) (w 0xd244e44a118f42 0x11441c084869393 0x235448488b507fe 0xe0637786ed1102))) (q (q (w 0x1e4c1dc86a31422 0x6418744518f42 0xe5c1c48827061f 0x1e340fc82c29423) (w 0x1e5c2ae8a0d0336 0x11242a14a8f8ee6 0xd242268497151e 0x191432586931422)) (q (w 0x14a426584d10be2 0x118c3c887970a4a 0x17cc2de839708c2 0x220432e86ef0d92) (w 0x27fa547c5bf0d76 0x25a41fa885705a6 0x142c4b4ca4b0ad6 0xfe43d0853d151e))))) (q (q (q (q (w 0x2abe232873d08be 0x124558c0870c7d 0xc041c3838d0726 0x14fc2bc84c9097e) (w 0x1d642f08457077e 0x13c427a84950f32 0x1dcc3c887970a16 0x14f427584a30692)) (q (w 0x1e8429e89688a7f 0x25a6232873d08be 0x14fe28a853f0f35 0x2424355865d12d2) (w 0x1bbc37688811082 0x1e7423084630f42 0x1af2228c451155e 0x11444e346bd872e))) (q (q (w 0xd2424a84f088a3 0x25a628585150f36 0xbbe3ca845105dd 0x27fc228c2db0f1d) (w 0x292c2b583f505a6 0x119439e845f0f42 0xe1c24a830e93ff 0x1e6c1a484f10712)) (q (w 0x142c547879d0a2a 0x18ec355865d13fe 0x14f42f986ed1102 0x12042f8864b0f42) (w 0x250c3c8879708c6 0x1e8421384210856 0x11dc23c82fe955f 0x2ad61cb848c9567)))) (q (q (q (w 0x275255bc881116a 0x2ae628a879b0692 0x2aee10e82430dd1 0xe3c1cc85370dfe) (w 0xebc4e44abd891a 0x1e7455c8abc957f 0x24242f9863b156e 0x2abc44088b50dda)) (q (w 0x178422a4ab98f2a 0x1d6427886af0cfa 0x159c1e385530926 0x146c3cd82ff0692) (w 0x2af22f0c50b0062 0x17cc440863b116a 0x2adc3ce85e11583 0x2ae43cf89430f2a))) (q (q (w 0x209c25785248bc3 0x197435d84f11422 0x1bb444085bf0d56 0xc43cd83491587) (w 0x2b16210842b0a16 0x2a74193c3270ac9 0xa7c0cd4ac78f3e 0x2b0c31d850f05b6)) (q (w 0x2b1c3cd83490be6 0x1e7456282d30f1e 0x12043cf84210ee6 0x17c432584650e7a) (w 0x1e443cb84630c8a 0x2962562c42b084e 0xc9a52cc567078e 0x74409343278a36)))))) (q (q (q (q (q (w 0xa3c32b83a7158f 0x1cf4169878f05b6 0x296417f868308ca 0x117c232873d158a) (w 0x1c7c55c879f0bc2 0x1e841778943085e 0x106c35e42ef8f2a 0x16d435b45e18f3a)) (q (w 0x2a3c1fc86a28caf 0x1a8e3ce87a10836 0x142c52583ef0ad5 0x1a8e22f853d0d46) (w 0x1934266855b1545 0x1e743c887970b7e 0x142c018879b0692 0x13363cf83f90f42))) (q (q (w 0x1e6c16181d51201 0x2a8c2de8349089a 0x118c3c887970be6 0x442326c4ad08c2) (w 0x6cc50a4a8f8692 0x156c3268a569547 0x13345068a4b0f1a 0x2a7417e844107f2)) (q (w 0x118c23086a30f3e 0x106c3d0879d0bc2 0x17861f689aa899b 0x14fa326ca4305dd) (w 0x197433e88410d56 0x14fe44086ef0dda 0x14fc351c5e10ad5 0x14fe20d87a10a7a)))) (q (q (q (w 0x124c15086a909e1 0xc1c42485530e3e 0x159c1f282d30f1e 0x146c3cd82ff0692) (w 0x1e543d0850b0062 0x17aa183c79f0836 0x19140cd828903b6 0xa7c1d38579099e)) (q (w 0x16f4420828f12c6 0x1e6c2f986ef10ae 0x2a94193878f0f32 0x156c17f844105a6) (w 0x283452585e10f1a 0x1cf429f879f060e 0x117c231846108ca 0xbbc20d84cd0c9a))) (q (q (w 0x1e843b987910f2e 0x274422b42ef8f2a 0xe1c325830e860f 0x10ac24085f10712) (w 0x215c1dc8449064f 0x125c2ae829f0a86 0x8ac32286930336 0x149429484cb09a2)) (q (w 0x1b24440865d072e 0x118c2cc89410dde 0x111c17744cd88c2 0x1e3c41288948a7f) (w 0x1cf438f817f02fa 0x12342478465085e 0x220445a8aaf0bd7 0x2adc3d083970b7e))))) (q (q (q (q (w 0xb4c3c7464d8836 0x14f42b5850b099a 0x22d42f5853f05f6 0x117c1cb85bf1102) (w 0x1e8455b84650e7a 0x13363cb87910ee6 0x143c428855d0335 0x21041cb8ac31422)) (q (w 0x11c4da450f8dde 0x143c1dc840108ae 0xd2441383890032 0x44c325864d099a) (w 0x118c23085f10c8a 0x17ac29f831d156e 0x1974336867d116a 0x1e5c1cb88810b7e))) (q (q (w 0x13363d087730f22 0x18ec3ce85151579 0x2a12287c79b0be6 0x4cc30b8177002a) (w 0x1bfc0be873d0eb2 0x1dcc3cb848d0732 0x193626c84be8a7f 0x125455446a98622)) (q (w 0x1e7417786a90f32 0x13ac25186ed0d56 0x21c2d949ab8a7a 0xd2422389aa936b) (w 0x1a2c1c886430d6a 0x10bc38f853f0a1e 0x1e5c4a1842b084e 0x19f42dd84cd0f22)))) (q (q (q (w 0x271c3d08881116a 0x1e6c1a483268a1f 0x1e443cb851512d2 0xc9e210846108c6) (w 0x1bfc3ac807d1119 0x27fc506817d0f1a 0x250c20d84650e7a 0xc9c3d0842f0e3e)) (q (w 0x16ec32e863b0d56 0x14f444085f30dda 0x13343ce850f0f42 0x60450f871e864f) (w 0xe3c1cc86ff02fa 0x1e6435482ef091e 0x111c28a89690946 0x1e8444088b50a7a))) (q (q (w 0xbbc17d856a8a7f 0x123c1cc86ff02fa 0x14dc4ef80a492d3 0x123c1c783990dfe) (w 0x14fc052c9690e3e 0x220445a853d088e 0x2ab43cd453f8f42 0x1dcc3c8850b0a2a)) (q (w 0xc2c1818113014a 0x1e4c1dc840107fe 0x18ec42086ab0a7e 0x1bb4336867d116a) (w 0x1e5c44085f30dde 0x1e8429e84470f22 0x1cf4230846308be 0x13343ce850f08ca))))))))) (q (q (q (q (q (q (q (q (w 0xc4425f40a5864e 0x2adc3ce4327893a 0x143e1a4879a899b 0x1d640a086630785) (w 0x24241c8845505ee 0xd244e486ed0d16 0x1aa21e1c7910f2e 0x14543cd453f893a)) (q (w 0x10ac21084270786 0xccc19785328787 0x13341e18ac092d3 0x14d21e1c7a1014a) (w 0xc2266c5370672 0xb7c3c7453f8a7e 0xe1a4d5c21d0486 0xbfa187c389061e))) (q (q (w 0xf0c4e349d18a36 0x1154023838c8787 0x12e400d83450b4e 0x188c349849b0806) (w 0x22d424383910c8a 0x235434c89090cba 0xeec37786ed1102 0x1e6418483810762)) (q (w 0x100c00a838c868b 0x211c3cd43b18616 0x27fe24e85008777 0xb0c15f814904a9) (w 0xa7c14c819b03f2 0x18ec2de82db05ba 0xb4c3c6878f0be6 0x119439e8773141a)))) (q (q (q (w 0xbdc3098645014a 0x1e443cb87a10856 0x9561e1846108c6 0xd243cd83270061) (w 0x13442f8864b061e 0x1e5c28585250992 0xc9e3cc83f90f22 0x14041a186f5104d)) (q (w 0xc9c187850f093a 0xe5c1fc87a10f32 0x1e5c2f8864b0f3a 0x9bc2af430f8f22) (w 0x132c42883278afe 0xc7417b86d1061e 0x22d44a085eb05de 0x16642df88410cba))) (q (q (w 0x1e741cb86ef1102 0x111c3d087910f2e 0x1e7c1e1846108c6 0x154a177c255014a) (w 0xbfc1f7830f878e 0x13c424986a91556 0x142c29f879b0692 0x6cc26244d1954a)) (q (w 0x136c4b183110a1f 0x156c2b3885705fe 0x1aac2688a4b05a6 0x2a94232873d0dda) (w 0x954052879f0f42 0xc3a268c3c305de 0xc9c2bc430f8ace 0x18ec1698450864f))))) (q (q (q (q (w 0xf4093453f8be6 0xa8438f843902fa 0xb4c147878f074e 0xe1c1cc86ff0a7e) (w 0xbdc3688327095e 0x13c418782ff063a 0x146c3cd849f0692 0x1e443cb850b0a2a)) (q (w 0x1cf423084630f3e 0x1aac377884108ca 0x1e64440865d0dda 0xb741c789a8874f) (w 0x1e3c2bc84c9091e 0xe9c52582d30ab6 0x220431d8841116a 0xbbc26885f30dde))) (q (q (w 0xf0c232873d0f42 0x209a177c255014a 0xeea1d3c3ff0892 0x1e7c3cc84990dce) (w 0x1e443cb86450d26 0x1b4419384c90612 0xe9c180830305ee 0x220446a88410cba)) (q (w 0x118c3c887970dde 0x237452f43bb88c2 0x12643498645063a 0x1e6c1a484f10926) (w 0x1e443cb850b0a2a 0x1e643cf846108c6 0xbbc3c983bb0f3a 0x1e8405283c304aa)))) (q (q (q (w 0x1bb435586ef1082 0x258c4b4850e8873 0x159c42b82ff09b6 0x10e452582d30ab6) (w 0x1e7c55284650e7a 0x1e4c1dd879d0f32 0x2941e1825505de 0x283453440a58f42)) (q (w 0xe341c989db0092 0x112422583b1070e 0x16f446a865d07fe 0xc242f986ef1102) (w 0x1e5c1778793014a 0x9541e184630ee6 0xd34041838c814b 0xe4c1c881130b66))) (q (q (w 0x1e6c3ac80f1091e 0x1dcc3c887970a2a 0x3413b81a484ab 0xcb41c584b70afe) (w 0x17e417b8393099e 0x210434c87910f2e 0x22d432e8254801b 0x100c05a83db1102)) (q (w 0xc2437788d507fe 0xd941b0838684ab 0x14d412083a885df 0x15ac17d82fd0a66) (w 0x165c2ad85790992 0x542d9432d8f42 0xeee1c583870096 0x198c1e2853d0659)))))) (q (q (q (q (q (w 0x2d412a82ef001a 0x19741ff840307b6 0x1bbc44088d51082 0x117c05287a10612) (w 0x14e2006c9430f26 0x1bfc55d825589b6 0xe3c2f9863b0f32 0x100c05a83c4865b)) (q (w 0xe6419643c387fe 0xeec332400d801a 0xffc20180b5078a 0x250c006885a865b) (w 0x10e61c98644801b 0x11b6321868108d9 0x1e7424cc39710b5 0x1402006c943001a))) (q (q (w 0xd3a257c51706a2 0x133e1c583870096 0x2943ca847d0019 0x14ac1b48a50801b) (w 0x143e26584d18a4a 0x14fe1b4836109e1 0x1a3a006c00d138d 0x11f44a1455f950e)) (q (w 0x3600680a50f2a 0x492052c0830b65 0xd0c1c445eb94de 0x131c19984c08bf3) (w 0x198e4c388a48c97 0x1a0628a887b12d9 0x296a368c0830c7d 0x1b9e24e89ff06de)))) (q (q (q (w 0x1e7243dc2650595 0x5d246ec397114a 0xcf445249438c36 0x1c1e84963866e) (w 0xc241ff498786b2 0x276e1d783fe9353 0x362508c25b050d 0x2ee09381290176)) (q (w 0x79a50fc28f05b5 0x1ba22ffc5ed0bfe 0x138426689d3043a 0x14042b4835105fe) (w 0x188a374c51512da 0x2292528c4cf0ca2 0xe3c1cb879d09c2 0x297e133828c94af))) (q (q (w 0x163c14789ab0a75 0x1bfc27085850b16 0xe5c1cc841b0f3a 0x117c24689c7071e) (w 0x18ec44088b5001a 0xa3c2c344e18be6 0xef407684048dff 0xe4c1c886d09357)) (q (w 0xffc1c3838d0766 0x1b4618483b11356 0x10ce21b843305fd 0x29a625f83311481) (w 0x2a1621f843d05fd 0x2ac254ec2b505c9 0x1b441c6841d0106 0xe441c983091356))))) (q (q (q (q (w 0xfb41ba882a8da3 0x14d40e3858a9057 0x2aa628a84d7154b 0x1324555c2b70b15) (w 0x107c38f84d1155b 0x123424783df0846 0x11f43c987910f2e 0x16644408941116a)) (q (w 0x2abe3ce839709d6 0x1262554c00d1552 0x1a343c74ab18836 0xe3c24789d30d1e) (w 0x135c29a8533043a 0x1e7255cc41b0a2a 0x2aa455c8abb9562 0xad42c54aa9801a))) (q (q (w 0x18ec3748aae957b 0x2ac400687950be6 0x17cc31d86e90f3a 0x1e540068aa90942) (w 0x138627088ec8dd3 0xe1a374c7950dd2 0xc24336865d0da2 0x4ac4de8a268da3)) (q (w 0xebc368834308ba 0x162c2c2855b0a86 0x1e5c18484b30992 0x26f62dd87730f22) (w 0x26f4513c47d0f25 0x1b2434c8881001a 0x26f63cc84950dde 0x1ba42518a390019)))) (q (q (q (w 0x1e6c3ac879f137a 0x29a24dec7950dd2 0x123a554c4d708fa 0x2aea557c3970836) (w 0x17ea554c00d1552 0xd3400d81a50b62 0x12e44d58a0b0806 0x1e443cb83090da2)) (q (w 0x289c33684950ee6 0x1e6444086ef0d32 0x1e7c4de841b1552 0x1e6c25187590f2a) (w 0x6963ca84e10dd2 0x1e2a270c35113dd 0xadc156871f140e 0x1ba62d986548da3))) (q (q (w 0xe2c2678083010e 0x150a38fc3091356 0x2a2a4dec6ef0d92 0xebc20c49ef8686) (w 0xacc544878e944f 0x3426f858b051e 0x2aa6156858a9517 0x138c5524abb89be)) (q (w 0xacc2284aa58a2a 0x17f40f382c29583 0x209c359834b089a 0x134429283051046) (w 0xa3c115858b0992 0x1e443cb82db05ba 0x79e1cb846108c6 0x1e3a268c03b024d))))))) (q (q (q (q (q (q (w 0x28343c682d303ce 0x119439e8aa50f3a 0x1aec319800d09d6 0x230c440865d0b7e) (w 0x2a2c3cc81a50dda 0x1cf626488a483cf 0x79c5528ab50f39 0x79e00685bf0d0a)) (q (w 0x16ca545c4df0019 0x1e3418381e3077e 0x118c2308a0d0226 0x13dc3b987910f2e) (w 0x1d640a381e4860f 0xefc02685b10c02 0x7f418389c908aa 0x13dc278830d060a))) (q (q (w 0x2a2c3cc84950966 0x19f434c86c90d56 0x1e4444086ef0dda 0x1e6c1a4879f0ee6) (w 0x79626481a503ce 0x9343c582a908a1 0x162c2ad828f0a8a 0x1254506878d0b0a)) (q (w 0x18cc3648a390f32 0x128c3cf85bf0dde 0x340d281e70f36 0x19f44ea41e583ca) (w 0x79c3cd83491102 0x2a0a0f2c1e5034a 0x2ac40f241e7876e 0x7f455c879c83fb)))) (q (q (q (w 0x23720fec1e5001a 0xe3c29c43b7871e 0x237620684be88a3 0x2a2c0fe84a314d2) (w 0x292c24541fd83ca 0x1a1420d84330a32 0x340f285810b7e 0x28361dc89a893ab)) (q (w 0xc3418283070915 0x1e6c1a484950966 0x16fc34284c913aa 0x1bbc36486990cfa) (w 0x28343c986ed0d56 0x7f43cc88810cda 0x7943cf81a50836 0x1a141db848e93ab))) (q (q (w 0x27540f2841b0b7e 0x79652181e4876f 0xd241868305060d 0x5c18349d5892a) (w 0xe1c1c684b90726 0xd2424a81e513aa 0x1b2435583b70f36 0x1bb432e867d0d32)) (q (w 0x7f43cc88810dde 0x1bba00bc79f034a 0x10242b241a58d92 0x211c24e833114d2) (w 0x7f61e7855883cb 0x137401886e7131d 0xede476898e860f 0x3940ba40318062))))) (q (q (q (q (w 0x79418e83448813 0x1e443cb84eb0aca 0xebc00b853d0ee6 0x154a1a2c41b0702) (w 0x1e6424f830913b6 0x146452e898e8703 0x5c006841b0866 0x124c34d84b28ee7)) (q (w 0x3241ff85550cd6 0xebc1f283d10612 0xcf418385650f32 0x1e4c2b1841b0992) (w 0x197433683a6860f 0xc2420d8881068a 0x111c18381e50f32 0x1dcc3c98017001a))) (q (q (w 0x117c4b6879c874f 0x158c1838345074e 0x1dcc3c98017001a 0xc243684307888e) (w 0x295c2c381e50f32 0xc1c3ca8031067a 0x342b187730f26 0xa3c5604031802e)) (q (w 0x342b18a8b0b0e 0x7962df8633002e 0x79424f84070aa5 0xc400b800d0ac6) (w 0x1e4c0f28380860f 0x106c440866d060e 0xc400b800d0ac6 0x796374834e8063)))) (q (q (q (w 0x12c00a82f3076a 0x209c1c5832d07fe 0x2924342890311b6 0x263a179c397090e) (w 0x23b4183c2ff0a36 0x158c4ce43458792 0x3400b80310703 0x154c53a8554801b)) (q (w 0x15241358560802f 0x2a6c17f40318a86 0x5dc09786f084d7 0x258c2f08440874f) (w 0x61417243b58a2a 0x1b4617d847a8acb 0x5e2374c22b0b69 0xe3c39e477381e6))) (q (q (w 0x184613486108e7b 0x1e56440867d08a9 0x14544b185e105fd 0x1e5e26d89d28bc3) (w 0x15fa3ccc25f0595 0x184c129479b90ca 0x184e26e858484a7 0xf524eac6450da5)) (q (w 0x1b6c24749db87ca 0xbf428d856a8db7 0x283626f8aaa8ad7 0x16d2524c38f10b5) (w 0x1b042954a4b853e 0x295e1d0888b0d83 0xb0a1dcc3b90801 0x9141434a759182)))))) (q (q (q (q (q (w 0x138c11f85389507 0x16743d085a50f1e 0x161a545c5a10f3a 0x146c17f82b307de) (w 0x1e3c19b84e313a6 0x1e742ce87a10b4a 0x1632545ca8b0b42 0x138c4e982b30b22)) (q (w 0x2a2e2d2878f1516 0x20ae2cb882b0b09 0x1aba470c0e511c1 0x16f416146af8cba) (w 0x1e862ce87a09537 0x14ca55cc2b30b15 0x2b0628d85970b02 0x1e72561c5a10019))) (q (q (w 0x1e840068ac31516 0x4f4229400d801a 0xa406280088f43 0x1194168873e9517) (w 0x2b1615087b69587 0x1232564c42f0e41 0x7b41654acb8d1e 0x2b3e24e8508959b)) (q (w 0x85a568c2370431 0x25ac3c54ad383aa 0x4fc0a185b295ab 0x2b6610f85ae95af) (w 0x2b6e0a081450b61 0x26c21b3c3670a25 0xa7416d4add88ca 0x24661d1891895bf)))) (q (q (q (w 0x154a570c21f0335 0x862571c3ef07ca 0x12745714ae5811a 0x2ba60c4811e95cf) (w 0x86a479c8f314e1 0x39c4904aeb83ee 0x2bb611d82189243 0x29ca577c1af0981)) (q (w 0xdc41ac4a7387ca 0xe22578c5090a06 0x27541934af3920a 0x275615882e4864f) (w 0x16944404af5847a 0x29a419e82fe95ef 0x7f257cc49d15ce 0x85257dc009112e))) (q (q (w 0x4cc0bb4afd835e 0x2c060ce820c95ff 0x2c02581c50b09e5 0xdb41d44b058c1a) (w 0x2c260618008960f 0x21ea585c2610ab1 0x6e41454b0d83d6 0x2c4618889f8961f)) (q (w 0xafa47dc8fb0581 0x7cc28446278c4e 0x9fc0ea89989627 0x151e4ac85469333) (w 0x299258ac24d04f1 0x12944aa4a65844a 0x81415f4b1785da 0x2c6e313820e9633))))) (q (q (q (q (w 0x2c760128027098d 0x165a293c4c90a4d 0xe8440e4b1f8b02 0x2a0e0ce8a829643) (w 0x2772591c4d70981 0x14143ff49dd871e 0x4dc0678162964b 0x4de24a8544819f)) (q (w 0x982593c56313e1 0x165c1b78507058e 0xb1c28445078a32 0x10cc00b826108b2) (w 0x15542a980c90a0e 0x158c4ce8ae30ac6 0x140c1b885088a0f 0x1fc04486fa86e3))) (q (q (w 0x2cae184838a9653 0x28aa596c39b0a55 0x24e2515c5a1072e 0x2bcc2474b2f8112) (w 0x1d42598c5a1072e 0x2cce3e3876d0262 0x1db43b4830910d9 0xe5c1c4486d8ec6)) (q (w 0x27f62d089fc966b 0x1d7a59bc97f0be5 0x8dc3ed4b398112 0x1645464b3b8e2a) (w 0xa32546c217042a 0xc5a59ec1b701fa 0x12742634b3f8c96 0x1f5418487ce9683)))) (q (q (q (w 0x2d1624e84c09687 0x2d1e0e381c10429 0x2d263aa842f0e31 0x2d2e402842f0e55) (w 0xe225a6c4650e81 0x145429a4b4f9206 0x2d4e1a4838696a3 0xa325aac3490711)) (q (w 0x257408f4b57836e 0x7b4578495d824e 0x2d6e0f6850896b3 0x2d1a4bec33d12f9) (w 0x6b45724b5d83da 0x8c014821896bf 0xa1c5b1cb0916c3 0x7142c34b658516))) (q (q (w 0xcac008803296cf 0xeac17c83ac96d3 0x8742c884cc8757 0x2dae2d28a76875b) (w 0x14d25b6c2fd0751 0xeac1d4851b039e 0xeac5b5821d075a 0x86402d81f6875b)) (q (w 0x71c0e08b4716df 0x2dce2a684a096e3 0x14e25bac8cb091d 0x4c0194b77837e) (w 0x264247838b0656 0x135c29a40138732 0x220432e83888657 0x2a225bdc34916f3)))))))) (q (q (q (q (q (q (q (w 0x2dfe3af8b7d8b4a 0x14ea5c0c5a5138d 0xe3c3454b83838e 0x281e503871a970b) (w 0x18e445a8451091d 0x71c3af85a505b6 0x138c2c3828f0566 0xa5c5444b878836)) (q (w 0x146c542871b1713 0x2a825c5c75b0b4a 0x2a862d28b8b0d06 0x15125c5c93f05fd) (w 0x91447381a5834a 0x6fc26082870ed2 0x145428d84a31716 0x106c53f876f09c6))) (q (q (w 0x2a842d285830ab6 0x138c5c385630ad2 0x160c167875e8b07 0xbfc1d283ac8b07) (w 0x1d7c29a85390a36 0x15a414782b3038e 0x160c4ce83ad8b16 0x16444e9458389c6)) (q (w 0x267427183ac94ff 0x2a862968596875b 0x161c14782b316fd 0x1bb435584f296ff) (w 0x1d7c47385a503be 0x8d411f87690eb2 0x14e45bb84c10a16 0x2dfc2b184a30a66)))) (q (q (q (w 0x239e3ae88a50ed6 0xe3c20d85a516e9 0x239c10e823f0ebe 0x18ec37f82da96ef) (w 0x1bfe2d2848f0d1e 0x1d7c5bfc2b30b0d 0x146c17f85690dfe 0xe3c20d8b770a6a)) (q (w 0xeb42c188e7066e 0xd243b243ad89c6 0x1bfe1a484548b07 0x13ca473c3a505fd) (w 0x196c4134b7783be 0xd0c5c5c599170f 0x1dc42cd851913fe 0x2e3e26f84c0971b))) (q (q (w 0xc042238b8d06b1 0x2e3423e8764971b 0x192c26d83170eda 0x12740f981af0982) (w 0xa2a5c6c00500c6 0xb41308b91839e 0xc4c18a8a410056 0x12740318b8d0012)) (q (w 0xbfc1e48a00971b 0x4941cb8a069403 0x2be41e4855307ea 0xc0424e835105fe) (w 0x10840884a078ec6 0xdcc05386fb0742 0x166c503835906da 0x136c0e781cb0eda))))) (q (q (q (q (w 0x8401587631482 0x1d6c18a8313163a 0x12745c6825b112e 0x18c1a187710602) (w 0xc5c00283d086e7 0xc541e68008940f 0xbfc1a88a0695f3 0x296c1e78008940f)) (q (w 0x2be450382f90626 0x18c1b985590dba 0x221b9c49d09fa 0x281e1e784fd86ae) (w 0xc4418989f3130e 0xdcc1b8850305f6 0xdc45008987893a 0xc5a4f9c49d06e6))) (q (q (w 0x27cc1ac8003061e 0xdcc1b8898705fe 0x12741874373893a 0x261e1b989ff1446) (w 0x1b642928395145d 0xffc33588db1282 0xfac092871b084a 0x154c2cd81cf075e)) (q (w 0x2b9c28a85670eda 0x840158a2307ae 0x1d8c52083170992 0x14f43b38761130e) (w 0x142c3b88301093a 0x29a1cac37313fe 0x83c1048b29043a 0x2ca41cc838a930f)))) (q (q (q (w 0x19740df80a70df6 0x1543ac89870c16 0x754180896503de 0xcd419783730a12) (w 0x12741ca864b033a 0x31c2c7845c930f 0x27ce1e785530ab2 0x49438d84250d71)) (q (w 0x15641d78a8b017e 0x6bc3ad8b1304be 0x1db42cd81c10366 0x156c24e89ff0a2a) (w 0x261c00489f3002e 0xc4c19a864b0ec6 0xe5417d83310622 0x12743b8837313fe))) (q (q (w 0x127451e8506817f 0x27dc42340bf817e 0x1dc205fc49d017e 0x106c21083138b16) (w 0x29f4429848886e7 0xa1a1cac42308ca 0xa5c53b46b98552 0x217c2cc48538b4a)) (q (w 0x4f43ca485f892a 0x108421187368f2b 0x27ce2178728930f 0x1f3a4fbc42f0e35) (w 0x27cc3fc4a018846 0x16c10a4987930e 0xa1c061826693e7 0x10843b14a2f8516)))))) (q (q (q (q (q (w 0xe407f812694fb 0x226e0f7889a9517 0x1dba4f9c9f30431 0x862573c769017e) (w 0x276257cc1cb038a 0x162c4c34b138612 0x6bc24f4b8d8836 0x44c04085b29727)) (q (w 0x2241cb89e2972b 0x102e2058a72972f 0x11ba539c18315e9 0x4145ab446f8ace) (w 0x10d621a8a5896af 0x124252cc191162d 0x168455a44918b3a 0x2c5e2d282da956b))) (q (q (w 0x219a375c2eb0dd5 0x168435e48678b36 0x1b6e2ce86da8d7b 0x10d24efc59f13bd) (w 0x1c586443588ee 0x29962d18a64961b 0xe2a287c59b0a1d 0x2e66184839900fe)) (q (w 0x1e363ae89ed0f19 0x131252fc1b714bd 0x14543d94b9b8382 0x14d41bb83a8973b) (w 0x125425a4b9f8a72 0x2e8e1cc86f89743 0x12da5d2cb6f0429 0x67410c4ba78612)))) (q (q (q (w 0x8c1454ba980e2 0x2eb62b185869757 0xa2a5d7c56316cd 0xe5c5474bb196ce) (w 0x2ece03181f2951f 0x2ede2818bb58a02 0x2ece4808bb313fd 0x131a5dcc1bf145d)) (q (w 0xfbc2214b3f967e 0xd2422b43ef8b0e 0x2ef61a484f69777 0x1ba5dfc0c102b1) (w 0x103c221437d86fa 0x2f0e08082889783 0x13da5e2c4fb0a69 0x132c2bd467b8cf6))) (q (q (w 0x4bc09685b2978f 0x2f2e07185b29793 0x10125e6c1b30941 0x8ec10b4bcf8cda) (w 0x2f4e046821a97a3 0x96c50880290511 0x2f5e374811297ab 0x2f6624f83150989)) (q (w 0x2f6e2b483ed0b11 0x162a5d5c0251755 0x86a19cc339066e 0x259443a4bdd836e) (w 0x2f8611386fa97bf 0xa2a5f1c1b9050d 0x6cc59f4be58366 0xcb6184832c97cf))))) (q (q (q (q (w 0xc5a05fc0bf0ed5 0x19741c64be988fa 0x169441b4beb9102 0x2fb60d5828a906f) (w 0x1f44394bef8556 0xd24579848897e3 0x4c43a44af380fe 0x2fd60bb888d17e7)) (q (w 0x16a62a285a90411 0xb040ef81310e9d 0x2fd42f188c3057e 0x138c53f858697ef) (w 0x2fe6542858c94ff 0x1efc381846515e5 0xbfa579c7c50e82 0x51c5f94bfb8746))) (q (q (w 0x2ddc4bc827897e7 0xd244e04979833e 0x93424a89789383 0xd8c1ee8a9092f3) (w 0x15242a2832309aa 0x25e425a84b909ee 0x1b1c34d849503be 0x9e430c89590c3a)) (q (w 0x29fa191c19f049a 0x39439446198566 0x1674345461d81e6 0x167421789c692f3) (w 0x167442d4a918e46 0x940fb821697fb 0x51c39c4bff8006 0x4cc3a04c01827a)))) (q (q (q (w 0x1d7407387bc9807 0x39c3d44c058e46 0x1cba30ec61d0e42 0x1ec2603c19f01ca) (w 0x24244f04c0996aa 0x82c443888c9817 0x303e0cf8932981b 0x2052608c07b1819)) (q (w 0x2bca609c7b7033e 0x3042579c7030732 0x2241c64c1183be 0x9f260bc309182b) (w 0x4c42044c1981e6 0x30760df821a9837 0x226425a855b1341 0x21042db86990af6))) (q (q (w 0x307e11282dc9343 0xa5c16d4c218c66 0x2c4125827e9847 0x3ec07f8008984b) (w 0x2ae626f8ab8984f 0x5e2614c0891265 0x20943ec4c2b8112 0x67c4084825931a)) (q (w 0x2636106888f0f62 0x155a616c29914ed 0x234c5324c2f84b6 0x29d422a48d3852e) (w 0x51c03d817694cb 0x30c631d8b1694eb 0x1232619c2a1162d 0x10ac089839d0a1e))))))) (q (q (q (q (q (q (w 0x10ac3224c35884e 0x14945fe850d084e 0x1422292c5991282 0x10ac5044c3786ae) (w 0x6f407e828a9413 0x30e629e8a2e837b 0x16d261dcaf90981 0x192c17f4c3d852a)) (q (w 0x31061e482fe987f 0x85a288c3690a21 0x22c4984c4383de 0x311636384f29263) (w 0xf0258ecb1d167d 0x2240bb497392e6 0x31260a185a6988f 0x1d1a5c7c1af171d))) (q (q (w 0x2a6c2f94c4b8262 0x260c13a86169537 0x1fb40a3898284eb 0x1c45694c4d8ec6) (w 0x862569c1770586 0x2dbc57e4c4f80e2 0x21c42de8ad296df 0x1c40ce821298a3)) (q (w 0x23140bd4c5384fe 0x169a62ac2c3118b 0x138c3fa4c5781de 0xa3c474822d175a) (w 0x31663e782db05ba 0x316262dc4db16a1 0x31763e785a50d06 0x1c2262fc28f1511)))) (q (q (q (w 0x42a62ec17d18ba 0x4a406a84c50056 0x132c20d87f1024e 0x29c2085c57b11a2) (w 0x42c1d0852b0ae2 0x18e44208941116a 0x23a462c86350c6e 0x2eb4384890f0ff2)) (q (w 0x8cc0df81c90fea 0x1f3c11a81cb038e 0x2d84047410b843a 0xbfc22083a3024e) (w 0x2be40e8856713e6 0x165c4c781cf038a 0xe8629b8535099a 0x14545d28b930aa9))) (q (q (w 0x13321d0c3a10b22 0xe861d08ab30b2a 0x13044f9849d03ed 0x132c3f88afd035e) (w 0x18d4420857b0992 0x156c3fc88e905b6 0x1f3c2d18597131e 0x15c64748a888883)) (q (w 0x2e92468c7cf0b46 0x2eb454281c50a32 0x164446882b7133a 0x42c1d087f50882) (w 0xd7c375444198ba 0x291c245848d07b2 0x92c33f868f08a6 0xc740a38c4d18a2))))) (q (q (q (q (w 0x117c23a8ab30fda 0xe843fa85a30882 0x14f43d487bd0fde 0x31743e787630216) (w 0xe865c285388217 0x24a2220c4270225 0x19e44f048d18b4a 0x243e10e88d08cf3)) (q (w 0x18945694b858f9e 0x17ca569c633105a 0x168c0988c5198a2 0x317626688ec98b3) (w 0x14544b683750a6d 0x135c2c4849f150a 0x23a45d6856311fe 0x2b4c16d4c61851e))) (q (q (w 0x1ef43a3813118c2 0x1fd2569c7cf0b4a 0x1d1c3e78ad318b2 0x2e143b1810b0f7a) (w 0x2b4e1cb89788217 0xa5c62ccb7d0f9d 0x42c3d487cf0e52 0x7540ce82148217)) (q (w 0x318e28c849e98c3 0x31963d48b890e51 0x1582633c8d10f9d 0x106c4454c6987ba) (w 0x8cc3fa858b0e12 0x9fa445c2350396 0x1fc42d381a301de 0x7540fc8afd0b5e)))) (q (q (q (w 0xa4409f8143057e 0x2a244c188c30c42 0x1f7c37685f31252 0x1fdc126877b0fde) (w 0x1f3c5c287630b4a 0x162a635c7bd0f52 0xadc28d84e3150a 0x31be0858c6a98db)) (q (w 0x318a2b8c5710f9d 0x2eb4542855309be 0x98415b899d0192 0x31ac2b88563131e) (w 0x15c63e785a518de 0x914126810b0fed 0x3192085c7a90f7a 0x15c63e785710b4a))) (q (q (w 0x12c1ec835f0c7d 0x122c24680eb01de 0x20ec4468a4708a6 0x18b42dd867d116a) (w 0xc740a385a50582 0x1f7c23a8ab30fda 0x117c3b1877b0fde 0x228609888a098c7)) (q (w 0x3ac07780450b4d 0x16bc09889e702ee 0x17742dd816503fe 0xb6c14882c10c5a) (w 0x1dec3f787df05ba 0x4c422f87cf0f52 0x318c3a388a10b4a 0x15c43b187cf0f52)))))) (q (q (q (w 0x1f3a022c7bd0216 0x9344c1410b8b4a 0x15c62d28ab683ff 0x2dc22eec2310089) (w 0x112450c1cf16a2 0x16746284c6385a6 0x318c3a387f90262 0x21322eec7bd0bba)) (q (w 0x17743b14c63872e 0x31962cd8bc68bbb 0x3142635c88514c1 0x1ef43b181310b42) (w 0x18643fa82d30e8e 0x11602285dd0462 0x25d22eec4650d15 0x3bc0bc4c519186))) (q (w 0x4fc0a185a7010a 0x2bdc13a8ad90b76 0x2a2213aca891252 0x126a13ac2750522) (w 0x7410784b903be 0x18f42e880f5002a 0x2c54123824b15b2 0x3d60cf827904fa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(6,1425454),(9,7140235206648326814405909784174606),(11,9003105606939157643476),(24,112443752355270242096283730),(31,116561923940489),(34,963872587053916246),(48,129207784136843),(82,123615100178952993743429638),(93,65289816507427531120648328),(95,133606165790750),(102,129206173646947),(103,10478165015062468829203),(122,2194765611646822035206084427755023106362446081957195661336),(133,117660630130774),(136,576509136184361030),(137,15052993570294320398402),(140,70370824732689),(155,13651113095330943262770),(171,98416760938634),(173,119859250954395),(174,3383607),(205,1819509228529090594),(210,576524531696156722),(211,1324114368627269638),(212,1324114369164140550),(222,1040432681274515591),(242,2150158270166506314933169543004166),(243,284756435538809090376894529542),(244,10994736881380184383498),(254,1094498968963268755),(255,576523978181894170),(297,14757656497436332810258),(298,132506654998704),(299,11289920815357093109778),(309,9187559541275551695048),(314,2596396037224945256433809352835103),(337,74957828291419568188260376),(375,183624683593798),(377,174243515654635184654018598214331728936994),(379,14794739153262386675778),(387,9187573055922724569288),(391,133605831139541),(393,1044953873154768926),(401,163354646046384696539016463816118745096239),(403,511805949951477851509452113648690531991618),(405,1121528814205984944),(406,465561775529117575924051373723523234676770),(412,136903225057464),(418,9187573055922657452232),(423,12175328519691929477130),(435,1639371844329545772),(440,129207784546474),(441,1044936274593112094),(446,130302598029450),(448,16712098008),(458,3357699278565265350681),(464,1085495065357320284),(467,1012721393541574235948121825294),(469,16107839632),(470,16712081438),(472,12619077197077225750535),(474,1117025214511390934),(475,1121529913717514440),(476,12618090910408166268950),(477,1012735900393173226457181380626),(480,12470404365078758055954),(481,846853145309220565352855535686),(482,12470512453668838203410),(503,75264192537659647664259224),(516,1288059732078313497),(517,119861331779735),(537,136903762043084),(538,1094492921246490777),(540,14942313105852398665794),(544,123314898163166909636870210),(552,132506721845329),(566,247616118703174372530829410332),(567,133606502260949),(584,1585333595462565913),(587,194620672491619),(588,8590860376),(589,194621209395299),(599,1085496717980950733),(614,132506990485680),(615,100957481266341228285886534),(616,7969822190145161576593),(617,1621357445551800392),(618,1621361844068098120),(624,129207784661197),(638,1058466322579603590),(643,1121529913650462902),(647,500915750973232424705161973518060919259202),(648,269902968788200383292715319340),(649,1639371844329504812),(658,8214692838703159068494543284994114),(659,13577853047339735679024),(664,14563672144),(671,1630361895557636173),(675,1878064824006098994),(687,194072392769592),(688,1675405039931916340),(690,7121271971550816567440),(693,1117025764669882573),(696,7584055361),(705,119853948690462),(716,3473536),(723,14351864145614343323654),(724,287236849347309189185243791398),(725,14499438098204019736582),(726,14647012050793696149510),(727,1747451634491162658),(728,14942159955973048975366),(729,15089733908562725388294),(730,1842027226665943074),(731,3449143),(732,38689795660247138023440432),(733,3514655),(734,3547451),(735,3383424),(737,3252489),(738,3350793),(741,3481873),(742,3514641),(743,3547409),(746,136905506963666),(749,3416349),(750,70374851739677),(751,3547421),(752,132506923507916),(756,70370824765454),(757,534854176828931903333271257224),(758,1787984031137497122),(759,529896368500471543287483908110),(760,14499591248083033849922),(761,3539072),(762,136905506881720),(764,183632065593358),(766,3186987),(767,262473513392659557448776171530),(769,4722659243236857823246),(771,2941231),(772,2482304),(774,3547439),(776,34458075464566542386429970),(777,1121530463137759433),(778,11326598117525976858630),(779,70370824765462),(780,16712081601),(781,157788509274192),(782,963870386016215063),(784,3547447),(785,14315123807345938333762),(786,3383611),(787,166579971440682),(791,1693419988129865753),(792,126457260597391),(797,3547457),(798,3187043),(799,2028448957264014187361744988487686),(800,3219829),(801,14647165200672710262850),(802,14942313105852063088706),(803,1085489020191482032),(804,15052993570294655942722),(805,127008761258150),(806,1085494518957547718),(807,8633918497494601515146),(808,3187019),(811,1643868843061641250),(813,3481935),(814,3514703),(816,3187027),(817,108207753244613107694452806),(819,1504264404861640778),(820,4722762843619399516182),(822,3514711),(827,3383643),(828,10588913034053053308957),(829,1562807901146923050),(830,3514715),(832,8966203116540420317386),(833,2629760),(835,136905506873557),(837,8590688336),(838,238052857880624),(840,4722875449006535221296),(843,3383655),(844,3449191),(845,3481959),(849,1117025764334338265),(852,1085494518957662409),(853,3416427),(854,157788509241424),(855,2974031),(860,1121502422369714342),(862,7584055384),(863,188571210792974),(864,13023977838920633810992),(866,3383667),(867,3481963),(868,3449203),(871,16174940365),(872,995415378108162204),(875,133605831188693),(877,544999333566283856),(878,133605831123122),(881,184170278240270),(882,333304857412976654),(883,8966180598543021744346),(884,123616834470152191827386402),(885,282280555275775397087943393298),(886,3408000),(887,3440768),(888,1012721393541574235948121702410),(889,576509136654090262),(890,15503999047),(895,1558304301117038618),(911,3813882065300745560858799776979027927192846367),(926,132506922590289),(953,1288077325875011598),(966,837765196792938522),(970,4722780864068108902429),(971,132506990731457),(972,1094477525197996179),(973,576527279736946744),(976,12765561280206010277917),(1041,1639370194860736556),(1042,8855301942176215605295),(1043,183626025746502),(1044,196819561537603),(1045,1121530463473434833),(1046,3383583),(1047,2629919),(1048,1117019161626460249),(1049,8486186887577791701081),(1050,8929287095548503801968),(1051,19260776496),(1052,1117024659184681049),(1053,1288079525166702614),(1054,10552654622728702066710),(1055,38688024556625685324677134),(1056,3449209),(1057,3088705),(1058,1117012018828288152),(1059,1094503917638443206),(1060,119311441690777),(1061,3383599),(1062,4464621029225822355481),(1063,4722911482202137690168),(1064,13872496542763753201752),(1065,35737819283481),(1066,194065882857486),(1067,576527280542253112),(1068,2891904),(1069,8590655568),(1070,247613398103517356856889933858),(1071,4722884455657577693222),(1072,100617260687510),(1073,12282380438),(1074,3088512),(1075,544999334170386520),(1076,100615380738099),(1077,119311240405195),(1078,72544035642981357741228062),(1079,3022976),(1080,3547423),(1081,576510784042164238),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,828762948495417479),(1085,8929066404872709161106),(1086,11806492730053185962031),(1087,1080983767806247005),(1088,3506304),(1089,576491542320398358),(1090,2351232),(1091,2482463),(1092,108205613165563492789141574),(1093,106394659568507561937592406),(1094,1288079525166702606),(1095,11142315338119512449038),(1096,91280762353385084899541006),(1097,911162559004888571988586995760),(1098,15200662114419358572592),(1099,1094477525801844870),(1100,11437526296992653131814),(1101,1062978716488294539),(1102,166578092195854),(1103,1288059732078305294),(1104,1085469777194254511),(1105,4722659249284775821354),(1106,132506923630800),(1107,1121523864993988761),(1108,136905506832562),(1109,132506923581642),(1110,4722659243235783917582),(1111,10536615994),(1112,1121530463808848073),(1113,10536615966),(1114,3514721),(1115,2892097),(1116,2744448),(1117,132504104665248),(1118,2744623),(1119,2892123),(1120,2842939),(1121,3416379),(1122,1418650926796947470),(1123,105565599572026),(1124,119859653386330),(1125,194072392769584),(1126,3481903),(1127,1445681871819423758),(1128,532528),(1129,34154552728568326877552662),(1130,3449175),(1131,2810143),(1132,3247018808625449877526),(1133,3383639),(1134,1044962122311344343),(1135,3023135),(1136,2066283061724846432270),(1137,576487143736918030),(1138,15680308985535077679152),(1139,1085484072456257681),(1140,9150548936445525671993),(1141,1040432131183337622),(1142,14832853192),(1143,136345415245854),(1144,1117010367546597430),(1145,188572150399041),(1146,1121530462063755417),(1147,1058448728581857446),(1148,1062978718233223343),(1149,2176968032516785356826),(1150,2176963526167573512214),(1151,136905506963634),(1152,1094504467595583658),(1153,3383631),(1154,2892111),(1155,194069171585038),(1156,3416411),(1157,1094503917571162290),(1158,136905507012824),(1159,1450049),(1160,2744607),(1161,157785287868430),(1162,9187528005075795230806),(1163,16644055070),(1164,132504909906065),(1165,16644571265),(1166,132506654916783),(1167,136351656714294),(1168,3247018808625449869326),(1169,7895602824300059607054),(1170,1044962120432017583),(1171,1040432130981970062),(1172,8590467120),(1173,842269348726947979),(1174,9150666030030670061632),(1175,136354877939814),(1176,842269899086766219),(1177,1771099121151404851214),(1178,132505111232679),(1179,1035930179346415643),(1180,70370824732686),(1181,16644964481),(1182,842274297670213779),(1183,132505715417264),(1184,3481969),(1185,4722780858017908998166),(1186,3383659),(1187,1414189110826229786),(1188,11806492703664302841873),(1189,38688024556625686398550030),(1190,1418697662014439474),(1191,6494024117452704669832),(1192,226507985788984),(1193,2028404386284037923462672724082694),(1194,247607957051759257103510880262),(1195,13208332681418425950255),(1196,3416435),(1197,11142315338119445266446),(1198,55616491363022193669849224),(1199,1116976274834137143),(1200,9150422825756194070571),(1201,132506923507913),(1202,129207784038539),(1203,132506923581610),(1204,132506990485703),(1205,1058448728581857422),(1206,134156593750236),(1207,864757652734271518),(1208,13651108582383788974135),(1209,2028463815567242959390476758958098),(1210,1414193508872806426),(1211,13355929156954310008879),(1212,8120926288),(1213,96218408689806),(1214,977391632407462054),(1215,238048227246122),(1216,1044962122311188519),(1217,70372704010266),(1218,13873054995715153657912),(1219,136353804386393),(1220,905332938857906342),(1221,1080959577744744497),(1222,747786514375139103323181146126),(1223,136905507045596),(1224,9150449786876590481433),(1225,886434588447027815095504207910),(1226,16175169744),(1227,134704738697353),(1228,93698650796001910482845718),(1229,136903694680169),(1230,16712106200),(1231,1914089222441615402),(1232,69955552220664109067963232467118645286),(1233,1094477526070509718),(1234,136905573728361),(1235,1094477526070542490),(1236,1540287703315832914),(1237,12618090908207934595091),(1238,238048227246106),(1239,119311374540934),(1240,50583440990256),(1241,133603213631638),(1242,123615100178952993743429642),(1243,136905573982409),(1244,118209782145162),(1245,4722780862415955509270),(1246,576524531696156754),(1247,1094498968359362743),(1248,3948017612971300872214),(1249,265735469839630350),(1250,265739867886141454),(1251,8590688344),(1252,576519582350270546),(1253,127007620407462),(1254,157783878352922),(1255,3209999204295301636121),(1256,132507057684680),(1257,132506990739649),(1258,106114684551321),(1259,1121528813870252208),(1260,4722762847470978908182),(1261,1089990971155439762),(1262,132502963167313),(1263,931027632500442595834974445593),(1264,12765628834750780399645),(1265,4722762843619399516174),(1266,576509132895633425),(1267,1288061931101593622),(1268,391851652568793113),(1269,13872784779737511657560),(1270,70371898548250),(1271,129207783759947),(1272,1099011914909311159),(1273,96768768655499),(1274,132506655146167),(1275,83571004612638),(1276,15503999174),(1277,576510784042164246),(1278,202317723697256),(1279,1094504467595583690),(1280,963875879346765849),(1281,70374851805213),(1282,3247018808627060531226),(1283,8966176086145959026822),(1284,193522637414473),(1285,4722762847470307696671),(1286,136904701575321),(1287,576517383058546710),(1288,1094477526137757862),(1289,8966176068551625236614),(1290,100616455266454),(1291,12282175623),(1292,136905574031573),(1293,576493191252230170),(1294,4722911466257004249113),(1295,175934276632641),(1296,1657395039200706608),(1297,130307900211400),(1298,190773858107472),(1299,972895730300797011),(1300,129758143275051),(1301,62129655578712),(1302,1288077325875011610),(1303,1089973376754573478),(1304,1121528814205984976),(1305,100617193570454),(1306,950360688727310483),(1307,136904768684199),(1308,136904701657304),(1309,127558852821175),(1310,136904701657271),(1311,11584965138294637936671),(1312,1044962122311319752),(1313,14563672156),(1314,7302553858654636807934968194465862),(1315,12765561280205473407007),(1316,14026801240),(1317,123617129618057371515715618),(1318,15838650461),(1319,136905372827856),(1320,55497419007053436558229601451265015874),(1321,11437373169657520209951),(1322,4722780858020794720273),(1323,4722875446808048697361),(1324,3652689537965578338310),(1325,1062978719844090060),(1326,14832107608),(1327,73146875099735434166681735),(1328,157232243359761),(1329,183631797157902),(1330,3394610777814538207258),(1331,101167352135815),(1332,1044962122311344342),(1333,360326455177199633),(1334,1121530462130938039),(1335,116560246309013),(1336,193519952724033),(1337,12953264273),(1338,10551947470166701629457),(1339,70373106712624),(1340,12507189738243388162054),(1341,134156726722611),(1342,117655865073694),(1343,136905372475576),(1344,101167352135857),(1345,101167351095335),(1346,136903761952921),(1347,238052857880632),(1348,8590467128),(1349,7969961814928219381895),(1350,792729753094414482),(1351,4722875448457517793350),(1352,837753101695549498),(1353,13318846477486608433158),(1354,1085496717980942540),(1355,16711876821),(1356,1099010266179010764),(1357,70372703944730),(1358,1121502421899804825),(1359,175933739761729),(1360,1099010815867715793),(1361,127005875183766),(1362,136905372819672),(1363,901329760518984575619112189995),(1364,136904768684215),(1365,136904768684185),(1366,136903694426217),(1367,193528610160753),(1368,14563672177),(1369,14832697501),(1370,23623245916),(1371,8590860380),(1372,136904701575361),(1373,136904701575351),(1374,1121523865061171353),(1375,950329897300754523),(1376,9187564037178396377293),(1377,842273192118280246),(1378,9150404751430072582169),(1379,8597155617033971507350),(1380,819738703186042934),(1381,237503102287952),(1382,1058448728716075162),(1383,1094503917571096746),(1384,869290946491195534),(1385,8121098332),(1386,71031291804394930120867886),(1387,123615100291544634567647238),(1388,117269494144196338226946082),(1389,122407096840658888262115334),(1390,409875948964806685),(1391,1441222253865246745),(1392,122105197422654854925770786),(1393,133605831155925),(1394,792729752825897095),(1395,129200267509790),(1396,475424591429361582716973351048),(1397,8633913992245169733770),(1398,1085463728604979342),(1399,127558852821167),(1400,1058470171877130378),(1401,579421831705618402075377877039),(1402,106113610752145),(1403,3506241),(1404,15637799054),(1405,8966135553747701547142),(1406,127005405601962),(1407,1288079523287638030),(1408,1360178899908419598),(1409,1630433364417462314),(1410,1950150451093954574),(1411,114912589840528),(1412,98416425255046),(1413,8966135548799832473746),(1414,8929066404873044705419),(1415,1040432681274695830),(1416,127008761372873),(1417,4722830402015615123478),(1418,11437499272096421175334),(1419,21475369016),(1420,11584821018158692687911),(1421,2176941006520437751822),(1422,1040455773099180175),(1423,1121526065225498841),(1424,1090003058870067217),(1425,1121528813870399654),(1426,8707845098571758911578),(1427,1121529913046163639),(1428,9664061455),(1429,1504258906229702670),(1430,13577380161131920097297),(1431,70371898548246),(1432,62128313155598),(1433,1080966175620202523),(1434,183626025746446),(1435,70372704010282),(1436,105557411618831),(1437,8929021365024385925136),(1438,824256600088977543),(1439,1040455773099180166),(1440,1094503917571063974),(1441,1035945574924869696),(1442,1094503917638443174),(1443,12416573610),(1444,1116978479696125980),(1445,1117012564556595289),(1446,837755298839748666),(1447,227054520451086),(1448,132506923630768),(1449,1504261105521393734),(1450,1504261105521393678),(1451,968374537145409671),(1452,8670987648018593210506),(1453,1058470170803527855),(1454,129205167136943),(1455,96768768483463),(1456,96768768532615),(1457,806241102067851402),(1458,6789226074625692450954),(1459,136905573728423),(1460,1188999232510689289),(1461,4362534960),(1462,117112015749264),(1463,8634116660276386717862),(1464,128655344214191),(1465,134705611301043),(1466,576509136184287280),(1467,13355929156955920621615),(1468,70374113493006),(1469,576519582283071502),(1470,532536),(1471,136905574121665),(1472,6174736449),(1473,1085497268139327673),(1474,117660630523990),(1475,233653804810310),(1476,70373106704409),(1477,70376328085574),(1478,1044952773643403353),(1479,136904701657263),(1480,128105386918038),(1481,128658095595687),(1482,136126905203972540194209550650157849239558),(1483,4722875438009204072474),(1484,1504258906229432337),(1485,127558852591801),(1486,1067482316517802038),(1487,1085495066968326288),(1488,13208386729564038815782),(1489,85771571306524),(1490,1053944579198673062),(1491,1612345848116207654),(1492,96768767614991),(1493,101167351849095),(1494,136905507012792),(1495,136905506619559),(1496,1121530459983372438),(1497,8966180598543021457582),(1498,8707921672960638042283),(1499,1062978719843827886),(1500,1089973376754573489),(1501,1558304301049856026),(1502,1630361895557619754),(1503,981870491076845706),(1504,977397680794960023),(1505,968375087236792473),(1506,8892389116999019921579),(1507,113643749955257346237980728),(1508,123615100178952994481725446),(1509,1012654900665982928595003260938),(1510,133056142172327),(1511,1932092074401251350),(1512,1085463728873414798),(1513,788223404419457159),(1514,1094477526137757831),(1515,18777373889419200718953653516160606242),(1516,8634121186418619629703),(1517,136904030462136),(1518,824254950485901447),(1519,8670987630975357599883),(1520,648580472037040158),(1521,1040432681274720431),(1522,127005942538390),(1523,1040455773099319430),(1524,120409946644614),(1525,70373710807054),(1526,101167352111254),(1527,100617059246230),(1528,576510784042164241),(1529,981870484633411611),(1530,10552519480646496935950),(1531,579421830598376856809151651854),(1532,9187577554573475643545),(1533,1085484072456224913),(1534,8120893520),(1535,8633913992795529732231),(1536,85768014356507),(1537,6862891406993494630427),(1538,963872585039691799),(1539,69518842685763405895426071),(1540,100953939833753197487767566),(1541,15385066493217536729117),(1542,27505239328232134907518990),(1543,31131869213123432016953358),(1544,32342123247851515010080785),(1545,9150620988537844391975),(1546,1504242962169978911),(1547,12322888959833321889823),(1548,11437373169657520111647),(1549,10551803352778528759833),(1550,97318524502158),(1551,1441222257086570543),(1552,1855553422804656175),(1553,1441222253865263129),(1554,11437247068317056983059),(1555,118207768879242),(1556,216198623187427350),(1557,157233317142550),(1558,576527277119430704),(1559,1099011913835569335),(1560,29058670648),(1561,175929981149209),(1562,555401974442502808212001465974608200671298),(1563,1058470171944239243),(1564,837770698042949747),(1565,1040455770481934478),(1566,123617129618052973334986786),(1567,1040455772965273766),(1568,1094495120135913672),(1569,1058442681200525451),(1570,1914089222441812010),(1571,157233317142554),(1572,963137300016918435382201303046),(1573,7895909072372517560347),(1574,8043744256832137814066),(1575,96768768655375),(1576,1878064270491967514),(1577,767576023550124882096065527823),(1578,2176904968926251892750),(1579,963137299869344482792256454666),(1580,117660629778488),(1581,132506923622576),(1582,1085497267401220272),(1583,12416188481),(1584,96768767647783),(1585,544997684231471129),(1586,13872496542763753201720),(1587,117660629778480),(1588,1675405039931908148),(1589,70370824765457),(1590,136905372835993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18841258c251305 0xde417f42478be6 0x5e2125c537127e 0x4fc62445d184ee) (w 0x231646282c4984b 0x83a624c0eb18ad 0x126c25a4c57919a 0x10ac24346938d26)) (q (w 0x31c60ef8b3698df 0xb62639c5a504e9 0x188434c8c3301ea 0x17cc377863b0c1a) (w 0x14545264c758b4a 0x23a46398c74949b 0x1dec3f787df0ff2 0x31c2639c7a90f9e))) (q (q (w 0x141c47f87f3048a 0x132425a849318eb 0x1a640cf85630b0e 0x1fd263bc7a90dde) (w 0x8942648c7996a2 0x7410684b7043a 0x75c0cd85b1002a 0xafc13f87f303ba)) (q (w 0x31dc3fb824d18e2 0x1a6458b828f0522 0x230c31d860d0c42 0x1bb42f986ef048e) (w 0x16943bd87ef0fbe 0xeda63dc7a9033e 0x31f621f8a850a32 0x1e4c3de8c7b18e5)))) (q (q (q (w 0xb62639c7cf008a 0x23a45be42d9840a 0xcac3fa4c7b8f9e 0x824285821d044a) (w 0x12743f981df09e6 0x1aac3068c750926 0x31d63f886ed0be6 0x2a143f985191201)) (q (w 0x17d43948c7103aa 0xa3c14b8273057e 0x1ea43768b7d1186 0x1e4c2d287f118ea) (w 0x152263ac7bd008a 0x125c634c54518d2 0x16bc2da863d0daa 0xb6413c463d8522))) (q (q (w 0x188415f81d70c7a 0x17cc46189590c76 0x1fdc1268c710dda 0x1ef43bd87ef18ea) (w 0x169402287930f52 0x127428342d98ada 0x31cc16c8c7a8c7b 0x5cc3b142d98f9e)) (q (w 0x1d1c098876298e7 0x31ee1618c7585a6 0x87426484cb18f1 0x5400e820d096e) (w 0x83410e8b5098f3 0x132426580190fea 0x1a5424d84b50972 0x254c63c827d187a))))) (q (q (q (q (w 0x1fcc63d81dd03ae 0x67c3bd87ef0fbe 0x30f60ef8c7a8937 0x75c14a8c7912a9) (w 0xafc13c827f03ba 0x67c3bd87ef0fbe 0x31e4126849a98f3 0x188434c8c3d0fe6)) (q (w 0x1bbc12388c30c1a 0x126e0cf86ed0be6 0x192c3f681b5140d 0xdc41a182ff08ae) (w 0x31ec0ea82bd159e 0x9142ac86dd075e 0x1fcc24e88810cfa 0x1fc437688c3187a))) (q (q (w 0x260a15ec59d0936 0xaf62ce82bd18ea 0xaf43fb8c7512e9 0x1ea43de86ed1186) (w 0x167416c80450f26 0xacc63b42bd8ff2 0x192e1a18b348937 0x31cc3f981d50a12)) (q (w 0x25d463882bf04fe 0x126c3fb84a1049a 0x17cc32e88c30c42 0x12b40cf88810dda) (w 0x18643fa85a10f52 0x1fb626f8b7e8937 0x3241304a078ac6 0x126c50387f0959f)))) (q (q (q (w 0x1ef4022879305b2 0xf744b94b7f857a 0x124c2a2854904de 0x3134223864b0a12) (w 0x2c54123827f18e6 0x19744c1877b0fde 0x17cc31089591102 0x75c0ea8c710fe6)) (q (w 0x168437688c3057e 0x156c3f64247849a 0x149a325c4930a8a 0x192c28184c10a16) (w 0x754123819d040a 0x256435d87f3057e 0x1bb42df8c711186 0x1fc45bf87f7049a))) (q (q (w 0x1e4c3d487bd0936 0x18643fa85a1008a 0x14da022c2d9057a 0x159c61f42058a2a) (w 0x18743b14247893a 0x92e1f6824a857b 0x291a16cc49d167d 0x19cc218449b8692)) (q (w 0xe8c47345278be2 0x212c580828a8be3 0x192e456863301ba 0x1c22473c1df057d) (w 0x874301807f0482 0xafc05b861092e7 0x27cc5b146118586 0x2c060dc8b0f050e)))))) (q (q (q (q (q (w 0x317a450c2351141 0x27cc5b24b638b4a 0x8d45bfc1ab16cb 0x30fe10e8928987b) (w 0x30f2626c1ab145d 0x1f3c3fa804516c6 0x31d62718b5098e7 0x97449f834507a1)) (q (w 0x15542fa855315c6 0x3e400443d18ac6 0x31e65b187ce98ef 0xa7c3748c350931) (w 0x1dec3f787df16fa 0x16fc35d868509d6 0x23443f887f90b4a 0x16fc1cb8894986b))) (q (q (w 0x30d4580821d0b4a 0x30d63fc80450f26 0x8ac0cd83970a49 0x132c3bd87ef0fbe) (w 0x2df446885a5053e 0x2c02292c7f90fe2 0x149402285a5187e 0x1f3c63c8c350fe6)) (q (w 0x2eb2292c79318e6 0x6ac10c4c358396 0x158c5b38b6498e7 0x31fe20d899a98f7) (w 0x222e2df86851115 0x222c63d8c4d0089 0x1e4c2928b63008a 0x1232292c7cf0b4a)))) (q (q (q (w 0x22d42bd888b949a 0xb6c31a86391082 0x8145a8838f0992 0xa3c3fc85a5038e) (w 0x28ee0e78a3a949b 0x1fd4341c68310f9 0x29362d2828f149a 0xe8c384822318cd)) (q (w 0x2acc4b6856705fe 0x2e1410284cd05aa 0x2d8e29285150f9e 0x2d8c2508bb512cd) (w 0x2d8e28a85250406 0x28a61618a2908a9 0x2eca5c2c38f12f1 0x29345dc4bb38a2a))) (q (q (w 0x316c1018bb3008a 0x29363e7852516c6 0x1fd45b1c22511a1 0x14943e78a4d1767) (w 0x91e28c8246949b 0xb6a5dac5bf1841 0x1fbc468821f0c22 0x18cc0ef804504e2)) (q (w 0x16942f985bd0b7e 0x144a308c53d0f7a 0xc1432146578cae 0xbfc35a84b307ae) (w 0x1c2428984c90746 0x87c29a8537099a 0xd8c494821d0446 0x12545bb84f70a16))))) (q (q (q (q (w 0x1f7c28f86110fee 0x1aac3f881df0fde 0x1ef437786990dda 0x307c3fa43d78b4a) (w 0x16942df863307ae 0x18ec50f43d78fe6 0x2ddc01b86b103a6 0x142c4e583170926)) (q (w 0x14d429c84c1098a 0x14e201bc4db0366 0x1ef2308c4d9074a 0x88c3848045006e) (w 0x169401bc8d1043a 0x29345d983d70fe6 0x31d21ebc5250f9e 0x228a526c8d1043a))) (q (q (w 0x23fc1e88245051e 0x144a1e8c0450f7a 0x13dc2da83630d6e 0x31c4355824916ee) (w 0xf443fb84950dda 0x77c28f877b0fde 0x24a410f821d0f7a 0x1fc452687f3093e)) (q (w 0x21ac28243d18b4a 0x25cc15681d50b16 0x22945a8882b0ad2 0xf4426b85a50a2a) (w 0xdc3f948a3808a 0x2ecc2d283d11146 0xde29287cf07ae 0x162a1e8c86f0a55)))) (q (q (q (w 0xf5e15784dd087e 0x149637686ab09ed 0x5dc49c801b1849 0x22042dd8089041e) (w 0x14aa451c599119a 0x17e42824a4d9336 0x2dde044888c8bf3 0x7f25d9c4e505fd)) (q (w 0xd244bb41fd84ba 0x2ee614c82da92ef 0x1cfa610c2231361 0x185412b4c758532) (w 0x185603e877284af 0x2d9263dc855091d 0x4bc2d84c81836e 0x5e40bb80f101da))) (q (q (w 0x16b42eb814c9907 0x16b60448772829b 0x5e42ebc887041d 0x67406e81d5110f) (w 0x321614382890596 0xc0c5048393120d 0xc2442f881a920f 0x32261cc8700990f)) (q (w 0x322e17382eb0809 0x81c646c2190019 0x323e10e8071033a 0x2de0c780b704ad) (w 0x22b212bc3d308b9 0xc244ab43d380f6 0x16be14885ae92af 0x324604180870299))))))) (q (q (q (q (q (q (w 0x16225e9c1ed17a5 0x139c2c54c93950a 0x2d7e1198b5e992b 0xc0c20f839313b1) (w 0x674026820e8607 0x3459c893893b3 0x88c1e94c978ebe 0x3266111892887a7)) (q (w 0x326e1cc83970e25 0x197464ec3fd0715 0x327e440885b1272 0x3324ddc1331375) (w 0x83c25c834303aa 0x3360cf8309182e 0x1312650c88515fd 0xcf42214ca389be))) (q (q (w 0x32962c4858707da 0x138c653c2410a71 0x257c56287209953 0x257c4c88724958b) (w 0x1874074871a92bf 0x39c615499187f2 0x31ce1198c729957 0x32b60d58a330431)) (q (w 0xbfa657c3db08d9 0xadc0924cb189ce 0xfec2294cb38076 0x3640924cb58cfa) (w 0x32e65da876c996f 0x14e265dc2250f65 0x14645424a499492 0x238e0cf88e2997b)))) (q (q (q (w 0x20465fcc490c45 0x115457f83d906be 0x2424192887108a6 0x1bb434585f3138e) (w 0x330609984650c2e 0xf641af80851729 0x114c22a8aff077e 0x271c484832510e2)) (q (w 0x1194376868b0be6 0x16ac2e94b958266 0x88c3464cc381ee 0x207c28a881a998b) (w 0x33265ca87da998f 0x185a665c2991511 0x32d64e38881196a 0x26ea666c2ab0511))) (q (q (w 0xb440c449bb88ca 0x33460798b2e999f 0x2882669c30910bd 0x89416e86371282) (w 0x335e66887b299ab 0x335c28d8c5f1925 0x142c006859119aa 0x138c120853498bf)) (q (w 0x336e079893899b3 0x33765da8cd919ad 0x346678cdf98be 0x338e66887a499c3) (w 0x2dd2670c00d19c2 0xdca5bac225072e 0x22d4295848f0992 0xb7431b86391282))))) (q (q (q (q (w 0x1db415b8225072e 0x34670875f075a 0xdbc542899c99c3 0x33964c785630a0a) (w 0x3362673c3f908fd 0x16843ec8ce998da 0x333c676c5a519d7 0xa643804ce199c2)) (q (w 0x16b43b84cef8e2e 0x23942f345ad8f6e 0x207c2d68225072e 0x332c5da87b291cb) (w 0x239628588e5176b 0x343db8cd10ee1 0x13241c78ca699e3 0x210445a857f091e))) (q (q (w 0xa6416d86350c72 0x16ec57b4ca78842 0x4ac67ac17719e7 0x11a41d3811299ef) (w 0x216c4e388710722 0x31042a94cf98be6 0x33ee27284db093e 0x22467ec90719f1)) (q (w 0x1dd43d3875b0e7e 0x33c42108ca70f5a 0x2396168800d11ca 0x22407982251159) (w 0x2ed43db8771103e 0x136c5958814976b 0x87429b8535071e 0x3cc2f3865b115a)))) (q (q (q (w 0x1edc3b885ad0112 0x1a144818b2a99e3 0xe3c26d8a710f5e 0x90467fc5370a6a) (w 0x1084653875b0112 0x344728bb519e2 0x3404671875e9a03 0x246c1688189001a)) (q (w 0x8945104ce199c2 0x338e0e2828a9443 0x16442c485870236 0xd5c2824d01855e) (w 0x14ac63f848e9a07 0x18dc31c8941116a 0x31fe112839705ba 0x5541648a670011))) (q (q (w 0xe9c3538a448593 0x1a641c98309092a 0x1bbc64f881310e2 0x205c2518a3d0be6) (w 0x1f9c40587850ada 0x2468186a7903a 0x321412d82c7142e 0x1db43a880890592)) (q (w 0x336451ec2af127a 0xabc1688d0118fe 0xe5c64f4d01801a 0x28ac3ec4d058fb2) (w 0x161c674841b0992 0xabc28585910b12 0x341c66c8d049a0f 0x34680875f1672)))))) (q (q (q (q (q (w 0x192e32582dc99b3 0x33841688cd90311 0x62467683f908fe 0x31b429a4cd985a2) (w 0xbec49f8cb698db 0x2246424cb7973e 0x1da41c78b129a03 0x16c0df81b3014e)) (q (w 0x1dc4004842100aa 0xb2c06e81171a02 0x96c5088bd50512 0x334c6634055927a) (w 0x1d42589c821102a 0x1e1440587e719f2 0x10844838a4917ab 0x142c0448cd51626))) (q (q (w 0x1da4669876a9493 0x29265248b138ede 0x321e4108c871029 0x10844838b7517a9) (w 0x2245248535190e 0x13f42844a499626 0x6cc0e284a11492 0xa2c0ce8a17037e)) (q (w 0x283a524c2c7127a 0x2cbc3b887690842 0x2dd61fc84a317ce 0x2468185151971) (w 0x37407e8b75165e 0x2dd649e82c71492 0x240f881b31625 0x299c165819d1a02)))) (q (q (q (w 0xb2402a8b75050e 0x15649e82d1001a 0x1f743a1842119f9 0x1de43e6875f1672) (w 0x246c00680550fa6 0x339c66c82d10312 0x374597405599c2 0x338415580549627)) (q (w 0xe5c3608ab480ab 0xfd61fa8a6e8d83 0x2dd63a881331001 0x22de55a88b710f9) (w 0x8325eac5a70d65 0x183443889490ba2 0x149a2e8c2230c76 0xc6420c4c878642))) (q (q (w 0x334e3228ae09973 0x2b2e1cc85d11595 0x20343fd84490061 0x19cc17b8641094a) (w 0xf7c19084310cea 0xe2c24782e906c2 0x197c34786cd0712 0x11b217bc3990ba2)) (q (w 0x28845ce46418ff6 0x142c32f86c31812 0x132426287f08ce7 0x14ac0ce819f0602) (w 0x240c4a0820d0716 0xb7431986371096 0x33a43fa8397044a 0x1f3c3d487630112))))) (q (q (q (q (w 0x5dc23286788ceb 0x2dd440088170112 0x2bfa5bac7510eda 0x2e7623286798cf2) (w 0x18dc4a08aad0a55 0x2ab61cb822505ba 0x1e144058b951039 0x1d443f3876d1002)) (q (w 0x1d7c66487d09813 0x1f4c3bc87cd0e86 0x229c2718c09155a 0x11f421d8381056e) (w 0x2ab6676817d0cea 0x2f24220c3910881 0x5dc504848d0916 0x18cc31c882d116a))) (q (q (w 0x11ac23481129813 0x1234220848a9993 0x28240778bc91992 0x20b445a817902ee) (w 0x22416d86330c72 0x1fe447487630e8e 0x1fbc3bd87cf0f52 0x110648d800d0fbe)) (q (w 0x1d0c3af8cc10fa1 0x1f4c3bc87cd0f4a 0x142c2768b2499b3 0x288455a8343089a) (w 0x250445a8177166a 0x18e40ea882d1206 0xb7430186330c6e 0x217231bc089044a)))) (q (q (q (w 0x87c1c98b258722 0x1234245826d07c2 0x1a140b182db05ba 0x178c41685db0c66) (w 0x2014232813315fe 0x1fac40787890eaa 0x87c5924ce18112 0x1234245826d07c2)) (q (w 0x58c16d82dd1412 0x20b42ed86330d0a 0x119457f81330bc6 0x1dd43d387ab0e7e) (w 0x2246708ccb0f5a 0x1d6c665877084db 0x246c66c826d07c3 0x1104136c00d08fa))) (q (q (w 0x34667817d155a 0x31fc3fa4aad80aa 0x1f3c0858b2599d2 0x2ab41578055001a) (w 0x338c453410b999e 0xabc085810119b3 0x2c14145410b955a 0x212c00d820c960b)) (q (w 0xb7445686331812 0xa7c6694c098112 0x2a24213842b0722 0x1fbc3ef89c712f2) (w 0xa2a669c00d0ef6 0x338629c81c51626 0x1fbc3ef8cd31811 0x1d8c0be87470ef6)))))))) (q (q (q (q (q (q (q (w 0x16cc6644cd3801a 0x2824058812f0036 0x212c45a8177041a 0x22b43198639105a) (w 0x2de2671c08905ba 0x28404f80650686 0x32141638ce1071e 0x285c49e800902aa)) (q (w 0x87411287f50556 0x1d8c0448cd319c6 0x333c0be874708fe 0x1fbc3bd87cf0ff2) (w 0x1540068aad0fbe 0x149a02ac10b1236 0x123c190836108c2 0x1a3c1c58389091a))) (q (q (w 0x20141cc8cc50cbe 0x1963f5880f0e2e 0x3332050cc990df5 0x90429b4b7984b6) (w 0x2ad41c7881f198e 0x242434289e1091a 0x119457f85e3105a 0x3404488050eaa)) (q (w 0x334e0808b78990b 0xaac14581c50741 0x302410e82251002 0x1fec3be87e10e92) (w 0x1d445c285388743 0xa2c0e281bf1942 0x2241d086370556 0xc641f584188743)))) (q (q (q (w 0x21241d2812505fe 0xa2c5f281c50a72 0x15ac01d82ab142e 0x338c10e82251002) (w 0x1fec3be87e10e92 0x40466983a108be 0x745f543eb88fa 0x51422681130b66)) (q (w 0x22d40bb8a090162 0x17cc440893910e2 0x11843a2874b0e76 0xe841f5846508c6) (w 0xe8623e80890202 0xfae006847d190a 0xaac12089350515 0xe3c1cb876d0c6f))) (q (q (w 0x1d9439c846512f2 0x42c48d83eb0ee2 0x2ab402a810108fa 0x1f6a5c2cccf02fa) (w 0x1d7c3e88b9516f2 0x1f4c3bc87cd0e86 0x404667817d170a 0x42c48d805508fa)) (q (w 0xf4a02acaad001a 0x1ec49c410b81e6 0x2ca466d43d381e6 0x2ab46448c9e955b) (w 0xdc556c5a51652 0x169402a800d0142 0x123420e864896f3 0xa442da8cc90916))))) (q (q (q (q (w 0x1a1445682db043e 0x1dcc181882d0c66 0x1f043a0808901e6 0x1e8c3ae87770f76) (w 0x2e161d6876c8c93 0x32164948b95844a 0x4c467a4ccf99a2 0x333c3ad873f0112)) (q (w 0x16940be800d0c92 0x192602a803716f2 0x3322667c91b19a1 0x122c14f821f0b6a) (w 0x18cc34282db05ba 0x4c44838177105a 0x1edc478873f0112 0x1eb43ba87a70f46))) (q (q (w 0xf8448d8037199e 0x192448d8b7902fa 0x1d7a324c055001a 0xf4e00687a507a6) (w 0x83c11081dd12a5 0x13140ce8c2904fe 0x1f54180830b09ae 0x233432d8b990716)) (q (w 0x1dcc2f285e70b6e 0x1f343bc87d301e6 0x1f643af807f0732 0x1c141e9891b0b42) (w 0x1ee43d28037001a 0x325a185c0550c92 0x1d7c3d283d381e6 0x2de4675891a96f3)))) (q (q (q (w 0x15401b86490616 0x17cc06e8b048617 0x1ec15786499272 0xc2c38182230eba) (w 0x44a582c055001a 0x16ec3788cf9083a 0x220409783930722 0x1eec3bb878d193e)) (q (w 0x343ae80890f82 0x17d40e28a2e8de3 0xe4c6644b798b16 0x22d41d38a710916) (w 0x18e416e4c298b76 0x5f43788740999f 0x2c1602a8037160a 0xabc669c4e30b15))) (q (q (w 0x339e122898299b7 0x2e7a675cb290c91 0x262c66d843f09c6 0x341578ceb043a) (w 0x2243244ceb8616 0x2ccc67a4ced855e 0x6744ad874e99eb 0x5dc14582050262)) (q (w 0x16ec30680dd071e 0x22042f98939193e 0x224157800d19ea 0x5f4676821d044a) (w 0x15401b800d19d6 0x346428b050616 0x17a609885e892b7 0x28ba582cc990e05)))))) (q (q (q (q (q (w 0x21c46414ceb8366 0x29c4662868e9907 0x1a3a676c7030732 0x16d4664848b1906) (w 0x87c16d829f15c2 0x1d04614863905ba 0x2244838ced02fa 0x1ddc3dd87c10842)) (q (w 0x327a641c0370f96 0x309456c4ced8732 0x3c4438829f02ee 0x33d659785f31512) (w 0x1c1c37e870d0e2e 0xdc59489290446 0x154006895b1906 0xa8c13482c099f3))) (q (q (w 0x230c31982a385b6 0x4c40bb85e3105a 0x1cec67a4cfd8eaa 0x5dc09887450e96) (w 0x15e23a2c5f310e2 0x33f2682c4ab094e 0x24a410f80890e8a 0x4346418cf902fa)) (q (w 0x9c402a8037001a 0xb6a3a2c95b0616 0xe4c3198cc91496 0x292e42d85bf138e) (w 0x1d5c3b087670842 0x1bec0be87390ee2 0x34494821f0446 0x1d144ad8055006e)))) (q (q (q (w 0x256e0df85348e8b 0xabc144811b19a5 0x271609889c49907 0x1c123a2c5a50e89) (w 0x31f42fa4ced99da 0x5f42f4874298fb 0xdc0068b3919da 0x1d7c02a87450f72)) (q (w 0x2f3451745e98e8a 0x14544c78bb7179b 0x914313888e99db 0x146c58f462783be) (w 0x336c21f8a85173e 0x33b43eb8627043a 0xabc3dc818908ea 0x246c2d087d91906))) (q (q (w 0x1d1459c830b0bd2 0x189e23f8055001a 0x189c0be89c50e85 0x1543dc800d1672) (w 0x16843ec8c83048a 0xc2c2f4891b0e8a 0x8142668b068617 0x1d7a2f4c5150a0a)) (q (w 0x2c12185c7450616 0xe0417b46278b4a 0xbde2b685a51596 0x75432d86730bf1) (w 0x30342f388710f62 0xbdc3d58b771822 0x169408682230732 0x1c2c6798b7685ef))))) (q (q (q (q (w 0x11f41fc82f70bf3 0x336217bc43b1652 0xbdc339c101055e 0x109c32042f7801a) (w 0x282453883610e8b 0x174432f868f0712 0x20143d587e11596 0x171a4e2c3990b4a)) (q (w 0xdac0338b690b86 0x26404b820d091a 0x75c2e588cd0d0a 0x27942f3882d03ba) (w 0x27140a38b77181a 0x17e42d282230732 0xa2a033cb2908fa 0x252404cc19d051e))) (q (q (w 0x20b44668633041a 0xdac3a241d78bce 0x25c504848d14e2 0xe642d285cd116a) (w 0x16944028ccf0fc2 0x75c5bb41dd8446 0x75e2d2822303ba 0x266106809905bd)) (q (w 0x19c08081d70bf1 0x11f4086862705ee 0x57c02a800d1652 0xb72033c30b0312) (w 0x2a7c10241d78b4a 0x2ad43e2838f0f8e 0x18cc34289e1091a 0x2bfc2f1882d1212)))) (q (q (q (w 0x1efc3a08089169a 0x33cc5fa41dd8b4a 0x15400681dd0112 0x19c0be830b08fa) (w 0x2334319809880cf 0x28204cc5e7105a 0x286033800d0b4a 0x1ce423285711709)) (q (w 0x2f0a0eec47d0eca 0xbde544828f19ce 0x5f460081dd07c2 0x1d743b285a50142) (w 0xc2c23e805500ce 0x10ec55287d880cf 0x1f5c440891b0b42 0x1c141cc83890692))) (q (q (w 0x246a050c47d0fa2 0x2ad43ec888119d2 0x2840be874308ca 0x20b42dd865b0d0a) (w 0x2ce43e8888d0bce 0x11f403387b90ebe 0x15602a800d0616 0x192a033c4d70b15)) (q (w 0x75410740a18b4a 0xc2e2dd8afe83bb 0x15c620d84811499 0x1a2c484835f08a9) (w 0x29ba2e1c4630dda 0xfc6093811f07e2 0x171e1c58c8714e1 0x16943db810b0e2d))))))) (q (q (q (q (q (q (w 0x137c27188128217 0x17e60ce819f03a6 0x8942fc8999041d 0x233431982dd043a) (w 0x17942f3882d0b6e 0x17e62d280f30ee6 0x20b40bb804d0299 0xb7407880ed0c66)) (q (w 0x5362d28603115a 0x14d2050c0890141 0x8744c584e318be 0x5dc416863305ba) (w 0x3404485a50256 0x162c19f8b9e8c4f 0x262c38084e30bf2 0x30a22fcc21d0446))) (q (q (w 0x1e9c39f8c89193a 0x63407989030f5a 0x180c45686330c72 0x22431385f905ba) (w 0x17e615b85a5001a 0x1a3c23584690b8d 0xe642e88acb0cbe 0x1fbc38487a90e8e)) (q (w 0x169408685f90fbe 0x15b4168800d0112 0x169466f800c8b8f 0x16942e386750b8e) (w 0x2ee408545c7801a 0x42e41686330b4a 0x23945da8ca719e1 0x1dca2e8c5a5001a)))) (q (q (q (w 0x42e00680890216 0x1edc1118ce31841 0x1e9c39f870111e2 0x3408587ad0eea) (w 0x87467f410b8b4a 0x18e447282dd176a 0x1e9c39f88f11852 0x42c2e887ad0eea)) (q (w 0xb4400680890b4a 0xb442e384410b8e 0xa2c00f83f08217 0x31b200fc0fd14ce) (w 0x28410e898b09c6 0x28608582af001a 0x16442c48cbd0d4d 0x31fc6748751147a))) (q (q (w 0x28467b8d0104b6 0x3404485a5055e 0x28608582d108fe 0x18cc50f81530591) (w 0x16940958177105a 0x2922164c00d0112 0x340412d85a51626 0x30a431c43f1801a)) (q (w 0xb2415583f08883 0x42c168847f0142 0x25c0b081768143 0x1a3c2e685bb091a) (w 0x88c1cc8cc5199e 0x1c22164c0890b4a 0x169415782c9164a 0x285c00442c98e8e))))) (q (q (q (q (w 0x30221f8c15502a6 0x49a2e3c5a519c6 0x74c1418a4b0836 0x1fbc3ef85a50a5a) (w 0xfd4094452d8ef6 0x23b429685970d46 0x96c670803b074a 0x8741f885a51a02)) (q (w 0x1c2411287f5043e 0xb243fc85c70446 0x1f7c3f7877b0e8e 0xb4408580a10556) (w 0x286006805508fe 0x162c2c485691961 0x1dcc65d410b950a 0x169431d887105ba))) (q (q (w 0x142c5108cd68593 0x1b0c66e851b0b4a 0x2242d2810b0592 0xb2428d8cdc8593) (w 0x2ab415b85a50216 0xb260508037001a 0xfc623880d702e1 0x99a085c2af0215)) (q (w 0x454144828b175e 0x285c004806b02e2 0x1ae23c82af16f2 0x3e414581c3023d) (w 0x22035c06b01aa 0x1aa08ac151029e 0x42c50b8115055e 0x154164847f00d7)))) (q (q (q (w 0x45605082d50142 0xb262d28cd10f45 0x11c607985a5165d 0x234404485a519e9) (w 0x1eb43ba87a70f6e 0xdc00682c908e2 0x11c64b0881a8593 0x10840a6844105b9)) (q (w 0x1eec3e085a50112 0x27642d8414d8eee 0x37407880ed0516 0x1834438817702f2) (w 0x13241f185788883 0xe3c1c885390c8a 0x1a3c370848b14e2 0xa3c14f8ae10882))) (q (q (w 0x169404489070842 0x27745384441843a 0x18e442088b50afe 0x1f1c22082db0c6a) (w 0x10840a6821d044a 0x1ddc3dd87c10f96 0x18da0a6c4470b4a 0x327c06e8441871e)) (q (w 0x207c04485a5165e 0x341118717044a 0xba41c6452d91a2 0xafc0c68cf505ce) (w 0xa3c1448d05048a 0x37432e85bd0db2 0x2bdc2f985bf1512 0x22421085a5165e)))))) (q (q (q (q (q (w 0x11fc0a6852d11a2 0x28401b81150592 0x11341c440a1801a 0x229a0a6c68b022b) (w 0x374544828f158e 0x22421d85a51272 0xb2602a80a1001a 0xb2405082d104d9)) (q (w 0x5dc220814c84db 0x169457b85bb0cba 0x110600d8cc2829b 0x207c080814d1009) (w 0x11f403288d1044a 0x4342d283f90112 0xb2400680a104da 0x53614c8b7c80cb))) (q (q (w 0x1eaa164c2ab09a1 0x3da268c47d029a 0x50422040f78ba6 0x212c0bb820d028a) (w 0xb744568633105a 0x14b6304820e8883 0x326438582d107d5 0x3423e856d0b4a)) (q (w 0xfae050806504da 0x2bfc16883a10df1 0x15b457b8c990b76 0x3413685a50112) (w 0x1961f580a100ca 0x1efc2d282750019 0x11f43f0877d0ff6 0x2014339847d0f56)))) (q (q (q (w 0x312456c426d88fa 0x1f043d181450522 0x2ddc0bb87770f76 0x2cbc4948a890b76) (w 0x9d604485a515ee 0x34050806504da 0x18cc10f82a28743 0x178c41680991186)) (q (w 0x1f2c0a38b770112 0xe8413881010ce6 0x1694006810d04da 0x134204cc0650142) (w 0xd3a136c00d04ea 0x741c6838b06be 0x228c612814303be 0x197456c81770ca2))) (q (q (w 0x2bdc494829f0b76 0x2242d28a89165e 0x1efc3fd877d0fc2 0xba4372427588fa) (w 0xd240f442a385ce 0x17f400e820f071a 0xa2c56c85a7033a 0x197430681450282)) (q (w 0x17cc3c6828f053e 0x16945448b2f15ee 0x2243e087bb0eee 0x224220800d043e) (w 0x169408687770f76 0x9d4080827107f2 0xbda1d0c00d04da 0x9d41d081470b4a))))) (q (q (q (q (w 0x19404c826d001a 0x2a0c10740658142 0x18340ef8c710133 0x26415f40a18be6) (w 0x9b624e8be68133 0xb2431b83a31091 0x70426042758202 0x29a451c42c9839e)) (q (w 0xe861c98c6e85ef 0x79e22a81e708a5 0xcb21f5c2b719a5 0x2e9a196c90311b6) (w 0xc2425c4441833e 0x15fe02485b089a3 0x4a22e3cc750ea9 0xf8206bc2ff01ae))) (q (q (w 0x14c1be45cd8b4a 0x174629b80ad0156 0x1d644688b950b99 0x169464245d380ca) (w 0x90401d85d08bf3 0xe641cb86fb0eda 0x18e445a848f071e 0x292a2e8c5a505ba)) (q (w 0x1dc421085d1043e 0x1d843b387390bf2 0xb442d287630eae 0x1d7402a80650eb2) (w 0x290c09345d180ca 0x1194155828b0386 0x1d743b282d10e72 0x16942e8847d0202)))) (q (q (q (w 0x17462e9805500ca 0x21722e9c1df1779 0x17f63fd877d0fc2 0x1e1440587e710b9) (w 0xcb41ed83fe8c07 0xbcc29586bb11b6 0xc2421083970996 0x1942fc875885e7)) (q (w 0x17e60348008865b 0xa2403880f90146 0xaac50b803b0142 0x292a304cc71048a) (w 0x133406b46278b4a 0xaac01d8515076a 0x189c39c86090ed6 0x88c3b686fb1232))) (q (q (w 0x234410e8225043e 0x1d9c3b087570b4a 0xcb42e687710842 0xdc02a80650eb2) (w 0x324a06bc5d10576 0x2c52196c5910a32 0x1552313c24d1632 0x1dba325c553159e)) (q (w 0xbfc3ad8435049a 0x142c60084cd0c12 0x77c63889771536 0x11f43b285990d8e) (w 0x189c57344359232 0x1d9c3ab829901ea 0x3d413a875a81eb 0x1bec3b884350ed6))))))))) (q (q (q (q (q (q (q (q (w 0x8941118b950eda 0x18341fc810d043a 0x1a6c2f985bd0c42 0x35c2d289290b32) (w 0x174402a80650eb2 0x35e26b82f680cb 0x2eb207ac4e31759 0x22bc3a142f7856e)) (q (w 0x255c277820e886b 0x67c3af8b39182e 0x17cc30688810cba 0x2eca277c5990d36) (w 0x13c424a87db061e 0x14dc29c850b0a36 0xe2410e87d9071e 0x1f441a488e3166a))) (q (q (w 0x13bc3e7847d1672 0x166436388810cba 0x187a277c7d70f1e 0x154c13f83af179e) (w 0x174647f8563048a 0x13be3ea849f09dd 0x3363af8b390199 0x17cc30688810cba)) (q (w 0x1f543d285990d36 0xd0c59a87d88c13 0x2432313c50912ce 0x2d4449646758876) (w 0x128425a84c90cea 0x7543ea86270926 0x238c33ac20f043a 0x1a6c30487cf1672)))) (q (q (q (w 0x17cc2cc865d0c1a 0x1e943ea819f1102 0x196c34d80cc8c13 0x336337866b0c1a) (w 0x1e943c7860909dd 0x10ec1f544ef80ca 0x1dca351c47f0c13 0x12544ab869f10e2)) (q (w 0x2d0c07985d10fb6 0x2ce4351847d0f9e 0x246c3ea819f0ebe 0x127c3eb85a10fb2) (w 0x10ec55245d18f4a 0x1dca351c44708fe 0x100c2428b2b1222 0x1f3c5a180f3019a))) (q (q (w 0x2ce435187d108fa 0x246c3d287d50ebe 0x13bc2e885a10fb2 0x1f3a066c0650f1e) (w 0x11f43d2875f07a6 0x1acc624817887a7 0x13c40ec81e106ce 0xc044fc849309ee)) (q (w 0x1b1c59a8389071a 0x22042cc85bb0cba 0x1e943e687790692 0x1f420ecc78f0fae) (w 0x3343af81d907a6 0x766032878f1672 0x27f20f0c6f50719 0x197435d81e113de))))) (q (q (q (q (w 0x11721b3c8810b7e 0x1dcc3e743d3875e 0x248a242c7d108fa 0xe3c20d84c50602) (w 0x2d444528a0d037e 0x14543ec44ef89ae 0x130426483670ba3 0x14040ea820f033a)) (q (w 0x1e3c0f083430a12 0x17cc30688810cba 0xd9e0a381fe83c3 0xd9c4578cc10e85) (w 0x1d7c3e687790fa6 0x16ec3af84850fb6 0x12743c78b391102 0x1e3c59c87a503c2))) (q (q (w 0xd9e509837083c3 0x764066806503c1 0x35c21d8a3883b3 0x78626b82f681af) (w 0x10ec3e780f309dd 0x35c2518b39141a 0x246c2d087d903c2 0x1e943af80cd03b2)) (q (w 0x1352066c0650f1e 0xd341c981a11526 0x2cac4d5885f0966 0x196c24a8309182e) (w 0x1bbc46a85990d36 0x35c30487ce81af 0x15b43e687790a3e 0x1943c78b390ebe)))) (q (q (q (w 0x1f3c23e87d081af 0x2cd4595834903b3 0x196c06b87d9072e 0x1943c78b390b32) (w 0x78659c878e81af 0x1f5c0508b270f71 0x17d217bc78f093e 0x78417b44858876)) (q (w 0x33415780d70fb6 0x35e03287d70faa 0x68417bc3b30c7d 0xffc1a683470726) (w 0x305c59589ab10be 0x166432d83090842 0x1c120d0c6ef11aa 0x2cd41cc87d904ea))) (q (q (w 0x1f441a48b7b04eb 0x196c0d087cf08fa 0x1f4c3af8b390b32 0x6863c787cd0ef2) (w 0x1ee42ad89eb0141 0xffc1d789bf0aa6 0x16fc37786d911aa 0x1f6c0f084210612)) (q (w 0x154066849f0342 0x1e3c3eb80d70fba 0xe2206bc0650faa 0xd242cc865b04ea) (w 0x35c3e7847d0fa2 0x19406687d703c2 0x174428040d780aa 0xe2c1a183970343)))))) (q (q (q (q (q (w 0x1d7c45c8309182e 0x1f3a13ac0650f1e 0x3340f082750ce6 0x128403280d70faa) (w 0x37431b87d883c3 0x100c382838f072e 0x196c46a8b990716 0xc243c785990dde)) (q (w 0x1f543c784211672 0x197431342758fba 0x67450a43b39102 0x18341d981d5041e) (w 0x1f3c0808b390be6 0x33425081e104ea 0x78603280d70f1e 0x11fa13ac54d0b0d))) (q (q (w 0xece15783f918fa 0xabc1d984850f9d 0x6821d9c0cd00ca 0x17bc004839706ae) (w 0x68606e80fd01f2 0x196c10781d50c4d 0xcec0934357919a 0x1f642648963114a)) (q (w 0x159c428857905fe 0xffc1d785530ab6 0x6741ab86df0cd6 0xfe427081a10516) (w 0x68621087d50612 0xe5c34d86630fb1 0x100c2f7866b071e 0xcee3ea830907f2)))) (q (q (q (w 0xe3c1cb82050fb1 0x19741068b2b043a 0x12e434f869d0c1a 0xcec06e828b033a) (w 0x1f5418481a10926 0xfe423f82ab0842 0xecc59c87dd00aa 0x1e3c06680d703c2)) (q (w 0x19d410641a180ca 0x1f3c080828b033a 0x166434d865b119a 0x2ce40d0878f0556) (w 0x35c03280cd0f1e 0x4cc0a3843481af 0xaec03582d48343 0xd4c0aa825680d7))) (q (q (w 0x42c00482fd08e6 0x1ee449e82d1003e 0xabc02a847f00d6 0x19406b80cd1236) (w 0x154c1a28016803f 0x17d42b1843f087a 0x33448d82af003e 0x19406b85a10fb2)) (q (w 0x1f6448d8609093e 0x5e03280d70b42 0x31f425084e10215 0x138c453401f855e) (w 0x7c23f4055855e 0x16843ec8055002e 0x33406b891b00ca 0x7e0ef8a3e802f))))) (q (q (q (q (w 0x328a02ac4650e85 0xf5c33983170366 0x33400b82af037a 0x35e2108bfc80d7) (w 0x3345f280dd192d 0x194035891b002e 0x1961cb8bfc802f 0x5e06682ab002d)) (q (w 0x291a035c46513c1 0x7a066c1df0cf6 0x2cac3b4410b849a 0x2ca464d8c9f03c3) (w 0x95e2cc865b0306 0x152219dc19f1741 0x2ddc3b54345889e 0xd4e2f988710f8a))) (q (q (w 0x11f40228cd10ed5 0xd4e3d883530ffe 0x1ce43ae84650f29 0x1ac085874086af) (w 0x5c1a482d306ae 0x1bb448488c3001a 0x1cfa085c00d06a6 0x42c3ad82d300d6)) (q (w 0x341a986ed1212 0x934638410b802e 0x11f437880448767 0xecc1ebc7410f7e) (w 0x42c00b835305a6 0x4c40bb410b801a 0x224169873f06a7 0x5c08587a30eb6)))) (q (q (q (w 0x42e00685f310e2 0x11f41cc8a7d17f9 0xece3b286fb0ee2 0x42c21ac2cf002d) (w 0xb4c03587528217 0x206448480170ede 0x33443b7443d8dda 0x200c23e8045090b)) (q (w 0x3408587b5087a 0x2424035876e887b 0xb343a988190dda 0x11f424287f689ab) (w 0x1ed400684d51006 0x42e00b810b087a 0x10f640b86191035 0xb12242c61916e9))) (q (q (w 0x1ac126867f0b7a 0x1f2c3aa8961028e 0xb4c24289170f6e 0x16842ce843d001a) (w 0xb160858447002e 0x3cc1698b331189 0x2240ef824d008a 0x20043b687c708fa)) (q (w 0x3152242c6190f66 0x3cc16987550262 0x2584044847d008a 0x245c3db87cb100a) (w 0x167421e800d090a 0x5c08582c50b42 0x207430c8820858b 0x5c2d0859d058a))))))) (q (q (q (q (q (q (w 0x42e00b82cf0216 0x215a162c5630c95 0xac445d44858842 0x1dac53a871089ab) (w 0x2e745d144e18f8a 0x2ca41a483570712 0x13540c184e189c2 0x1664438865b05a6)) (q (w 0x2241a944ef8be6 0x17463e2876b0e9e 0x17be3b2808917e9 0x304c3db8c190ee1) (w 0x121637785b7090a 0x11f42f7c5ef0f7d 0x192c2ad8485008a 0x17cc43888bb051e))) (q (q (w 0x127c16282d3093e 0x32243b983b2890b 0x1142d6842117fa 0x17cc43885ef08fa) (w 0x12140c183b39652 0x127c16284ef05a6 0x205c5e3881a890b 0x2f1c3e544ef9022)) (q (w 0x1d422d6c7c30f8e 0xd5c044806b166a 0x196c37689090692 0x132c22043578b32) (w 0x1d6c3b4876d0ee2 0xa3c4c2864a8883 0x87460982e50842 0x1104044898d041e)))) (q (q (q (w 0x127c00683d703be 0x1bbc34c85bf0db2 0x11412b85f30c1a 0x17441ab85ef08fa) (w 0xb142f9887105a6 0x340858485093e 0xd4c3aa4357802e 0x83c30585bb05a6)) (q (w 0x206c4b089170112 0x167448f819f0f96 0x127c1628357125e 0xb16085800d002e) (w 0xecc438865b09c1 0x60c1abc5f30b32 0x5c30c84d502fe 0x186c57f43d7801a))) (q (q (w 0x14c42fa444188ca 0x60c64d8357056a 0x137c5d6448582fe 0x8f41ab42b5856a) (w 0xad416982b105ca 0x42c16283d7090a 0x24ea1abc00d002e 0x270a1ebc4d5056a)) (q (w 0x1d544b089170262 0x12160068b290f96 0xf5c0bf8183056a 0xd5c2d0859d087a) (w 0x42e0858017058a 0x5dc15ac1e10ec5 0x1a3c34288711206 0xd5e5f0876c858b))))) (q (q (q (q (w 0x1834438820d02ee 0x5c167810a87af 0x138657f85ee8217 0x14c63e381df102d) (w 0x132425884c51021 0x14c4294852b09da 0x6741c4838b0602 0x183432d820d0416)) (q (w 0x16fc2f985990d76 0xa9c45d44b19276 0x108409889e489db 0x1dac38887f30e9e) (w 0x12c2313c7c51036 0x326c5178bad1652 0x13b457a81cb037e 0x12c615382e5043a))) (q (q (w 0x1104313847d0ffd 0x1c443a7859d0732 0x1ef2276c81b0ed6 0x3405087410de2) (w 0x4042f58bc28c4f 0x189c2ce84848bd7 0x2e7c17d893f0bd6 0x13b451781c50386)) (q (w 0x12c40c18b290c32 0x5c15382d3001a 0x45c0e944858216 0x198e0d98aa309b6) (w 0x9740e281c3196d 0x19ce0808bc30516 0xc24098839914d5 0x1f2c3aa87170ff2)))) (q (q (q (w 0x189c2ce8917125e 0x186427684850ce6 0x198c16981831652 0x5c153800d0962) (w 0x233444844858216 0x192600685990c92 0x1d5444781311139 0x19242ce89170f96)) (q (w 0x18642768485043a 0x60c59482a705a6 0x5c006810b0962 0x1a142b88ab4890b) (w 0x179c41689e51282 0x13b42d082270262 0x1dac388874f0ba2 0x13b659487c5102e))) (q (q (w 0x13b400b82a70c4d 0x12c40c18b29090a 0x5c15382d3001a 0x77c4bf45718216) (w 0x189e2478af30d1e 0x17ac05e830f04cd 0x127c313841b024a 0xa2c12281b30386)) (q (w 0x15c423e81011786 0x60c24284ed1936 0x42c15382d30962 0x1db2276c017001a) (w 0x1f1c2988b331386 0x121459484ed0b42 0x42c16984b10306 0x262085c00d002e)))))) (q (q (q (q (q (w 0x23342f188c303be 0x77c58d40998bce 0x42e21a810a890b 0x5a21ac4d5002d) (w 0x327c02244b195ea 0x2fd2276c7391652 0x1ce4276847d110a 0xdcc42d44ed9652)) (q (w 0x131455e8c128ae3 0x123c180841b0842 0x196c342820d0716 0x17ae2f3882d119a) (w 0x1142f583530ae1 0x17743b245719652 0x12340fd85108c4f 0x109c29480970416))) (q (q (w 0x172c46686850856 0x179c41689e51282 0x20043fd870b100a 0x4c42208bf50546) (w 0x15c423e88a70c4e 0x326c10e84eb09da 0x6fc0e58b2905a6 0x17ac3b944ed85ca)) (q (w 0x11043df847d008a 0x13b43d187410eba 0x2ca41698c9b043a 0x13b617281bf0396) (w 0x20742b8cc510bc5 0x1db45998bad02ee 0x168449d87c70f66 0x12c459481cb09da)))) (q (q (q (w 0x3421a82e50216 0x117221ac01705a6 0x25b42b5805f0a96 0x13fc47683a903e6) (w 0x18642f48205099a 0xb8c02fc515176e 0x13b66008a9a8963 0x67c62b45cb8766)) (q (w 0x1eac2f787fd0bce 0x1d04220875c8bd7 0x29d22e5cb290b96 0x1f2c38b8c130bae) (w 0x17ac2e5859d122e 0x8140ea838f09b6 0x186459485e916a2 0x42c00684b105c6))) (q (q (w 0x5c21a818302fe 0x216c20d8a0c85c7 0x326c0bf82570766 0x11fc22380450306) (w 0x5c21a82e3001a 0x2d345fa873884af 0x1a2c2dd85ef08ca 0x13843a043b39102)) (q (w 0x11f41d944b197ea 0x34594817f04ae 0x10d40c182e31936 0x32f46724257802e) (w 0xb0c40e81d50bea 0x5dc2f188c312ea 0x1f1c3d9876d1666 0x42c12b85a11276))))) (q (q (q (q (w 0x10d40c18b2902fe 0xac41718017001a 0x95e00b82cf002e 0xb8e1448a6718ed) (w 0x89c38181310df1 0x312c3de44359666 0x2ca464d83b289c3 0x229c0bf8b511276)) (q (w 0xa2c0df81c505ca 0xa9c085847f0202 0x5c12b800d14e6 0x146462085568767) (w 0x142428284a10b22 0x19740bc82b48a13 0x754107860b0b76 0xc6c1a084fd0a12))) (q (q (w 0x45c0ce81c50366 0xa1c06e80f90236 0xad623e8a170512 0x1d8c3b8842114ad) (w 0xc6e1ab876d0df6 0x190c25489fd1015 0xe241b0834f0ca6 0x2ca421a85098546)) (q (w 0x2ccc28445cb9936 0x123c1ef85cb0a56 0x250432d8685091a 0xc6c0bc85e7105a) (w 0x13a418e8b090086 0x2de40e9893b0992 0x37408d811704da 0x285c275828b145e)))) (q (q (q (w 0x78208bcc9b1652 0xd5c3b1820d117a 0x129c321411b9652 0xc841a785cb0ca6) (w 0xa8c1c4838b06c2 0xf7c21a8c9b1652 0xcb449d848d091e 0xe241a180510a0a)) (q (w 0x1b0c466820f03aa 0xf5c16285e70cbe 0x2ca4275843502ee 0x24da028cc9b0236) (w 0x19740bb84e11656 0x144106860b0b76 0x45c0ce81b30236 0x111c5948c9b056a))) (q (q (w 0xb9402f83ab08fa 0xecc1698a73054e 0x5c0858257001a 0x1da4179877080a3) (w 0x1d5c3b0876d0ec6 0x1fd45cc881280bf 0x141428585290e26 0x233432d820b03aa)) (q (w 0x17c0bc85e71282 0x24ec59484eb1936 0x14f41368bad09fa 0xa2c51780dd01f2) (w 0x87411f81cb037e 0xecc223847d00a2 0x29cc50b82a70216 0xb3c00b8257001a)))))))) (q (q (q (q (q (q (w 0x2ddc38d4017802e 0x28e2028c72b0e46 0x2eb4517405f91ba 0x1e5a085c1b309be) (w 0xe5c35641178a2a 0x224050411b9956 0x2ccc30b40a18e46 0x278a0f0c0e70236)) (q (w 0x1c8c04483970262 0x78412bc7190e66 0x7861018017130e 0x7843fa84e1172d) (w 0x7861018017130e 0xc241c782550f85 0x23543428403091e 0x32ac2f2882d0132))) (q (q (w 0x261c05080e70112 0x26611f8203002e 0x16440e28cfb145d 0xb3c29b8539040a) (w 0x159c4b640a1847e 0x2edc47682ff0942 0x311a136cc5b0a2a 0x9b42e8809909c2)) (q (w 0xe94247868f10e2 0x61448c80a1071e 0x11fc0f0823f05ca 0xb3c1018017130e) (w 0x78618488128133 0x95c044811b1242 0x123a08dc203002e 0x13840448397058a)))) (q (q (q (w 0x42c20d811b0fea 0x26453f82cf16f2 0x46e0738b2e8133 0x174204cc2a50131) (w 0x1a3c43885ef0692 0x2dd41cb8b31091e 0x127c20a855284af 0x71426d828b145e)) (q (w 0x14dc29c82050b22 0xe3c1cb887f047e 0x20b4342848b091e 0xa9416780890962) (w 0x1cc2136c09908fa 0x14dc1028cc7085e 0xe3c1cb8839047e 0x2d2c0448b9d0882))) (q (q (w 0x80c00b826d1692 0x95a136c09908fa 0x16445b98bb70112 0x103c144828b16ce) (w 0xb3c5bc810b0836 0x11f413682a914fe 0x1db204cc2030132 0x2ff2032c77100ca)) (q (w 0x61448c80a1071e 0x11fc032823f05ca 0x1c6c3b8842f054a 0x19610180170132) (w 0x19423e8a030ec9 0x1ce438d8771085e 0x19610180170132 0x29fc5bc8ab10ed9))))) (q (q (q (q (w 0x26415282cf00ca 0x1f1c5bb880080cb 0x20140a387ca8133 0x95e21787ca8143) (w 0x22ba032c2d300c9 0x1f3c23e87d1111a 0x1c942f988711956 0x5c032875f1672)) (q (w 0x2bfc0ec426d8406 0x9b43a188851956 0x80c00b87251672 0x1c8a0ecc0650ebe) (w 0x11f45a5425784ae 0x604172426d930e 0x20e211ec23d0303 0xa8e245848d072e))) (q (q (w 0x110a153c2a51175 0x2eb42fa8ae309ce 0x21041f18326856b 0x132c433839f06ca) (w 0xb165fe89c70dde 0x268a179c515176d 0xe6438a431b8046 0xcb60448b30864f)) (q (w 0xd5e044839718f5 0xe7e3428399169d 0xcb21d9c39710fd 0x102c2a9432d8692) (w 0x1e6a1ebc5630bea 0xecc24743e38996 0xece41686850916 0xb0221acb4d0f7d)))) (q (q (q (w 0x10444d744b19802 0x4cc3df44118056 0x20ec3a444e18e82 0x108c3fa44e993ce) (w 0x80c41245098e66 0x174613889908b97 0x21f202fc4df00bd 0x16741d045d78b46)) (q (w 0x144625485108743 0x19022f2c2ad16f1 0xab408545eb8fc2 0x189e25486568217) (w 0x295a320c59d109d 0x63c4a946438b42 0x194e2d288b68c93 0x1b0232bc59d1411))) (q (q (w 0x168c51046638b42 0x19d62cf8c2c8ce7 0x2caa33dc3990711 0xbec5b646a38732) (w 0x190e26586428d4f 0x279a356c3090ed1 0x196c59546c181ce 0x1b7e64587de8d87)) (q (w 0x1b863a6813d0ff9 0x22372c1ab11ed 0x10843de46f184b2 0x600082528deb) (w 0x19dc1608a7b0f41 0xa9467542538c4a 0xa941188b008c4b 0x178c46189468e8b)))))) (q (w 0x132c5154759828e 0x7e122801e8f1b 0x190e3b886430df5 0x1e5640f84210fe9) (w 0xb923dec6f50f95 0x22fc37f48258462 0x212e09e8465156a 0x213e6008bf30ec9)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(6,1425454),(9,7140235206648326814405909784174606),(11,1425561),(15,94907281256061970101428255),(24,112443752355270242096283730),(27,117660630597718),(31,116561923940489),(34,117660227911766),(40,10552519497145412608024),(42,864776896603971648),(47,136904701657303),(48,129207784136843),(50,106115154051119),(51,1121528813870317752),(53,1558304301049438237),(76,86447051521488347440996383),(80,9150566947541339070491),(82,123615100178952993743429638),(91,282270278373146871828672757766),(93,65289816507427531120648328),(95,133606165790750),(102,264948790484262715057731133471),(103,10478165015062468829203),(107,8120885328),(122,136905507086520),(123,118477903405421912725274630),(133,136904701329591),(136,576509136184361030),(137,15052993570294320398402),(138,12322843926036473929742),(139,132506923622593),(140,70370824732689),(141,576508584213602329),(155,13651113095330943262770),(166,8120705079),(171,98416760938634),(173,119859250954395),(174,3383607),(192,869295894964707473),(205,1819509228529090594),(208,864741160529420315),(210,576524531696156722),(211,1324114368627269638),(212,1324114369164140550),(222,1040432681274515591),(235,21475369008),(236,100613904400431),(238,1360181098864492558),(240,1080990361923018823),(242,2150158270166506314933169543004166),(243,7017998479299053705291418459914246),(244,10994736881380184383498),(254,1094498968963309715),(255,576523978181894170),(258,132506923434160),(286,106115221397649),(291,9039999101135031689382),(293,1085489020795486384),(297,1022612225890252600466632581146),(298,132506654998704),(299,1116994972370542650),(309,9187559541275551695048),(310,136349643128921),(314,9187573050975391776947),(337,12987624852550709149788),(339,132504104657056),(346,9187573047675984478360),(350,963870386016665623),(354,316949224269467305101941735490),(356,15503999161),(364,8966176092743229816966),(369,828762948696744074),(375,183624683593798),(377,1085496717980680366),(379,156546505898354161178027518096747805097990),(385,70374583246870),(387,9187573055922724569288),(389,1932094270001618958),(391,133605831139541),(393,1044953873154768926),(397,8965959893569615552647),(401,163354646046384696539016463816118745096239),(403,133050571571281),(405,1121528814205984944),(406,4169446095852172337183),(412,136903225057464),(413,108203104088588605979025455),(418,111829881506892948152139803),(423,12175328519691929477130),(425,1288061931101593614),(427,4722875438009204072470),(435,73450914529229594131062918),(440,129207784546474),(441,1044936274593112094),(446,130302598029450),(448,16712098008),(458,3357699278565265350681),(463,194068768497678),(464,193522167414857),(467,1012721393541574235948121825294),(469,16107839632),(470,16712081438),(472,12619077197077225750535),(473,10589512082077089005656),(474,1117025214511390934),(475,1121529913717514440),(476,12618090910408166268950),(477,1012735900393173226457181380626),(480,12470404365078758055954),(481,846853145309220565352855535686),(482,12470512453668838203410),(488,576522881690370096),(489,990912328102002771),(491,9187573047676252913815),(496,1116992771736477726),(497,4722911480553876947000),(501,136905372663961),(503,75264192537659647664259224),(504,66196547657538609962229900),(506,134702188167317),(516,1288059732078313497),(517,119861331779735),(520,14564253847),(537,136903762043084),(538,981886983817895994),(540,14942313105852398665794),(542,1053948423730757738),(544,4722776354418281652238),(552,132506721845329),(566,247616118703174372530829410332),(567,133606502260949),(568,9150639005139001606187),(578,3947868971642804027406),(584,1585333595462565913),(587,194620672491619),(588,8590860376),(589,12765628834750780629023),(599,1085496717980950733),(600,1414216051008692274),(614,132506990485680),(615,100957481266341228285886534),(616,1612345298024849446),(617,1621357445551800392),(618,132504104468633),(624,8043618171433854951451),(628,10552519480646496935958),(630,702631916721365034),(631,7626800101776696917023053826572344),(638,1058466322579603590),(643,1121529913650462902),(644,1080981568514555993),(647,500915750973232424705161973518060919259202),(648,32947139713123221101887532),(649,1639371844329504812),(658,576519582752784426),(659,2434136767347830231678982132613144),(662,576486593645559822),(664,8855491099955487432747),(671,1630361895557636173),(675,1878064824006098994),(687,194072392769592),(688,1675405039931916340),(690,7121271971550816567440),(693,1117025764669882573),(696,1292596318933803034),(703,122406174399872410482499590),(705,119853948690462),(716,3473536),(723,14351864145614343323654),(724,287236849347309189185243791398),(725,14499438098204019736582),(726,7626800101776549144912080545464376),(727,117269494144199087408644130),(728,14942159955973048975366),(729,15089733908562725388294),(730,1842027226665943074),(731,3449143),(732,38689795660247138023440432),(733,3514655),(734,3547451),(735,3383424),(737,70374851715098),(738,3350793),(739,9150404801458388541468),(741,1080969473349263407),(742,136351656189982),(743,3547409),(744,83568722632727),(745,13355924648408021164079),(746,136905506963666),(747,1441214007528063023),(749,3416349),(750,70374851739677),(751,3547421),(752,132506923507916),(754,136903694696631),(756,1085496714625106064),(757,65889888668765151050661916),(758,1787984031137497122),(759,10552519497145681395759),(760,132505379938449),(761,3539072),(762,136905506881720),(764,707145415577936006),(766,65889777961274712714018860),(767,262473513392659557448776171530),(769,72539681625894416395173932),(771,2941231),(772,136905372655769),(774,3547439),(776,1085494517279621265),(777,1121530463137759433),(778,1288077325875011601),(779,70370824765462),(780,16712081601),(781,157788509274192),(782,963870386016215063),(784,3547447),(785,14315123807345938333762),(786,1089998116370202807),(787,4132561606655254822946),(791,1693419988129865753),(792,126457260597391),(795,8892267492866079768721),(797,3547457),(798,1121529913650503862),(799,2028448957264014187361744988487686),(800,544999332492476472),(801,74958713987363625830318110),(802,14942313105852063088706),(803,1085489020191482032),(804,247607957310063223078939344902),(805,1099011914909302966),(806,1085494518957547718),(807,8633918497494601515146),(808,3187019),(809,508957339790278703),(811,23623311433),(813,3481935),(814,3514703),(816,3187027),(817,62129387044912),(819,1504264404861640778),(820,4722762843619399516182),(822,3514711),(825,1657386792527601711),(826,66524816007216),(827,3383643),(828,3948017612969421807630),(829,183623408033806),(830,3514715),(832,8966203116540420317386),(833,576522879072927791),(835,136905506873557),(837,8590688336),(838,238052857880624),(840,4722875449006535221296),(841,122114716163302961300955174),(843,3383655),(844,3449191),(845,3481959),(849,1504258906229186574),(851,14295900304),(852,1085494518957662409),(853,3416427),(854,126449676247070),(855,2974031),(860,1121502422369714342),(862,7584055384),(863,188571210792974),(864,10551929455767118389273),(865,1914086472320417806),(866,3383667),(867,3481963),(868,3449203),(871,16174940365),(872,995415378108162204),(875,133605831188693),(877,544999333566283856),(878,133605831123122),(879,188030850195478),(880,8486484144393913065499),(881,184170278240270),(882,1058448729051627695),(883,8966180598543021744346),(884,123616834470152191827386402),(885,282280555275775397087943393298),(886,3408000),(887,3440768),(888,842273747645841542),(889,576509136654090262),(890,963872582959571002),(895,1558304301117038618),(911,3813882065300745560858799776979027927192846367),(926,132506922590289),(930,127006546518191),(940,10588913033501150142495),(953,1288077325875011598),(966,544997684567400536),(970,1117024663345430617),(971,132506990731457),(972,1094477525197996179),(973,576527279736946744),(976,12765561280206010277917),(990,1117010367815032890),(1014,136905574113473),(1041,1639370194860736556),(1042,106115221545120),(1043,183626025746502),(1044,196819561537603),(1045,1121530463473434833),(1046,3383583),(1047,2629919),(1048,1117019161626460249),(1049,8486186887577791701081),(1050,8929287095548503801968),(1051,19260776496),(1052,1117024659184681049),(1053,1288079525166702614),(1054,10552654622728702066710),(1055,38688024556625685324677134),(1056,3449209),(1057,3088705),(1058,1117012018828288152),(1059,1094503917638443206),(1060,119311441690777),(1061,508965587872342045),(1062,4464621029225822355481),(1063,119857236893723),(1065,35737819283481),(1066,194065882857486),(1067,576527280542253112),(1068,2891904),(1069,8590655568),(1071,4722884455657577693222),(1072,100617260687510),(1073,12282380438),(1074,3088512),(1076,100615380738099),(1077,119311240405195),(1078,72544035642981357741228062),(1079,3022976),(1080,3547423),(1081,576510784042164238),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,828762948495417479),(1085,8929066404872709161106),(1087,1080983767806247005),(1088,3506304),(1089,576491542320398358),(1090,2351232),(1091,1734183115005848895502),(1092,108205613165563492789141574),(1093,12987593324602927784016),(1094,1288079525166702606),(1097,911162559004888571988586995760),(1098,15200662114419358572592),(1099,1094477525801844870),(1100,11437526296992653131814),(1101,1062978716488294539),(1103,1288059732078305294),(1104,132503634911407),(1106,132506923630800),(1107,1121523864993988761),(1108,136905506832562),(1109,132506923581642),(1110,4722659243235783917582),(1112,1121530463808848073),(1113,10536615966),(1114,3514721),(1116,2744448),(1120,2842939),(1121,3416379),(1123,105565599572026),(1124,119859653386330),(1125,194072392769584),(1126,3481903),(1127,1445681871819423758),(1128,532528),(1129,34154552728568326877552662),(1130,3449175),(1131,2810143),(1132,3247018808625449877526),(1135,3023135),(1136,2066283061724846432270),(1137,4722830383871055749134),(1139,1414189110826254383),(1140,9150548936445525671993),(1141,1040432131183337622),(1142,14832853192),(1143,136345415245854),(1144,1117010367546597430),(1145,188572150399041),(1146,1121530462063755417),(1148,1062978718233223343),(1149,2176968032516785356826),(1150,2176963526167573512214),(1151,136905506963634),(1152,1094504467595583658),(1153,3383631),(1154,2892111),(1156,3416411),(1157,1094503917571162290),(1158,136905507012824),(1159,1450049),(1160,2744607),(1161,157785287868430),(1162,9187528005075795230806),(1163,16644055070),(1164,132504909906065),(1165,16644571265),(1166,132506654916783),(1167,136351656714294),(1168,3247018808625449869326),(1170,1044962120432017583),(1171,1040432130981970062),(1172,8590467120),(1173,842269348726947979),(1175,136354877939814),(1176,842269899086766219),(1177,1771099121151404851214),(1178,132505111232679),(1180,70370824732686),(1181,16644964481),(1182,842274297670213779),(1183,132505715417264),(1184,3481969),(1185,4722780858017908998166),(1186,3383659),(1189,38688024556625686398550030),(1190,1418697662014439474),(1191,6494024117452704669832),(1192,226507985788984),(1194,247607957051759257103510880262),(1196,3416435),(1197,132506990739623),(1198,55616491363022193669849224),(1199,1116998270905163831),(1201,132506923507913),(1202,129207784038539),(1203,132506923581610),(1204,132506990485703),(1205,1058448728581857422),(1206,134156593750236),(1207,864757652734271518),(1208,13651108582383788974135),(1209,596751782997626585291071807530),(1210,1414193508872806426),(1212,8120926288),(1213,96218408689806),(1214,977391632407462054),(1216,1044962122311188519),(1217,70372704010266),(1219,136353804386393),(1220,905332938857906342),(1223,136905507045596),(1225,886434588447027815095504207910),(1226,16175169744),(1227,134704738697353),(1229,136903694680169),(1230,16712106200),(1231,1914089222441615402),(1232,69955552220664109067963232467118645286),(1233,1094477526070509718),(1234,136905573728361),(1235,1094477526070542490),(1236,1540287703315832914),(1237,12618090908207934595091),(1238,238048227246106),(1240,50583440990256),(1241,133603213631638),(1242,123615100178952993743429642),(1243,136905573982409),(1244,118209782145162),(1245,4722776358816328163350),(1246,576524531696156754),(1247,1094498968359362743),(1248,3948017612971300872214),(1251,8590688344),(1252,576519582350270546),(1253,127007620407462),(1254,157783878352922),(1255,3209999204295301636121),(1256,132507057684680),(1257,132506990739649),(1258,106114684551321),(1259,1121528813870252208),(1261,1089990971155439762),(1262,132502963167313),(1263,931027632500442595834974445593),(1264,12765628834750780399645),(1265,4722762843619399516174),(1266,576509132895633425),(1267,1288061931101593622),(1268,391851652568793113),(1270,70371898548250),(1272,1099011914909311159),(1273,96768768655499),(1274,132506655146167),(1275,83571004612638),(1276,15503999174),(1277,576510784042164246),(1278,202317723697256),(1279,1094504467595583690),(1280,963875879346765849),(1282,3247018808627060531226),(1283,136905507004609),(1285,4722762847470307696671),(1286,136904701575321),(1287,576517383058546710),(1288,1094477526137757862),(1291,12282175623),(1292,136905574031573),(1293,576493191252230170),(1294,4722911466257004249113),(1295,175934276632641),(1297,130307900211400),(1298,190773858107472),(1299,972895730300797011),(1300,856749416570244497907391094810),(1301,62129655578712),(1302,1288077325875011610),(1303,1089973376754573478),(1304,1121528814205984976),(1305,100617193570454),(1306,950360688727310483),(1307,136904768684199),(1308,136904701657304),(1309,127008761127095),(1312,1044962122311319752),(1313,14563672156),(1314,7302553858654636807934968194465862),(1315,12765561280205473407007),(1319,136905372827856),(1320,55497419007053436558229601451265015874),(1321,11437373169657520209951),(1322,4722780858020794720273),(1324,3652689537965578338310),(1325,1062978719844090060),(1326,14832107608),(1327,73146875099735434166681735),(1328,157232243359761),(1329,183631797157902),(1330,3394610777814538207258),(1334,1121530462130938039),(1336,193519952724033),(1337,12953264273),(1339,70373106712624),(1340,12507189738243388162054),(1341,134156726722611),(1344,101167352135857),(1346,136903761952921),(1347,238052857880632),(1348,8590467128),(1349,7969961814928219381895),(1350,792729753094414482),(1351,4722875448457517793350),(1352,837753101695549498),(1354,1085496717980942540),(1355,16711876821),(1356,1099010266179010764),(1357,70372703944730),(1358,1121502421899804825),(1360,1099010815867715793),(1361,127005875183766),(1362,136905372819672),(1363,901329760518984575619112189995),(1364,136904768684215),(1365,136904768684185),(1367,193528610160753),(1369,14832697501),(1370,23623245916),(1371,8590860380),(1372,136904701575361),(1373,136904701575351),(1374,1121523865061171353),(1375,950329897300754523),(1376,9187564037178396377293),(1377,842273192118280246),(1378,1116992773347090489),(1380,819738703186042934),(1382,1058448728716075162),(1384,869290946491195534),(1385,8121098332),(1386,71031291804394930120867886),(1387,123615100291544634567647238),(1389,122407096840658888262115334),(1390,409875948964806685),(1391,1441222253865246745),(1392,122105197422654854925770786),(1394,792729752825897095),(1396,475424591429361582716973351048),(1397,8633913992245169733770),(1398,1085463728604979342),(1399,127558852821167),(1400,1058470171877130378),(1403,3506241),(1404,15637799054),(1405,8966135553747701547142),(1406,127005405601962),(1407,1288079523287638030),(1408,1040432681274704047),(1409,1630433364417462314),(1411,114912589840528),(1412,98416425255046),(1413,8966135548799832473746),(1414,8929066404873044705419),(1415,1040432681274695830),(1416,127008761372873),(1418,11437499272096421175334),(1419,21475369016),(1422,1040455773099180175),(1424,1090003058870067217),(1425,1121528813870399654),(1428,9664061455),(1429,1504258906229702670),(1430,13577380161131920097297),(1431,70371898548246),(1432,62128313155598),(1434,183626025746446),(1435,70372704010282),(1436,105557411618831),(1437,8929021365024385925136),(1438,824256600088977543),(1439,1040455773099180166),(1440,1094503917571063974),(1441,1035945574924869696),(1442,1094503917638443174),(1443,12416573610),(1444,1116978479696125980),(1445,1117012564556595289),(1446,837755298839748666),(1448,132506923630768),(1449,1504261105521393734),(1450,1504261105521393678),(1451,968374537145409671),(1452,8670987648018593210506),(1453,1058470170803527855),(1454,129205167136943),(1455,11745239175),(1456,96768768532615),(1457,7583834159),(1458,828762948562706598),(1459,136905573728423),(1461,4362534960),(1463,8634116660276386717862),(1464,128655344214191),(1467,1288079525166833695),(1469,576519582283071502),(1470,532536),(1471,101167352119471),(1472,6174736449),(1473,1085497268139327673),(1474,16711024670),(1475,233653804810310),(1476,70373106704409),(1477,70376328085574),(1478,1044952773643403353),(1479,136904701657263),(1480,128105386918038),(1481,128658095595687),(1485,127558852591801),(1486,481935189988319246),(1488,13208386729564038815782),(1489,85771571306524),(1490,1053944579198673062),(1492,96768767614991),(1493,101167351849095),(1494,136905507012792),(1495,136905506619559),(1496,1121530459983372438),(1499,1062978719843827886),(1501,1558304301049856026),(1502,1630361895557619754),(1503,981870491076845706),(1504,977397680794960023),(1505,968375087236792473),(1506,8892389116999019921579),(1507,113643749955257346237980728),(1508,123615100178952994481725446),(1509,1012654900665982928595003260938),(1510,1089995916877168823),(1511,1932092074401251350),(1512,1085463728873414798),(1513,8670811983992216232071),(1514,13466420430076284846086),(1515,18777373889419200718953653516160606242),(1516,8634121186418619629703),(1517,136904030462136),(1518,824254950485901447),(1519,8670987630975357599883),(1521,1040432681274720431),(1523,1040455773099319430),(1524,120409946644614),(1525,70373710807054),(1526,101167352111254),(1527,100617059246230),(1528,576510784042164241),(1529,981870484633411611),(1530,10552519480646496935950),(1531,579421830598376856809151651854),(1532,9187577554573475643545),(1533,1085484072456224913),(1534,8120893520),(1535,8633913992795529732231),(1536,85768014356507),(1537,6862891406993494630427),(1538,963872585039691799),(1539,69518842685763405895426071),(1541,15385066493217536729117),(1543,31131869213123432016953358),(1545,9150620988537844391975),(1546,1504242962169978911),(1548,11437373169657520111647),(1549,10551803352778528759833),(1550,97318524502158),(1551,1441222257086570543),(1553,1441222253865263129),(1554,117570471193471488694116358),(1555,118207768879242),(1557,157233317142550),(1559,1099011913835569335),(1560,29058670648),(1561,175929981149209),(1562,136905506619569),(1563,1058470171944239243),(1564,837770698042949747),(1565,1040455770481934478),(1566,132503500677295),(1567,11879317569),(1569,1058442681200525451),(1570,1914089222441812010),(1572,117570471175457090184601610),(1574,1089973376754573487),(1575,96768768655375),(1577,767576023550124882096065527823),(1580,117660629778488),(1581,132506923622576),(1582,1085497267401220272),(1584,96768767647783),(1585,544997684231471129),(1586,13872496542763753201720),(1587,117660629778480),(1588,112443752355270242096021554),(1589,70370824765457),(1593,100617059180686),(1595,824242854582894726),(1596,117660630589526),(1600,828762948562706567),(1606,96768164479022),(1607,3288653839),(1608,1825580289944514910987658006249487),(1610,136903694819512),(1611,864786794557210646),(1613,16107307089),(1614,12322825909438941159438),(1616,576510782163099662),(1617,136904701427878),(1618,9187577548526832779416),(1620,136905372598417),(1621,1288077325338140697),(1622,100617059221646),(1623,247616118703169868931202039836),(1624,136904835760332),(1625,9187451410349575798929),(1626,4722780864068981088282),(1628,69521204589670402100478086),(1631,16617053857906804222961999335368351754),(1635,1117023007769755754),(1636,15052993575241854238749),(1637,70376864882743),(1638,100617260572822),(1642,576522881958682671),(1651,98414881103898),(1653,1089998115900424375),(1655,9150404794861318774800),(1665,1062978719373934731),(1666,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ca428c75916ed 0x22c621485d8356 0x2ac0b780a690cf 0x218643089a282df) (w 0x47a43ec2a116f9 0x2ad208fc0d502fa 0x7bc61b488f88ca 0xf1e1e385569123)) (q (w 0x22760f682590595 0x260a02ac0550fa1 0x542bf48a38166 0xa7c0fc81770336) (w 0x23445be8a9b0b76 0x223a0cdc8810c2e 0x1d522bfc5bf0d0a 0x374434488f85a2))) (q (q (w 0x21a630b8b7d1306 0x22457c08b17a1 0x27243b5489d913a 0x1b3e36782fe916f) (w 0x1c5242ec23510b9 0x6ac10a48bb97a2 0x165462e48bd846a 0x23160648a34917f)) (q (w 0xcd619883350249 0x236e272803f0681 0x2fea46ec2eb195d 0x253c1f880a9007a) (w 0x8ec45780690116 0xbde1de82f68153 0xb2a1dec1c70431 0x159c1e343f183d6)))) (q (q (q (w 0x22be1e68558878f 0xccc18c48e584ba 0x175c11288ce8667 0x233e51d8cea8baf) (w 0x226215ec5d10579 0x4e42d345d1833e 0x174440948f7826a 0x1e922e8c79d0f66)) (q (w 0x303c3d2479d92be 0x241e3af8b390faa 0x1c40448ad10019 0x24e403e870a9247) (w 0x22dc3b2492d93f6 0x24de0a38452916f 0x251e1a48c0114c9 0x126e400849b0ed9))) (q (q (w 0x251a4a4c07d113d 0xe7c246494783be 0x1c5a1cfc39900fe 0x67c296494f94c2) (w 0x23412e80088a5b 0x186c5304953851a 0xc14375461b8732 0x191e1ba864692af)) (q (w 0x25861ba83791329 0x25de00280c31971 0x22da4bfc4e31551 0x7c2aa48b7926e) (w 0x33433f84930b7a 0x7e0a383490dfe 0x2002066c28f162d 0xac44124985872e))))) (q (q (q (q (w 0x126c40b482582fe 0x1f445a58b808937 0x263655b88009317 0x264658580c30ab1) (w 0x26664028ad31001 0x1bfc1c18bf50ed5 0x16ec45a8455091a 0x300437688811212)) (q (w 0x270e48d845f135f 0x5c4e2c10117dd 0xd040e4853893b3 0x126c559831109b2) (w 0x1a2c484838f072e 0x117c48d89c30dda 0x13340e5853289b3 0xebc2a98ab30b1e))) (q (q (w 0xe3c1cb88b70936 0x127c376868b1212 0x270c48d845f09b2 0x35407d812089b3) (w 0x66c4518616916f 0x1fec3f0819b97e6 0x228e3b288050efa 0x2e940568bff0bf1)) (q (w 0xf411d817d116e 0x2d2c400870b002e 0x271c1c783970732 0x2acc40282bb12f2) (w 0x246c26c87d11146 0x1454266403d88be 0xde4187847a899b 0x1b4226cc6e7093a)))) (q (q (q (w 0x66c3b245f985f2 0x1fec3be88050fa2 0xe5c3b6419b8fc2 0x9144d6868e8da3) (w 0x11ec1c783c7091a 0x117c28a8961132a 0xe5c5fa876c8dcf 0x24242dd84550706)) (q (w 0x1b9c34586ed1102 0x66c373c45f1802 0x24a43af419b9236 0x289c49b48a39236) (w 0x22044fd867d01ba 0x13344b4821d1146 0x291a451c91b0a2a 0x19f4368888d0706))) (q (q (w 0x228c440868b0b76 0x11dc17f845f1236 0xe0e01e819b08f2 0x2004451c23b0999) (w 0x5c1cc83970e16 0xe0c48d898b0d16 0x66c23c847705fe 0x1f6201ec03d08be)) (q (w 0xf20cdc5a10b4a 0x157c55a403d8702 0x17bc2ce88848707 0x11de4d782bb100a) (w 0x167448b801f0879 0x205a00fc59d100a 0x11c22afc81b0b36 0x1674402459b8b3a)))))) (q (q (q (q (q (w 0x106425e8ba48bdf 0x1b5c1e382610186 0x12f611c864708f6 0x11da2c7c58f0f2d) (w 0x12f4006858f003e 0x11de15d851f08be 0x127c58589770ab1 0x11de2fc82bb08ee)) (q (w 0xf9c23d83750d9d 0x11de2fc803d08ee 0xf1c25ec97704c1 0x25842c7c47b07ce) (w 0x17e415d847709b2 0x25de49d89ae88ef 0x262e49d89af1331 0x262c373c93b0dcd))) (q (q (w 0x29cc395498b88be 0x186c4a1870b01ca 0x1d943d5839717e6 0x117c49d898b1002) (w 0xa8a23bc03d08ee 0x262e49d88591276 0x11de01e82d308ed 0x11ec36b8745093d)) (q (w 0x19236bc2390c8e 0x1b5c0068593003e 0x1dc200fc51f08be 0x22d427480510922) (w 0x192028c2bb0b76 0x18b425888050b3a 0x2d9406e800d00a2 0x29cc15281c50516)))) (q (q (q (w 0xf1c121824516a2 0x265423d838f0d4e 0x117c00f89610a2a 0x6e44918bf4803f) (w 0x117c4bb405190e2 0x1ff4028870a8487 0x2fcc16289e50d1e 0x20043b2826d0546)) (q (w 0x90c3f087fb100a 0x24ec29e845f138a 0x1440ec800c80a3 0x7c373893b05ae) (w 0x24ec4c6803d08ee 0x11dc01e845f003e 0x7e1c0803d05a6 0x117c00f891b1485))) (q (q (w 0x1461128adc807b 0x92a121c9610bc1 0x111401e80170472 0xfb423d83750bf2) (w 0x1af43a842a3803e 0xa8c49d89c6858b 0xa8e00f841b08be 0xf615182d30079)) (q (w 0x114a151c19b0915 0x16f460084b114f6 0x114e34286770d1e 0x114c24f8a310545) (w 0xdd420d84070aa6 0x158c1f6847b06f2 0x11de22f801f007a 0x2ec2129c13d04a5))))) (q (q (q (q (w 0x127a248c49f07ae 0x1b5e2a984b18fda 0xf42b18477080e 0xdd41254477803e) (w 0x106c4d8821d08f6 0x1f4400f83ed08be 0x3458084908497 0x1eac1258801044a)) (q (w 0x18ec58b828f052e 0x26c4245821d0d1e 0x106c22f87d11192 0x11dc21d872b0ac6) (w 0x2002125c01f007a 0x11dc12586190d7a 0xf400f841b08be 0x7c01e84371566))) (q (q (w 0x11de27188a48497 0x106c23b84530545 0x94c16242a38ac6 0x2424375893684a7) (w 0x58c06785e301a6 0x1d4439980990726 0x12242d086d11016 0x17643428c010916)) (q (w 0x26615d853d04a6 0x1c4316830b0ea1 0x86416185a10da2 0x7542458489175e) (w 0x300422982b30462 0x186404c800d0a0a 0x158c20d83f90546 0xaec16a40998876)))) (q (q (q (w 0xc3447b816281a7 0x19442f684cf01a2 0x80441186b30d6a 0x250426489fd0cc6) (w 0x1a245d685df1206 0x2ad4159868f0d0a 0x34c30c8801072e 0x1df439587490ffa)) (q (w 0xdbc04c87e10ff6 0x11ec1ae837506f2 0x10ec1f6845f09b2 0x92c275801f007a) (w 0x7c01e84371566 0xf660586ec803f 0x2663eb87430ebe 0x1edc069c1330811))) (q (q (w 0x92e39b87550ee2 0x94e387819f0e01 0x2ce43ea852d0f49 0xb161a4839e8547) (w 0x2b92185c39914a9 0xb1438241bb8376 0x109c37542c58fae 0x10de488889e873f)) (q (w 0x268a23bcac51295 0x122661781b3082a 0xb12248c1af1945 0x30aa162c48d1196) (w 0x1db439984cf81ca 0x7ac00445d98f66 0x1af644f87228ca3 0x1b9e1bc836f11f1))))))) (q (q (q (q (q (q (w 0x30ba3f6c2991341 0x1eca464c3e707e6 0x2672465c813033e 0x27843ae43f387e6) (w 0xe7a47bc8810cfa 0x2e4246848b0722 0x1a1433e83a10dfe 0x1f2c4e485bf1102)) (q (w 0x1f143e0845f07f2 0x2afc2a9439f918e 0x30c21d0c7c5093e 0x122c391868f052e) (w 0x267422f841b0876 0x158c46387b90f46 0x1efc29e839f118f 0x19f4035439f803e))) (q (q (w 0x1d043ae89239102 0x1f2c2ce87c50f7e 0x252e1cf82d3003e 0x1d043ae8a2500d5) (w 0x16843e287bf08be 0x7c30c87c7072e 0x10cc30983a092ef 0x16844bb84791566)) (q (w 0x252c2b186190f8e 0x7c3df845f073e 0xe861c187c6873f 0x1f2c2ce845f12c2) (w 0xfb425e4613803e 0x184c23d83e7078e 0xa641cf85f909b2 0x7c3e587a30f72)))) (q (q (q (w 0x1c0c4518016897b 0x1234245839904ae 0x87416f8639116a 0x184e3e5859d099a) (w 0xa6425e8ab30742 0x1e8c1cf845f0f72 0xe8600f87cb0b3a 0x17e44b082430b1d)) (q (w 0x1a4a25ec39f09b2 0x323c07586970b62 0x198c3428083010e 0x132c55a84411286) (w 0x4cc25e87c7072e 0x1d0426c87c30eba 0x1efc3bb853d08be 0x1e8c1cf84eb0f76))) (q (q (w 0xb4c00f87cb0b3a 0x2b4c3e343a18742 0x163e4db8ab2897b 0x17b409d80d102c5) (w 0x68c35986b50b4e 0x28ac25a82011046 0xacc5d684c90cc6 0x1a142ef8697019e)) (q (w 0x121c391835d0d1e 0x267420d843b0866 0x1efc3bb845f0e82 0x124c2b187bb0f82) (w 0x1f1c1cb85a10f86 0x18f446382d30c32 0xe7c27583a10a0e 0x1f5a067c01f0f46))))) (q (q (q (q (w 0x1dc2068c7430cf2 0xf63aa881b007a 0x16ca09dc0e51375 0x44c041808701d6) (w 0x117c665803c82c7 0x225c1e3847a873f 0x8ec0dd81eb0c8e 0xe7c04c43a197a2)) (q (w 0x1c2a1cfc45f1236 0x22d424683990482 0x191c10e82df0c72 0x27cc44b448788be) (w 0x5c18a82410bbf 0xe645a584190e16 0x1234245819d01ba 0x57445a889904f6))) (q (q (w 0x201414c86330c72 0xf1c1f682db048a 0xa64243847b07ce 0x117c1cf88050fa2) (w 0x1d421cfc91b019e 0x24241cb86d113c2 0x205a243c6ed0d16 0xf414c84870706)) (q (w 0xe0a01ec91b0132 0x20143e888010532 0xe7c01ec03d1236 0xe843c5409988be) (w 0xc2c03880890e02 0x1cfc22f875b173a 0x1eca1c1c7ab0692 0x1edc3d8838315a6)))) (q (q (q (w 0x246c067845f0132 0xdd42fc86ce8133 0x26424f830f08f6 0xf622f803d0133) (w 0x26401e8ab70f65 0x1fb201ec91b08be 0x219a04cc6350996 0x23e435383590476)) (q (w 0x28a1c1c515132a 0x7441ac805700ba 0x5c5a88505030e 0xf1c1c18241058e) (w 0x25844ca847b0d4e 0x18c420c40578a2a 0x9ec0ce80dd10ea 0xb6c319815d1132))) (q (q (w 0x8cc10b43838532 0x110430d80710e2e 0x207c3b883970266 0x9141c188050eaa) (w 0x11ec1f383c707da 0x17e422f81ed0dce 0x20e409d87328707 0x194c40087510eda)) (q (w 0xe0c006801712be 0x2b5209dc91b08be 0x198c0388089043a 0x1d6c1cb84cb0882) (w 0x1edc39f87af0f66 0x117c02b813b0f56 0x246c01e84d9019e 0x2244b5878e8277)))))) (q (q (q (q (q (w 0x198c220821d00e2 0x1d7c3ec84cb072e 0x1f4448d845f00ae 0x4ec3ee87d50e86) (w 0xf601e84d9019e 0xf202bc8710d61 0x33c16780cf05a2 0x4ee2c1876a807b)) (q (w 0x11ec1b783790a01 0x71c61a4383861e 0xe861f683f2873f 0x326c4d882c50fa1) (w 0x2eb2162c5cb0336 0xb121f3c4e31706 0x106c0e381cd015a 0x158c26f899d175a))) (q (q (w 0x127c2488187001a 0x2674203840d0aa6 0x16541ba837b07ce 0x158c22f83a108f6) (w 0x2b421d899c815b 0x22a2056c03d0ac6 0x1414163899d080e 0x158c23d859506de)) (q (w 0x158c06780ad1432 0xb4406782cf007a 0x167c47b403d819e 0x1ee43a087c50f96) (w 0x2b600f87bf08be 0xe9454881010c6d 0x167c3ae830b0e06 0x1f2c25e87cb0f72)))) (q (q (q (w 0x2b455987c50692 0xf400f845f0f7e 0x127c2c989f0815b 0x33c2c98488819f) (w 0x1062056c03d015a 0x1c8c0808bc30aa2 0x25a452d828f0542 0x117c28a86130486)) (q (w 0x12f400f87cb007a 0x1ee416a84791566 0x2b400f845f0f96 0x7c44dc89b2819f) (w 0x11ec1bc836f0a0a 0x33c168803d1192 0xb4c3a040ad815a 0x122c342867700d6))) (q (q (w 0x76400689c504ae 0xb5c22f875d0b3a 0xa945b240cf8f96 0x90e11c81ab030f) (w 0xa3c10e819d16c9 0x132c426852b096a 0x1f0c12187c7072e 0x1a5c1c184d90926)) (q (w 0x122c34489410d0a 0x344e2872304ae 0xb5c3e5859d03b2 0x2b43df80cf0f8a) (w 0xb4c22f801f007a 0x2b605682cf015a 0x2b416a85630b1d 0x17d42058288819f))))) (q (q (q (q (w 0x158c12d8c2f055a 0x26e444d849e8487 0x2ec43a2823107ae 0xde42d08065001a) (w 0x186453687c70866 0x158c12180cf0552 0x7e00f803d015a 0xa345ab81030011)) (q (w 0x2b60118bdc807b 0x33e2d086191039 0x32081c0e711b1 0x85c0064243877a) (w 0x187415e875a858b 0x158c4588306857b 0xdd646b84048617 0x300a1bcc1c50429))) (q (q (w 0x5e21bdc1751076 0x674499438380fa 0x10a421681128743 0xf9e230851087af) (w 0x32195c51b0655 0xb6c147821d1602 0x14a21f6c2dd183e 0x1a1435d848d06d2)) (q (w 0x2241c5439d873a 0xe44231848c87e7 0x11e64888b348817 0x42223dc1c71899) (w 0x18fa243c003000e 0x5ea244c3db0172 0x10bc24544bd910a 0x1674067882089b3)))) (q (q (q (w 0xee61dc87d08b07 0x2c0a2c7c2ad0511 0x8d43ea8535092a 0x1f5c25181f5171e) (w 0x7d627181d50fb6 0x13142cfc0e5120d 0x1c94221840d0ebe 0x3400b858b0672)) (q (w 0x6fc11a81c70ad2 0x138c29a882b043a 0x172e3d2819b1236 0xce414580171781) (w 0x25fc0df82350ad2 0x172c29a882b055a 0x293c0cd891b09c6 0xce62d2891b0336))) (q (q (w 0x90e03880890485 0x248403880891919 0xc0425f8b428b97 0x2e3c0ce89928bdb) (w 0x1f5c48d800d174a 0x169419c819b0a2a 0x85c58681f48bf3 0x9042fc878f18e6)) (q (w 0x19ac382869b0d8e 0x4ac038807d1672 0x17b44f489210806 0x138c28a87db0946) (w 0x108c48d819b0672 0x16943e7875f01ce 0xc042628b4283eb 0x2eb40e381c10b96)))))))) (q (q (q (q (q (q (q (w 0x66c271875f03ea 0x16943e784231236 0x172e54283ea83eb 0x12541c1805709e1) (w 0x13041d287d50e0a 0xbfc3ed84a30a72 0x158c0e381c101ca 0x162c1a487a50ad2)) (q (w 0x1f443af8aa90b0a 0x1c940fa847d0866 0x14543eb84e30b96 0x142c0cd85a50a36) (w 0x1dc202bc91b0672 0x2f54289419b875a 0x1f4489838283eb 0x144e12687c68673))) (q (q (w 0x7d60f181db03e9 0x16160cf824d0b51 0x1c142d4c6750e2d 0x17e6562879c8bdb) (w 0x9fa309c2230e2d 0x3cc19c461b849a 0x187618089808673 0x18c61c4891114c1)) (q (w 0x128a31bc6e30711 0x138c4868a39154a 0x1636550858c8ca7 0x24e2331c0711271) (w 0xdec3df467980ae 0xdb452d437b89d2 0xab45bf44e98a02 0x29dc4a088928d27)))) (q (q (q (w 0x2c7461d46978b32 0x1b3e11882188d6b 0x13da2a3c5470dd9 0xe0a371c18d0322) (w 0x24a2373c71901ce 0x8d457e473f80ae 0x2aa3c5c1ed0e8b 0x16623cec08d006a)) (q (w 0x15c44047ed933e 0x112449c5bb1057 0x23a416d489985a2 0x1d94425876a9147) (w 0x212e39c875d0eda 0x6fc2c3854d0981 0x9c18b48c7838e 0x232600b8442862f))) (q (q (w 0x11246ccb630f9d 0x298c26248f7859e 0x86c0e58071120f 0x852489c1af15fa) (w 0x26416d491b975e 0x1e4c47b88d88133 0x1cfe112873e91b3 0x123a499c2cf0f9d)) (q (w 0x2abc2fa4943872e 0x2a2447485bf0d0a 0x1f3c02b87f718f2 0x14641a888f89297) (w 0x257e02b85be86a3 0x208c42f8a0d0fe1 0x14ac10086e90d6e 0x149c194832113fa))))) (q (q (q (q (w 0x11a42358397091e 0xa643ef877b0fde 0x1a1455786bb0522 0xa5c394894b12be) (w 0x15c47487cf0f52 0x1d1c4af8685156a 0x15c3e789511132 0x1ade47b80570b7e)) (q (w 0x1fdc3f8849518d1 0x1b5455785f5141a 0xa4413986e90e52 0xa3c47482970532) (w 0x1dec3f782db05ba 0x18cc3e786b70f52 0x15c37786c90d0a 0x23dc02b85bf11ee))) (q (q (w 0x87447b8c6684e7 0x67402281ed042a 0x236413987f30d6e 0x1ade0f6896684e7) (w 0x864261832f062d 0xc5e26d81af04aa 0x1f3c261c59d1511 0x1dee2b688f711d2)) (q (w 0x13cc28584e30a69 0x2fe4394482383aa 0x14d414b851b0b22 0x208c1bc82db168e) (w 0x16fc31987cf0f52 0x186402b85990d8e 0x125411a82730fea 0x9cc3fa87f30fe2)))) (q (q (q (w 0x1adc3bd87f9171e 0x9cc3fa80450fee 0x128c3c584a08ef7 0x9cc3fa80450ef6) (w 0x4ac23384548ef7 0xf6416583c10c8a 0x15142a18245049e 0x134c35086a50cc2)) (q (w 0x1fbc2be857b0652 0x23a444583430fbe 0x1b1442088b50ff2 0x18d431c86530cee) (w 0xdb416e85e10c66 0x15c3e78747071e 0x1e5c16888a5043a 0x1fdc3d484db18b6))) (q (q (w 0x141425084ad0926 0x1fd42518515008a 0x15c4b9436d84e6 0x1dec3c98c5b0f9e) (w 0x75425082730fea 0x11416784a306da 0x15a450f858c86db 0x9cc3fa85f11146)) (q (w 0x18cc16b841b08be 0xe3c42d868b0b7e 0x4a1e0c0451266 0x1f3c2e2822310a6) (w 0xd8419082cf0226 0xe2c345885b07be 0xf04384807f0712 0x22042e486850cba)))))) (q (q (q (q (q (w 0x1f7c3f780450b7e 0xe3c3bd87930f52 0x8140e588a4808b 0x11413987f50447) (w 0x1fc448a84c08783 0x1fc10688e3033a 0x19d43fc82410e12 0x17cc30687f5043a)) (q (w 0xcec12a87f0841b 0x1ea410685390992 0xdb43fb82730fea 0x166434d87f3008a) (w 0x1f3c3bd87930782 0x16743fc404591ee 0x15c13987f50c32 0xd243f64045808a))) (q (q (w 0xdb62f88538841b 0x31621e0c0571511 0x3d4474445591ee 0x9cc3fa8455051e) (w 0x2742022c8f7008a 0x71c1f28535127e 0x138c5d6890d0aae 0x12c31f40f58ac6)) (q (w 0x1e8452380b507b2 0x5dc00a867d0b86 0x4c430b88810b76 0x12e34589c7064a) (w 0x12400a81db12a9 0x16ec30b81770586 0x12637688c31102 0x9ce20e841f0225)))) (q (q (q (w 0x277a192c07d0c61 0x2bc21f2c6330db2 0xb3c02b4455893a 0x6ac118818688cf) (w 0xd8e1b18626830f 0x61c269c3c10fb1 0x134a2becbed051e 0x6ac14382a5051e)) (q (w 0x1f64456876c8b1b 0x1c410e823100ae 0x1634141821b042a 0x16322bec57d01ba) (w 0x134a2bec57d058e 0x12ca269c7d90542 0x283c34c841b1336 0x163618484950dde))) (q (q (w 0x189e11882c70425 0x1242318c0570dd9 0x1ee2208cabb0822 0x1d7a31ac7cb0532) (w 0x1e9231fc05714ee 0x51c3e3467781e6 0x93450d46a59002 0xbb427887e48d8b)) (q (w 0xcdc053474785d2 0xb0201fc2ff007e 0x5dc07780830c92 0x17cc2de88710c2e) (w 0xb0219bc2d700ae 0x30942d7477b82e6 0x19243bd86171106 0xb5c02b85f30b7a))))) (q (q (q (q (w 0xcdc0ca80488b5f 0x17cc438817501d6 0x1d4a024c2d700ae 0x3944fd41958262) (w 0x1dee482848e866f 0x7b410b81bf10e9 0x1e8607e8c768f27 0x276092809d0245)) (q (w 0x1dca3d4c0e511a5 0x6921bac0f306ea 0xd2429241a5892a 0x1bc416380ac8fdb) (w 0x1fc62d0876c8fdf 0x1d8c3b4858d0ed5 0x1db22c6c0570ede 0x283c02b85a10c32))) (q (q (w 0x2cba3f9c71b0846 0x3f406e87f308ce 0x15c30c88128fe7 0x208e3b48b2f0b42) (w 0x168402b86190fe9 0x208c3f98763165e 0x1fbc006810501ba 0xac1418ca30de2)) (q (w 0x16cc13947ef8de2 0x1f6c1dc87ce8fe7 0x1c540d2870e8773 0x90433c807b0e22) (w 0x14ea0d2c61900ae 0x265c020851b0746 0x1060e9833f023a 0x10411a81a50019)))) (q (q (q (w 0x138c4bf85870ab6 0xa0c06e825b048a 0xeb414087ef0006 0x4760f588bc8083) (w 0x96c2518b230081 0x178403340418506 0x145428284a106aa 0x96c02081f112ce)) (q (w 0x422020c2810fde 0x1ffa033c433150a 0x1d3a0d2c803026e 0x6940998753026e) (w 0x1d3409987fc826f 0x18c430b8959026e 0xbf4135413780ae 0x6962c088c9194a))) (q (q (w 0x162c20d80570931 0x189c020857d0396 0x1fbc0f582130502 0x15fc3b241f18506) (w 0x15c16889390e72 0x3740f88071059e 0x42423e80410afa 0x9ae12c87ef0006)) (q (w 0x3217ec3e907a9 0x14c1bf426b84d6 0x164c2c881f100ba 0x162c2c383ab00ce) (w 0xc12c81cb0466 0x343f782810082 0x14c331821280a7 0x10442508bdf0b1a))))))) (q (q (q (q (q (q (w 0xa0414180dd04b6 0x7ac02b826b0202 0x14e167800d0fde 0x131a02ec5a100c9) (w 0x11f40844067882e 0x16220f8c003002e 0x1db2109c9db05fa 0x80c09b8c9716c6)) (q (w 0x2aec250850300ae 0x16242ad82cf0b22 0xb1c0f880dd048a 0x1fbc02080530406) (w 0x4de12d82590502 0x9ae3a889bb1001 0x15c135805706ad 0x1ce4028876484d7))) (q (q (w 0xb3c135876d0ebe 0x7c406e81370836 0x1fbc02080530406 0x3052020c2d104b2) (w 0x762028cc2b1222 0x7b4281405380ae 0x7e23e801e826f 0x9b4438888d0e35)) (q (w 0x2ff42f9842f04ae 0x156c42b41d98b3a 0xe3c29b86d083e3 0xa06426872284d7) (w 0xbf60df839f145d 0x20043a883950e65 0x1942d0876d0fea 0x13e4053845d071e)))) (q (q (q (w 0x2eac2a8898f06fa 0x139c0e881a502ae 0x4240c282b5194a 0x103c2b18bad090e) (w 0x1ae41458a2f0186 0x17940c38017001a 0x186417e82d305ca 0xfa053c2a9059e)) (q (w 0x121c0c2806f0122 0xbe415482d305ca 0x5c16785e50886 0x12544a6403f830e) (w 0x204c2988817057e 0x1942d080cf0f8e 0x3401f858f048a 0xb3c0858619030e))) (q (q (w 0x1f1c0448bf6807f 0x218c425824500ba 0x2edc01f847d081e 0x156c2b48591179a) (w 0x29c0d88b67175e 0x18642f282fd05a6 0xaa41678187001a 0x17648b8064807f)) (q (w 0x1be06e8ce70511 0x3401f893b00c9 0x22145bb40a7830e 0x189424e89f4819f) (w 0x55e0e28b508213 0xc2423881091029 0x9b43fc8103139e 0x5c39b844708fa))))) (q (q (q (q (w 0x29c16987550262 0x1942ce87cb00ba 0xfc1678187001a 0x11fc00f896c80bb) (w 0xbcc2f88bcd0ace 0xb4c0c2823f040a 0xb3c15282a7002e 0x29e02e80a7030e)) (q (w 0x119405389471035 0xb4c3aa805d100a 0xfc032859d0f96 0xfe0c382cf001a) (w 0x1760a3875902ed 0x2e92032c39b0715 0x167438b40a78356 0x1be03786168207))) (q (q (w 0xc6a020c0410515 0x10842454109804a 0x1060208286830f 0x2ad20d2c4e30a71) (w 0x155a0d8c3970a1e 0x5a152c5670792 0x21c40bd42a797c6 0x160c02b42a98cde)) (q (w 0xbf601f8056856b 0xe7218dc5a11285 0x6342ff433f8b42 0xdf62d28cd486af) (w 0x236a1cac5a30b71 0x168c1f642fb85f6 0xe7e1758488873b 0xbda18bc235062d)))) (q (q (q (w 0x136c46342f785d6 0x2a60be80a88747 0x7d21e4c39912f1 0x15c4e341f5831a) (w 0xfa641b817887ab 0x12621f6c55f09dd 0xe9417d44118b42 0x2a60a880a885f7)) (q (w 0x32151c0570545 0x1c44bd43a58112 0xfc60aa83f08867 0x1d6a221c47902f1) (w 0x874627447192de 0x137c5cd8bac88f3 0xa1c06e83a0890f 0xb4c3a842898512))) (q (q (w 0xba42d543a18b42 0x6c0d485f7071a 0x1a9405885d70316 0x20b44818c2b02ee) (w 0x1f4402a80d08037 0x245c26c877081a3 0x2eb20d4cab5170a 0xb3c264875f019a)) (q (w 0x114c3b6875d13fa 0x158c4c7850b075a 0x1a3c31d873908ca 0x16fa229c6891282) (w 0xfc3ad4489922e 0x1a1422984888917 0x1d9439c84650352 0x6a600f847d0e36)))))) (q (q (q (q (q (w 0x114e5ac89650f25 0x146c44b83c705fd 0xc4418a8ba513e6 0x8d448e81af0a6a) (w 0x2be45a8448989b6 0x145c274899489b3 0x9c20c44e3952a 0x1cac07287aa89cf)) (q (w 0xb41de812489d3 0x3fc20c8021004e 0x1c8c15087ca8043 0x2bbc0e585de805b) (w 0x256c26044ef835e 0x262c287c51b09b6 0xc3c4fc831105fe 0xd9c58882fe8623))) (q (q (w 0xa6c42b4367861e 0x1eac19687b28a2f 0x10bc28b875b0f62 0x3941a48050865b) (w 0x1edc3b888051036 0xd245c5432d865a 0x14ee39587310e66 0x1ec43d58a8f0f65)) (q (w 0x223a2afc42f0a2e 0x14ec2af880508ca 0xc0420985530ab6 0x96c23e893b13f2) (w 0x1aa428782fe8abf 0xc4418783670abe 0x13bc00b405f80be 0x72c57e405f80be)))) (q (q (q (w 0x30ac006431195de 0xc540da84c686cf 0x104c4fc405f80be 0x17e02f81b58ab2) (w 0x17f2277c1471775 0x27f414a84270a1a 0x1eac400857b0af2 0x27f214ac4ef100a)) (q (w 0x1ffc40b893707ce 0x1f1a1f3c2950fca 0x1436400881710a2 0x104c13081b3098d) (w 0x143e0da805f079a 0xb240d980670515 0x34196853a80cf 0xcb649d81f70622))) (q (q (w 0x14ee5f989cd17e9 0x2cdc3e382571661 0x2be41a181d500e2 0x24ec5db89ff1202) (w 0x494196824709b6 0x156c12284db03a2 0x131c18084c10ac6 0x1304263840d039e)) (q (w 0x30c05e800708fa 0x6d402f80671616 0x256a0dac50f0aa6 0x1aa417f851b09b6) (w 0xc0422a832c848f 0x6bc25f801703e6 0x158c0da8247038a 0x154c2ad830f08fa))))) (q (q (q (q (w 0x143c0338b0b000e 0xcdc399405f80be 0x19e3d988010f8e 0x22bc06c41b58eda) (w 0xe5c03341f387ea 0x13840bb40678da2 0x97c2ac424797ea 0x6fc519425f879a)) (q (w 0xc842528526865b 0xfd641484b7096a 0x11560028007011d 0x2da25fc3990d15) (w 0x9fc13e826984d2 0xe2400c85a6898f 0xca4240862316a6 0xb4c238857b10ae))) (q (q (w 0x52c3b087670336 0x19740a38c010292 0x118437788411102 0x1bb435586e308c6) (w 0x5343dc41498692 0x1e8c3e5843505a6 0x272448484570292 0x253a0a4c3490dda)) (q (w 0x102439b414b94e6 0x13bc33f88710296 0x167448f87cb028e 0x5260a48057122e) (w 0x118c32d895716a5 0x27042f3848308c2 0x85a0cdc0e51076 0x1cdc00b8a7308aa)))) (q (q (q (w 0x8fc3e5880f0336 0x245c497859d123e 0x11520cdc0af00ae 0x8d410b837906da) (w 0x1e8c31787ca86db 0x5c00688e70e46 0x1bbc461884106da 0x1c0fb819b0dda)) (q (w 0xebc2ac8b0b048a 0x32fa0a4c53d0292 0x118c1a589fb0cae 0x1f9449b845708c2) (w 0x16740a387831012 0x1c0fb836c8337 0x66c1d78b0b0697 0x21043178731002e))) (q (q (w 0x22043778909116a 0x1f1440d859d0dda 0x5260a4876b0f62 0xf7c62483470c45) (w 0x24b427a819b8cae 0x17c4285868b10b6 0x71429c8535071e 0x7540fb804313e6)) (q (w 0x220445a86ed0d56 0xe221a3c2350b3a 0x24b4345885b0336 0x14e4021808b071e) (w 0xde40d6800900e2 0xd2c1a38215042e 0x18bc3958017046a 0x1bbc32e88b51082))))))))) (q (q (q (q (q (q (q (q (w 0x1efc402859d1102 0x1fec3ff87650f56 0xfe40a4877d0fc2 0x192c2b1830f08fa) (w 0x76441e414980be 0x20ac2dd85f11652 0xe3c01f800d002e 0x7140e7828b01ba)) (q (w 0x184a0cdc5370a6a 0x2ca41c7892903b2 0x104c27282fb0a72 0x16442a982ff080e) (w 0x34029801705fa 0x29c0cd851b007e 0x5240cdc47d061e 0x34494805283b3))) (q (q (w 0x87417e803f046a 0xc1a0a4c14903b2 0x7c0a48563136e 0xcb40cd4149861e) (w 0x192c20384150616 0x7c0a4855b0aa6 0x30cc3994149861e 0x17cc31d8b63103e)) (q (w 0x66e01f82fd00a6 0x1d7c3dc883b0fa1 0x37444089290b76 0x34053821d065a) (w 0x11f401f82fd0336 0x17920cdc9d90292 0x66c2ea81d9880e 0x1f1c1cb8b7a8337)))) (q (q (q (w 0xbf6116869685f7 0x2642123c885048d 0x20cc2bd430b882a 0xd1e377884110ae) (w 0x1dc440283370e6d 0x16b40da83470f6e 0x6d649d86ef1082 0x11f402f855b0bf2)) (q (w 0x66c0a4864b0ac6 0x1bac0578b0a868f 0x144414a83af0697 0x14ac254820106d2) (w 0x14f455a839713fa 0xa5417583e6852b 0xe5c29589fd0402 0x205464783f48403))) (q (q (w 0x80419086570716 0x24244fe852b06d2 0x1a64420865d0dda 0xe5c2df86bb0dde) (w 0x22d455a841107be 0x102c29342019102 0xca41b4c7eb100a 0x1dc21b6c4a70aee)) (q (w 0x18d43d143e788e2 0x8041ef836c87eb 0x220445a8ab50822 0x1f6414c881e86db) (w 0xfd41b684098f66 0x1a94024447187ce 0x202c3c287e70fb2 0x21042d6876d0f66))))) (q (q (q (q (w 0x51c02444838dde 0x1e043d787d50093 0x21045e387fd0fc6 0xca41b484a70dde) (w 0x16b41f68201094e 0x10441ef86ef1082 0xda644088b5156a 0x13963b48bc70ee1)) (q (w 0x11c41f6848306d2 0x156c1fc8347021a 0x24ec02f86ef1082 0x5240cd864b0ac6) (w 0x58c41d434788fa 0x1e043d7840b111a 0x129c1b4c7fd0fc6 0x15ec5e3842b084e))) (q (q (w 0x220445a85bb10ae 0xd2a238c6ef1082 0xebc1ed830508c6 0x51c2778b530dfe) (w 0x11c440a880f100a 0x242429e84e5072e 0x2104440865d0dda 0xb4c43f43058dde)) (q (w 0x16b4182834b8936 0x2104376890907da 0x1f1a182c93b0dde 0xdb4425434b8696) (w 0xc141a5810d05a6 0x158c49d86ed1212 0x216a1b6c64b0ab6 0x1aec4fe83ed8aee)))) (q (q (q (w 0x10d2238c3970b7e 0x10bc55a884b0402 0x220445a85230af2 0x80649d86ef1082) (w 0x11c410083ed0a55 0x16fc35d839705a6 0xfe4182834b1276 0x158c49d86ed1212)) (q (w 0x92a100c47d0ab6 0x1f2c402836d05a6 0xfe444085bb0402 0x158c49d805f068e) (w 0x11f40a4819b0c96 0x1c2c5f983248293 0x7541a184ed0eca 0x326c2c885030a02))) (q (q (w 0x9b4334419b94e6 0x2d2442d420189d2 0x19c5f982010bba 0x192c49d819b0352) (w 0x48a033c47d0292 0x1c0c20d82570306 0x132c1cb83c90db6 0x1efc3e187c7169a)) (q (w 0xc2c18781f300ce 0x11f402f864b0ab6 0x19e16980670f96 0xa3c158847d0369) (w 0x17c325855b00ce 0xf9c43284e480cf 0x2f1c402419b8eda 0x201c1b441b58ffa)))))) (q (q (q (q (q (w 0x16ba100cbc70cae 0x1f7453b83058456 0x1edc3c487eb101e 0x21cc04380830402) (w 0x16ec45a83df036a 0x16b444084110d16 0x24ec0cd839710ca 0x109c2e18162836b)) (q (w 0x21cc4fd88570856 0x20043f3881f0d4a 0x1f1c3d9880b0f0a 0x58e49d819b036a) (w 0x1aec21584270529 0x132c48488b51082 0x220437785bf0822 0x6d63e687d50dda))) (q (q (w 0x1aec21584270361 0x22042df8411116a 0xa643d787a70f5a 0x6c620483f5036a) (w 0x21c041830511a1 0x203c40287dd10e6 0x6c43db87890fd6 0x13ac0b183f50812)) (q (w 0x192c2ad893b0336 0x52423e83f900ce 0x374656406780be 0x27ec006816380e2) (w 0x1e32067c0cf10e6 0xf8a0d8c80104da 0x1f1c3dc802d04ae 0xfc49d81b1019e)))) (q (q (q (w 0x204c4188410819f 0x6d6150884c8363 0x1db4368875f0e36 0x33e01f81b1019e) (w 0x6c65bb88df0ce5 0x14a456f840b17ad 0x20b44a086330d0a 0x2232100c3970bce)) (q (w 0x34100883d02c6 0xc7424c84290362 0x1f7440f873705fe 0x1f2c3f5880f100a) (w 0x276406787890ee2 0x138c49d8a5b0a16 0x32b2067c03f08fa 0x414222854f09ce))) (q (q (w 0xd5400489d916ae 0x14642cb8501176e 0x19c47280cf05f2 0x138c02f830f003e) (w 0x141a033c47d0292 0x52403385d503b2 0x1754203899c80cf 0x1ea439b40cf8ac6)) (q (w 0x4163db881f0fba 0x1e943928b3911c1 0x18cc0ae85d08293 0x4140a482db06fa) (w 0x5c00685f90352 0x91423e84e308a6 0x17c06789f10aaa 0xb4402b85970a16))))) (q (q (q (q (w 0x416033801f059e 0x27220a4cb7d0291 0x2df43eb87d100aa 0x57602b847d0bf2) (w 0x494091803b0311 0x4140ae8017168e 0xb3c16882c701b2 0x97c187855513e2)) (q (w 0x10541d780cf00ce 0x16460e8a8c820b 0x62202cc2cb02b2 0xe40178121011a) (w 0x1640f58009035a 0x97c187847d03e6 0x153c209841500ce 0x19c1688017020a))) (q (q (w 0x1c92017c067059e 0xb6c3d287dd0c5e 0x1bbc2df88410c66 0xa8a02cc5f900ae) (w 0xb3c02c412196fa 0x33c2ad806700b3 0x1c9463187d882b3 0x331a0aec7d50fba)) (q (w 0x167431b88050692 0x147c0bb85bb1102 0x414017815882c7 0x1054082854f10c2) (w 0xcbc1d4402f80ce 0x14d429c851b0be2 0xae45a38016820b 0x33c0acc2cf058e)))) (q (q (q (w 0x19c01789bf0ab2 0x7240c480ba83b3 0x27cc16882cf0466 0x225c0334201802e) (w 0x22c0c442578ab2 0xb4416782170176 0x7ac10081bf0386 0xc3c00b80ff04ae)) (q (w 0x2ee0ec8067005e 0x91416881490351 0x8642fc800d01ff 0xa40678559059e) (w 0x26fc05d81070046 0x806033825f005e 0x3fa14aca7702b9 0x156400682cf0bf2))) (q (q (w 0x33c033802f137e 0x17e414a40ff8176 0x3fc367823500ae 0xa40118201043a) (w 0x26fc12f80bb020e 0x17c0678067005e 0x154c2ad80588177 0xbc0678067137e)) (q (w 0xcd4010831880b3 0x16400b82d103e6 0x154c0ec80bb0832 0x19c02f830f005e) (w 0x70c0458ae88043 0x2ba2017c215042e 0x95a02cc1c90466 0x16410a802f035a))))))) (q (q (q (q (q (q (w 0xb440f982cf081e 0x154c0ac82c7061e 0x842038559137e 0x572017c067019e) (w 0xcf4299805996fa 0x2ee22288450bf2 0x164405d802f002d 0x33c02f830f059e)) (q (w 0x101c03389bf0aa6 0x1af43d140218042 0xbe44088730b76 0x2cba02fc6af0711) (w 0x1caa033c00d01ca 0x340448067005e 0x1e8c02e87b0805f 0x34044802f0f56))) (q (q (w 0x1d7c261877080bb 0x174c05f40678bf2 0x1bea05dc7650eba 0x254a067c76d045a) (w 0x3fe0d58c731372 0x1112083c9890631 0xae4083841912fa 0xe3c02b89e2820f)) (q (w 0x4ac0b5819b06fe 0x32c450841b1092 0x5f406a811f116e 0x2d7c02b81070076) (w 0x156c119821900e2 0x24e403341078b2e 0x159c08380dd01f6 0x263c2cb82d50a9a)))) (q (q (q (w 0x7b427d84ff00e2 0x15c00f82150432 0x241e680ff093a 0x8cc433802116be) (w 0x56607d811e820f 0xb5202cc5f900b1 0x2d7c004805902b2 0x7045d68b510386)) (q (w 0x8424e8107038a 0x166119886701fe 0x5da07fcb310ed9 0x106420d80ff0766) (w 0xd0c1ac82f90632 0x4ac5df859111f2 0x1c416887990aae 0x1644b581ed112e))) (q (q (w 0x11f408381c516a2 0x241e6849d00ae 0x8cc433802116be 0x3fe0be88b680b3) (w 0x14dc29c84fb06f1 0x1dc42658394820f 0x288a0b5c75f07ce 0x158c4c78687136e)) (q (w 0x1db4116816b0337 0x1d7c3b486fb0da2 0x5ae010849d003e 0x2620cdc01f0335) (w 0x1c5c3878cef033a 0x87411682150e02 0x10245be40998d22 0x31aa04cc0570132))))) (q (q (q (q (w 0x2643e887050342 0x15c2cb850b09f6 0x2fc43dc4099893a 0x68602b87d10e0a) (w 0x33bc16d8843178d 0x76638b870f0e26 0x7ce02b822d1251 0x21cc43f82d10f8d)) (q (w 0x200440f807d0792 0x76602b81d903e6 0x6841e482d100a9 0x156c0ec87dd0e0a) (w 0x7c23e819b0132 0x1640b58021093a 0x1b940e38a108133 0x15c5f8416b8356))) (q (q (w 0xa1c0e5827483b3 0x7ce0d582ad0d26 0x1ff439581b51009 0x1c3c0da86f68403) (w 0xbf432142578e2e 0x8b40ec87690ee2 0x15c23e820104ae 0x1d7a0ecc021093a)) (q (w 0x20e45fe42578342 0x76664d81d9103e 0xb43e182810f8d 0x7cc12b81d90f96) (w 0x326c04c89d902d6 0x164010849d08fa 0x106c34084188133 0x9c02b801f10b6)))) (q (q (q (w 0x86427f808f16c2 0x8d40ab821513e6 0xe3c02c80210132 0x8404c8235020e) (w 0x7542fc812080b3 0x17c411140998bd2 0x7c4b685670132 0x3400b8021093a)) (q (w 0x15344b6409980b2 0x7140e782870243 0x264010801f16a2 0x71c0908a808133) (w 0x301c56486408243 0x5ae23b883f1826 0x5ac3d2859f0e49 0x11da0b5c5f900ae))) (q (q (w 0x1d6c3af8769033e 0x4844b6855b02d6 0x26410e82411652 0x8424e8057003e) (w 0x66c02c800d002e 0x2641c782228133 0x1ccc269881e8133 0x66c2fc815d0d06)) (q (w 0x34010849d00ae 0x48604c8059002e 0x576399887d103d 0x165c016850b0361) (w 0xa3c144854d04b6 0x8941cb82010d06 0x7c23e808902ba 0x8424e805300ae)))))) (q (q (q (q (q (w 0x340908099002e 0x1dc2016c19b00b2 0x1b443b6871b036a 0x12740cd802d0ed2) (w 0x14c04c80170042 0xb602c800d0242 0x6c038816f1651 0xb6c31989450176)) (q (w 0x2a642cb837705aa 0xe2a00dc4ad00ae 0x28c31980711206 0xb54034816d05b6) (w 0x4141c786a707ee 0x24021801b0a72 0x1314180840d062a 0xa3c0e781cd00a6))) (q (q (w 0x154412e80a7001a 0xa344d1828b0a9a 0x124c00f847d065a 0x127c0d9827100ae) (w 0x1db200dc021005a 0x165c285837d0a1a 0x2844006854d00a6 0x72c0e789f3050e)) (q (w 0x105c4dc84c509b6 0x7c23e81b30036 0x6e010802d093e 0x1eac3d888510f45) (w 0x103448640438eb6 0x6c02b805c80b3 0x1a623e802d0406 0x1d741a481df0a49)))) (q (q (q (w 0x1a404cc765017e 0x8424f80570926 0x110a034c47d005a 0x1f6439280e50692) (w 0x1c9419b87b88147 0x15c3af87a50fa2 0x1244206858a8177 0xa5c5be412189be)) (q (w 0x1c9c024873082bb 0x1c8c396872b0e3a 0x25ec380404982ba 0x51c59889e500e2) (w 0x1ecc3d1842f0692 0x1edc3d587b10e42 0x6bc02b80bb0092 0x345b8812100ce))) (q (q (w 0xb424f847d00d2 0x1c02024c01b0042 0x86410e82330b52 0x17aa034c07100fa) (w 0x1aac1ef842b0a7e 0x201434586310822 0x21cc3ff8801130a 0xbec3e240bb80ae)) (q (w 0x91c0af80bb0f7e 0x15c1f0805700d2 0x21cc21981a080d3 0x1a43af87d10f72) (w 0x2dc40d7812100ae 0x124c23e8049002e 0x6c010802d093e 0x1a6068875e8093))))) (q (q (q (q (w 0x106c1ea841110fd 0xf340ac84bb0832 0x6ec01d800903a6 0x6bc4f98c2708fa) (w 0x2ee010802d093e 0x216a090c18912b9 0x4920accc9b00ae 0x56420d8a8b02da)) (q (w 0x23c22a80390242 0x27cc10c8c270176 0x84016849f035e 0x4940b681888073) (w 0x131420b840d024e 0xe40e581c90466 0x84016849f035e 0x262c53b80548073))) (q (q (w 0x87416885f900ae 0xe4024801b08fa 0x2d24220826c80ab 0x56416880570352) (w 0x326c02a821900e2 0xb424f81af0092 0x34202ac0390042 0xb440d480bb96fa)) (q (w 0x11f4119821900e2 0xb424f81af0092 0x6c01c85f90042 0x1fb405f403980aa) (w 0x23c07f80bb0eca 0x754038840d0012 0xef44f984c517b2 0x73c0e682b9168e)))) (q (q (q (w 0x11f401c828f038e 0x6bc00d80570926 0xe6010802d093e 0xe426f80590921) (w 0xe6010802d093e 0x1e943e880a30fad 0xb440d440558ebe 0x11f439f805480b3)) (q (w 0x20b43198c228147 0x28c39987b30bb2 0xb402b847d00aa 0x6c01c8017001a) (w 0x28e044805880ab 0x15205dc0890ed9 0xe400b800d0146 0x5c05140398092))) (q (q (w 0x127c01c8489001a 0x162024c02d0042 0x127c01c8489002e 0x2df202ac02d0042) (w 0x71c5d680598bf2 0x122400d801709b6 0xb4010849f0072 0x41424380588147)) (q (w 0x136c05185390d4e 0xe4244801b002e 0x166010802d093e 0xf1c2fc82450291) (w 0x184448c82ff0d0e 0xb4403480590482 0x6c23e804900aa 0xe42448017001a)))))))) (q (q (q (q (q (q (w 0x1260168021093e 0x15602b802f00cd 0x194c18383a3127d 0x7c02a868701ea) (w 0x3400b80490086 0x127c00d80390912 0x6e23e802d0042 0x1742ce80a102c5)) (q (w 0xb601f800d0112 0xb3c01689170131 0x95400b800d071e 0x11f424f87970912) (w 0x8430c823f0926 0x17c42b2402d8036 0x2d441698567039e 0x8fc00f822312da))) (q (q (w 0x1f2a01cc02d0036 0x216c48b853b0db6 0x1c401384190836 0x2be40ea8c27011e) (w 0x226c2ad854b0992 0x14544b68b510bd2 0x186400f847d059e 0x41c1c7882514e6)) (q (w 0xe4010802d002e 0x2dba016c01b047e 0xb0a01cc49f1726 0x16f421a84b90dc2) (w 0x1bbc2f9868b0d32 0xbfc1808989033a 0x152c2b388490832 0x309c036859706fe)))) (q (q (q (w 0x7540f784fb09fe 0x2094249801f08fa 0x24ec5398c9b0756 0xe424e819b005a) (w 0x5c11882b1059e 0xcd2024c01b0042 0x21242ab8341082a 0x14642c882ff01b2)) (q (w 0x23c130889b078e 0x7140e181ad08aa 0xe40248215042e 0x8c441283ab059e) (w 0x8400b8a730562 0x126016801b007e 0xdec06d80dd0195 0x165c2a688850ace))) (q (q (w 0x91c038821709f6 0x219c5af8009079a 0xb4c0c281a902b6 0x12400f847d05ca) (w 0x8c40cd802d1276 0x7e00d8021059e 0x1c416982470351 0xb3c00f81c10432)) (q (w 0x24ec024847d0462 0x7e00d819b005a 0x11f40d48089048d 0xb4c016893b0092) (w 0x7c00d800d0336 0x6a00fc01b059e 0x8c401c4055859e 0x281c49d802e80b3))))) (q (q (q (q (w 0x3416981a90086 0x7c24f805500b2 0x6c01f802108fa 0x1da200dc049005a) (w 0x11200fc7af01e6 0x692010c037007e 0xba4528402d846a 0xde1c3802f86c2)) (q (w 0x10041ff8309003d 0x1340fc83568087 0x1dc2024c2c1057e 0x1382026c71b0542) (w 0x224162405597e6 0x2984380405980e2 0x185c44080f30b76 0x19e21283e480bb))) (q (q (w 0x1f42034c23f04a9 0x32036c72b052e 0x24e4615807115f2 0x24e204cc8810b76) (w 0x6cc02040a18486 0x1c44106870a8147 0xb0c0fd8648817f 0x176c46181650582)) (q (w 0x204042824b0bc6 0x203c3f5800d002e 0x2063aa87b7027a 0x18b42dd814b0495) (w 0x20410b81d50586 0x1f2c3aa813d007e 0x15c434408180e2 0x1f2c098803f0fba)))) (q (q (q (w 0x8dc04040858eaa 0x119438b804b00ae 0x8423e880514c2 0x1fac04287b7145a) (w 0xd4c098880f0f12 0xd4c1d287550f96 0x3322025c7550f96 0x2062468a71083e)) (q (w 0xe6403e86c30bcd 0x2d0c5f540858706 0x18040f440cb80ae 0x7e40a28adb028e) (w 0x34629688e3097a 0x1e940a389a30f71 0x1de43e680d102f6 0x34602b85f310e2))) (q (q (w 0x1e944d188730f71 0x1c400680d101e6 0x8c005805709d6 0x1f543e787d10ebe) (w 0x34601280271682 0x68404281090ced 0x1f3c068808d0e0a 0x940138b410faa)) (q (w 0x5da068c01b0ebe 0x3663af80711126 0x9cc1a786bf1351 0x22e459540db8caa) (w 0x2b5c0a180db0722 0xdd43d289a30f72 0x1de43e687d300ae 0x15c1fd893881b7)))))) (q (q (w 0xe643bd8b2a81eb 0x1c9400b808d0e0a 0x36406d80f51242 0x2c02b84eb00e2) (w 0x1f3c223875f0046 0x34423e8b430faa 0x2e01280271682 0x5e43d280dd1365)) (q (w 0xd7c0f240258ee6 0x3c40bb8b2b009e 0x24e4438865d01da 0x1c406585f31102) (w 0x1de43e6805709d6 0x12b41fc875f088e 0x197 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(5,8966176071297988091968),(6,1425454),(9,7140235206648326814405909784174606),(11,1425561),(13,1990871),(15,1035927976699158551),(16,14362820694),(18,708175151799171051232499589134),(22,136905372598447),(23,55497419007054343473973257905394745414),(24,112443752355270242096283730),(27,6774587281134563412350251209130054),(28,1053967119858139311),(30,7932924208295196278922),(31,1581239),(32,1121499123901980838),(33,12618608874393092939858),(34,14362787926),(36,777458384895053156020363075630),(37,10552654605134502756383),(38,1116976274834137118),(40,333304858486759446),(41,105565397712943),(42,981886983817388059),(43,1572993),(44,96768432005135),(46,6715263431551201042458),(47,199566729756686),(48,129207784136843),(50,1504264402646474766),(51,124528251687765581784162329),(52,132506654998721),(53,1558304301049438237),(54,8043645190834743615543),(55,6789226048229627650074),(64,8276094666766854409024035485130781),(66,463918592455524369),(76,128101694824470),(78,65288783350142316842197135),(80,833257199118835734),(81,1121523313359126711),(82,123615100178952993743429638),(83,1053944579668443311),(84,72845861093901949281116299),(86,824254950485975175),(91,282270278373146871828672757766),(93,131948911910927),(95,70730203876460666418446352),(101,71032472441033499247042624),(102,21476352065),(103,1080943079768596510),(105,10551947467966604615705),(107,8120885328),(123,118477903405421912725274630),(129,136349106577424),(132,1094477526070321287),(133,136904701329591),(136,576509136184361030),(137,15052993570294320398402),(138,12322843926036473929742),(139,132506923622593),(140,70370824732689),(141,576508584213602329),(142,1085470326815842443),(143,55616380669045303061651592),(155,1062978719843836079),(157,128657490796574),(166,8120705079),(171,132506923172007),(192,869295894964707473),(195,1585337445699518551),(202,8928926755893415239707),(210,136905372598448),(211,1324114368627269638),(221,1040428282691068039),(222,1040432681274515591),(235,21475369008),(238,1360181098864492558),(240,1080990361923018823),(243,7017998479299053705291418459914246),(248,1103452285570842680),(250,2271899778879121177442568313651206),(254,1094498968963309715),(255,576523978181894170),(258,132506923434160),(262,576520133112717354),(265,9187568539678109270162),(273,16175161552),(286,106115221397649),(297,8486322008206566809616),(298,132506654998704),(308,282270278373169389826809610246),(309,129754183901214),(310,136349643128921),(313,15052993573043837698114),(338,133605361361074),(339,1040432681274720409),(340,1544751716363321358),(346,16241401970),(350,117659959230487),(356,15503999161),(364,8966176092743229816966),(369,828762948696744074),(375,183624683593798),(377,1085496717980680366),(379,2332724718724998253256490438705158),(385,70374583246870),(392,127008761045162),(393,1044953873154768926),(395,1085494518957654191),(397,23623245912),(401,163354646046384696539016463816118745096239),(403,133050571571281),(405,1121528813870227632),(406,12282372246),(409,128108541304966),(412,3210093795282249834513),(413,108203104088588605979025455),(415,226506979254320),(418,111829881506892948152139803),(424,1058466322714157231),(425,1288061931101593614),(433,4132561606105499009058),(435,157241839968278),(440,129207784546474),(441,1044936274593112094),(444,128104917229738),(445,10552519497145680912406),(448,16712098008),(449,157232243326993),(462,1441278886633414721),(463,2028471242300489109506482273075206),(464,131954348400668),(467,1012721393541574235948121825294),(470,16712081438),(472,12619077197077225750535),(474,1117025214511390934),(475,1121529913717514440),(476,846824134927031085112714854422),(477,1012735900393173226457181380626),(478,101716570980494),(480,12885434424),(481,846853145309220565352855535686),(482,12470512453668838203410),(488,576522881690370096),(489,990912328102002771),(491,15052993573043099418649),(498,124528251687765581851271193),(499,1116998272918429726),(500,292760366138703886),(501,136905372663961),(503,75264192537659647664259224),(504,986391134678147211),(505,1504246260704862239),(506,9150449853955188408377),(516,9150666030035837517881),(517,193522637168717),(520,925784),(539,1508736113819459598),(540,14942313105852398665794),(542,1053948423730757738),(545,508947441903648782),(552,132506721845329),(553,1058470171877269679),(554,9866182799),(563,1532033),(566,247616118703174372530829410332),(567,133606502260949),(572,96218407903247),(573,1089973376687415471),(578,3947868971642804027406),(581,12952453150),(587,194620672491619),(599,1085496717980950733),(600,1121530463339176129),(607,8590688273),(609,8120705080),(611,51509897194785923004818461721001803782),(614,132506923376816),(615,1288059733152096281),(616,1612345298024849446),(618,132504104468633),(620,1085496714625147022),(625,132506923581658),(628,8043600154838469697559),(638,1058466322579603590),(643,1121529913650462902),(644,1080981568514555993),(649,8855274888140710928435),(651,4722911482202137485337),(658,576519582752784426),(664,8855491099955487432747),(669,8043483010117646147598),(675,576524531696025650),(688,1675405039931916340),(693,1117025764669882573),(696,1292596318933803034),(702,1080966727188471920),(706,2353044271366085089298874074783786),(716,3473536),(717,9150639005139001679915),(723,14351864145614343323654),(725,14499438098204019736582),(727,136123914217843328727649038129032387969030),(728,14942159955973048975366),(729,15089733908562725388294),(730,1842027226665943074),(731,3449143),(733,3514655),(734,3547451),(735,3383424),(738,3350793),(739,9150404801458388541468),(741,136905372565657),(742,136351656189982),(743,3547409),(746,136905506963666),(750,70374851739677),(754,136903694696631),(758,9150449830856921317392),(759,136354072633434),(760,132505379938449),(761,3539072),(762,136905506881720),(769,72539681625894416395173932),(771,2941231),(772,136905372655769),(774,3547439),(778,1288077325875011601),(779,70370824765462),(780,16712081601),(781,11437499272096353927190),(782,1044962122310148135),(784,3547447),(785,14315123807345938333762),(797,3547457),(798,1121529913650503862),(799,105556874756126),(801,74958713987363625830318110),(802,14942313105852063088706),(803,132505983885488),(805,1099011914909302966),(806,1085494518957547718),(807,8633918497494601515146),(808,842269349062525062),(811,23623311433),(813,3481935),(814,3514703),(816,3187027),(817,78623671574550),(819,1504264404861640778),(820,4722762843619399516182),(822,3514711),(826,66524816007216),(829,183623408033806),(830,3514715),(832,8966203116540420317386),(837,8590688336),(838,238052857880624),(841,136901480022191),(843,38690090848689662831632432),(844,3449191),(845,3481959),(849,1504258906229186574),(850,8855419042361449373723),(853,3416427),(854,126449676247070),(858,1040455773099253926),(859,1085496717980688559),(864,10551929455767118389273),(866,4722884429266077171738),(867,3481963),(868,3449203),(872,16106790942),(875,9187577560622803075265),(878,133605831123122),(879,188030850195478),(883,86443952171191957568323601),(884,123616834470152191827386402),(886,3408000),(887,3440768),(888,842273747645841542),(889,576509136654090262),(890,963872582959571002),(911,3813882065300745560858799776979027927192846367),(926,132506922590289),(930,132506654728362),(931,199027308986435),(953,1288077325875011598),(965,1085496718316232879),(969,129205167054990),(970,1117024663345430617),(971,132506990731457),(972,1094477525197996179),(973,576527279736946744),(974,62870636662092568835793031),(976,100615582834826),(990,1117010367815032890),(1016,16107184158),(1017,2028461339989100619057313886584838),(1042,106114617417881),(1043,183626025746502),(1045,3506368),(1046,3383583),(1047,2629919),(1050,8929287095548503801968),(1059,1094503917638443206),(1063,119857236893723),(1066,194065882857486),(1067,576527280542253112),(1068,2891904),(1069,8590655568),(1070,132503433502859),(1071,4722884455657577693222),(1073,12282380438),(1075,1058442681200550027),(1077,119311240405195),(1078,72544035642981357741228062),(1079,3022976),(1080,3547423),(1081,576510784042164238),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,828762948495417479),(1085,8929066404872709161106),(1086,8120705049),(1087,1080983767806247005),(1088,3506304),(1089,576491542320398358),(1090,2351232),(1091,1734183115005848895502),(1092,108205613165563492789141574),(1095,136351992184860),(1096,1058470171944280203),(1098,15200662114419358572592),(1099,1094477525801844870),(1102,71031291808897980798419078),(1103,1288059732078305294),(1104,132503634911407),(1107,1121523864993988761),(1108,136905506832562),(1109,132506923581642),(1112,1121530463808848073),(1113,10536615966),(1114,3514721),(1116,2744448),(1117,73148904205551995882192912),(1119,132505984000176),(1120,2842939),(1121,3416379),(1122,116010826260627),(1125,8855473083357954695207),(1126,3481903),(1127,1089998118584795319),(1128,532528),(1130,3449175),(1131,2810143),(1134,30226576990133040641015836),(1141,1040432131183337622),(1142,14832853192),(1143,136345415245854),(1144,1117010367546597430),(1145,188572150399041),(1146,1121530462063755417),(1149,2176968032516785356826),(1150,2176963526167573512214),(1151,136905506963634),(1153,3383631),(1155,12323470003356264169486),(1157,1094503917571162290),(1159,1450049),(1160,2744607),(1161,1504329280880197712),(1163,16644055070),(1165,9187573024583690084522),(1167,136351656714294),(1168,3247018808625449869326),(1169,576519582282670109),(1170,1044962120432017583),(1171,1040432130981970062),(1172,8590467120),(1173,842269348726947979),(1175,136354877939814),(1176,842269899086766219),(1178,132505111232679),(1180,70370824732686),(1181,16644964481),(1182,842274297670213779),(1184,3481969),(1188,1288059732078305297),(1194,247607957051759257103510880262),(1196,3416435),(1201,132506923507913),(1202,129207784038539),(1203,132506923581610),(1204,132506990485703),(1205,1058448728581857422),(1206,134156593750236),(1208,13651108582383788974135),(1210,1414193508872806426),(1212,8120926288),(1213,96218408689806),(1217,70372704010266),(1218,131956025802833),(1219,136353804386393),(1234,136905573728361),(1235,1094477526070542490),(1236,1540287703315832914),(1237,12618090908207934595091),(1241,133603213631638),(1242,123615100178952993743429642),(1246,576524531696156754),(1251,8590688344),(1252,576519582350270546),(1253,127007620407462),(1257,132506990739649),(1258,106114684551321),(1259,1121528813870252208),(1260,14429905049),(1262,132502963167313),(1267,1288061931101593622),(1270,70371898548250),(1273,96768768655499),(1275,83571004612638),(1277,576510784042164246),(1278,202317723697256),(1280,963875879346765849),(1282,3247018808627060531226),(1285,4722762847470307696671),(1286,136904701575321),(1287,576517383058546710),(1291,12282175623),(1293,576493191252230170),(1294,4722911466257004249113),(1300,856749416570244497907391094810),(1302,1288077325875011610),(1303,1089973376754573478),(1304,1121528814205984976),(1307,136904768684199),(1308,136904701657304),(1309,127008761127095),(1312,1044962122311319752),(1314,7302553858654636807934968194465862),(1320,55497419007053436558229601451265015874),(1321,11437373169657520209951),(1324,3652689537965578338310),(1326,14832107608),(1327,73146875099735434166681735),(1328,157232243359761),(1336,193519952724033),(1337,12953264273),(1339,70373106712624),(1340,12507189738243388162054),(1346,136903761952921),(1347,238052857880632),(1355,16711876821),(1356,1099010266179010764),(1357,70372703944730),(1358,1121502421899804825),(1361,127005875183766),(1363,901329760518984575619112189995),(1364,136904768684215),(1365,136904768684185),(1370,23623245916),(1372,136904701575361),(1374,1121523865061171353),(1376,9187564037178396377293),(1377,842273192118280246),(1382,1058448728716075162),(1387,123615100291544634567647238),(1392,122105197422654854925770786),(1397,8633913992245169733770),(1398,1085463728604979342),(1399,127558852821167),(1403,3506241),(1404,15637799054),(1405,8966135553747701547142),(1406,127005405601962),(1407,1288079523287638030),(1408,1040432681274704047),(1411,114912589840528),(1412,98416425255046),(1413,8966135548799832473746),(1414,8929066404873044705419),(1415,1040432681274695830),(1418,11437499272096421175334),(1419,21475369016),(1422,1040455773099180175),(1424,1090003058870067217),(1429,1504258906229702670),(1430,13577380161131920097297),(1431,70371898548246),(1432,62128313155598),(1434,183626025746446),(1436,105557411618831),(1437,8929021365024385925136),(1438,824256600088977543),(1439,1040455773099180166),(1440,1094503917571063974),(1441,1035945574924869696),(1442,1094503917638443174),(1443,12416573610),(1448,132506923630768),(1449,1504261105521393734),(1450,1504261105521393678),(1451,968374537145409671),(1452,8670987648018593210506),(1453,1058470170803527855),(1454,129205167136943),(1455,11745239175),(1461,4362534960),(1464,128655344214191),(1467,1288079525166833695),(1469,576519582283071502),(1470,532536),(1475,233653804810310),(1476,70373106704409),(1478,1044952773643403353),(1479,136904701657263),(1480,128105386918038),(1481,128658095595687),(1488,13208386729564038815782),(1489,85771571306524),(1490,1053944579198673062),(1492,96768767614991),(1493,101167351849095),(1494,136905507012792),(1502,1630361895557619754),(1506,8892389116999019921579),(1508,123615100178952994481725446),(1509,1012654900665982928595003260938),(1511,1932092074401251350),(1512,1085463728873414798),(1513,8670811983992216232071),(1517,136904030462136),(1521,1040432681274720431),(1523,1040455773099319430),(1524,120409946644614),(1525,70373710807054),(1527,100617059246230),(1531,579421830598376856809151651854),(1534,8120893520),(1538,963872585039691799),(1546,1504242962169978911),(1548,11437373169657520111647),(1549,10551803352778528759833),(1553,1441222253865263129),(1554,117570471193471488694116358),(1555,118207768879242),(1557,157233317142550),(1559,1099011913835569335),(1564,837770698042949747),(1565,1040455770481934478),(1566,132503500677295),(1567,11879317569),(1570,1914089222441812010),(1572,117570471175457090184601610),(1574,1089973376754573487),(1577,767576023550124882096065527823),(1584,96768767647783),(1586,13872496542763753201720),(1588,112443752355270242096021554),(1593,100617059180686),(1600,828762948562706567),(1607,3288653839),(1608,1825580289944514910987658006249487),(1610,136903694819512),(1613,16107307089),(1614,12322825909438941159438),(1616,576510782163099662),(1620,136905372598417),(1621,1288077325338140697),(1624,136904835760332),(1625,9187451410349575798929),(1626,4722780864068981088282),(1636,15052993575241854238749),(1638,100617260572822),(1655,9150404794861318774800),(1665,1062978719373934731),(1666,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259459f81af0121 0xfe406587d5093a 0x11f43e7400b8016 0xe6442d400b8016) (w 0x16d436a85608123 0x34621083fe8197 0x1ee389807b0ed9 0x297a06cc66d0801)) (q (w 0x167421e40db800a 0x3f406d40f580ae 0x3fe038896a81b7 0x4160388211120d) (w 0x6340c88bbd0f05 0x6340c884f2820f 0x200c15a89228243 0x1ed40728938824b))) (q (q (w 0x52604482b5007e 0xf7c1b083210c45 0x104459a8ab507e6 0x20720a5c089072e) (w 0x1d4c0bf814b09aa 0x3bc0bb8353184a 0x24e42dd865d116a 0x2240a487351102)) (q (w 0x1fa43c382b50ede 0x1f2401f87b5101a 0x1fda0a4c79f059e 0x1e7c23e876f0236) (w 0x1f6a08dc14900ae 0xb743ed414b8782 0x46e08d873482b3 0x10e20adc2d10ea5)))) (q (q (q (w 0xf5c4e3885b08c2 0xb6c14e8ae10b6a 0x20343f48787043e 0x22d420585bf0c66) (w 0x1f6c39a879f1102 0x52402b811b1006 0x11841c9811282bb 0x102c1eb89c710b6)) (q (w 0x24a20afc881116a 0x15c3ed879f043e 0x57416f41638292 0x18cc3c385b5053a) (w 0x1fa4406815f0b7e 0x46c401805702c6 0x46e0a487db0e6a 0x50430b80b508ad))) (q (q (w 0x46a0a4c8810cfa 0x1084201411b802e 0x2c24566415d8612 0x59610e83e882c7) (w 0xa6014802310e9 0x24c438a83830edd 0x8e40ac416b8236 0x3fc0bb4159843a)) (q (w 0x17cc4948871043a 0x5660ac811a81ff 0x2a6a0b6c1c51749 0xeec040416f856a) (w 0x11f43fb80ed07fa 0x104434584651006 0x20343f48787072e 0x166432d85bf0d0a))))) (q (q (q (q (w 0x1f22040c2d700ae 0x4940ad416f82de 0x2fbc3da412588fa 0x1fdc07380f30e6a) (w 0x206430b80dd024a 0x46c0ea816f03da 0x2040ad4125856a 0x1c545e88b3b103a)) (q (w 0x5dc530807100b2 0x46c44086170b76 0x2cea040c125056a 0x298402c821d11a2) (w 0x220440185bb10e6 0x49415a811b08fa 0x9ca040c0810f92 0x3b41fe83bb05de))) (q (q (w 0x2ad42cc86170cb6 0x1fa43c383970636 0x22ea0adc2b5101a 0x46c0bb8a6100e2) (w 0xad442c416f910a 0x5bc0ad881c82f7 0x2043fb817b056a 0x29740b84081824a)) (q (w 0x47c04e809b0836 0x20409582b501ba 0x22c00480d502fa 0x24e404dc11b011a) (w 0xad408d821700e2 0x56e15a8662824b 0x2074054815703ed 0x24a404385af0456)))) (q (q (q (w 0x1e1c3e481471006 0x1f6c08d880d0fd2 0x11c15a817d13aa 0x46c10c82d10102) (w 0xad4092815b1272 0x55c63987b482af 0x46a0abc11b02b6 0x142c41a415b98e6)) (q (w 0x2d54106838f072e 0x21cc3e481ed1032 0x3cc3fb847d1006 0x166432d815b0f6a) (w 0x7540ab81730136 0x20415a811b024a 0x5f44ea814a8137 0x26e38a809b051e))) (q (q (w 0x1ed40e080f30141 0x11f43fb82b50556 0x28604081331006 0xa440ce80b704fd) (w 0x16dc543808703a6 0x1bbc2f989390132 0x2449e87b501e6 0xad43f48b5f0076)) (q (w 0x1fdc08d8931025e 0x1f6c099880308fa 0x20409887c914e6 0x1c5404d87530142) (w 0x8640ce84c68137 0x24e4038804700ee 0x1bbc2db811b0fd2 0x19ec22684be80ef)))))) (q (q (q (q (q (w 0x3cc3fb847d1006 0x196c040807702e6 0x5aa03bc2b50b32 0x2fbc640800901ba) (w 0x1dc3da82ab127a 0x16ec04d811b0576 0x123a03bc2b51102 0x1fdc03e8383193a)) (q (w 0x51c401847d064e 0x196c2dd80770f92 0x16fc2cc88810d0a 0x26c0498081056a) (w 0xa3c53b87da80ef 0x4a049c58b157a 0x208434b8b3b00fa 0xca408985c50126))) (q (q (w 0x1fa419f852b0992 0x874086811b101a 0x16fc35d86850b92 0xf7c20d85990cb6) (w 0x4e15a868b10b6 0x18cc00981591039 0x4e15a80770b7e 0x1f6c59d82391641)) (q (w 0x87400989290236 0x1ed2009c2b500ee 0x1cd43ed803f1292 0x24a415a88810b76) (w 0x1de10e8013056a 0x87403b89291675 0x1f2203bc2b50236 0x21f439a4093832a)))) (q (q (q (w 0x1a4c5c487b48137 0x4c39a82b50236 0x26c410407780ee 0x24a009c01300ee) (w 0x4c3ed82cf05a6 0x136c5e240138102 0x1de11a83170e8a 0xde2009c0130edd)) (q (w 0x2d1c5f140818a5e 0x6e40e382148127 0x2444489409b83da 0x22c382839b0706) (w 0x2c3c5d580dd0012 0x21d412c875f0136 0x7b43a287d90372 0x24e0f68093007e))) (q (q (w 0x26e59684c90209 0x1f441dc81470551 0x1c449c875e8143 0x37401f8057124e) (w 0x21540c340b791d6 0x13fc3ee845d08be 0x2f8c02b8b3f055a 0x6e401e87cf01ba)) (q (w 0x1d7c00480c1018a 0xfc47580b703de 0x46e01f8a00820b 0x41408d890b0141) (w 0xf406e80930f72 0x1c943af80c50372 0x2dc0f7800901f2 0xef4038803f11d6))))) (q (q (q (q (w 0x1e6a050cbe30372 0x132415687dd084a 0x2d5c26287250f9e 0xa3c050802b01fa) (w 0xfc02b88eb17c6 0x24c133802b8372 0x1c418089208143 0xcb40e78219124a)) (q (w 0x24c0dc80c3145e 0xfc3e780a10056 0x19645c80648143 0x108c01f80a10ebd) (w 0x11ea050c03f0f9e 0xfc3c780b78126 0x30c1558b008187 0xfc3c780a10e4a))) (q (q (w 0x72c0e78b008143 0x2dc061c1b9168a 0x2fac4ac8344816f 0xc043e886ed1436) (w 0x73c249892508fa 0x8640ea80711476 0x28405b8b01042a 0xac12280c30026)) (q (w 0x6e402b80930f72 0x233a015c03f0f1e 0x24e163802b0946 0x128c0498a3b17c5) (w 0xc4401f878f0056 0xfc015878f0946 0x9c42e808e8127 0xfc3c781cf124a)))) (q (q (q (w 0x9c11a8b00804f 0x29a013c03f0f1e 0x6e44f980090212 0xfc049802b0f1e) (w 0x13244378b2c8143 0x29e38287d900ae 0x29c492830100c9 0x1f643c78057043a)) (q (w 0x28401f8705004e 0x15c032402788aa 0x1f640e589250602 0x6e401382190e0a) (w 0x86411a803f0f1e 0xfc3c781b9004e 0x1c1403e875e804f 0x1e3a013c03f004e))) (q (q (w 0x196013803f0466 0x1f74617842503e1 0x1f3c39282ad16e2 0x23ac01e80c501f2) (w 0x6ec147800904ba 0x9c0328b0113e6 0x1e3c0dc802b0126 0x14e2013c03f00ae)) (q (w 0x22e45a9402b82da 0x2c5463082be807b 0x19612686210b7a 0x188a049cb410025) (w 0x1cca050c46108c6 0x16742d087370c32 0x2de03e8700814f 0x1dc2061c07d0e2d))))))) (q (q (q (q (q (q (w 0x16843d9410597fa 0x46e2ce848e8213 0x166c30c85a10a61 0x168407a4125801a) (w 0x80c092805681eb 0x4be30c8056824b 0x49602b82cf0249 0xcea053c0a700ad)) (q (w 0x26940a5c8770c0e 0x247c079891682af 0x245a0acc057007e 0x15c30c815b8112) (w 0x5be2ce87ca82d7 0x2fdc23e87730089 0x18b42dd8057007e 0x5bc1228125057e))) (q (q (w 0xb4c30c891f122e 0x5ac02b803f059e 0x3242b186d682d7 0x24ec167826104c6) (w 0x5ac064c057007e 0x5c62ac801282d7 0x2d54022847d0bdd 0x83c305865d1656)) (q (w 0xe3c2f8810300fe 0x15c01f891f033e 0x8fc0b586dd0a6e 0x3d43cb892f093e) (w 0x5ee02b8619024a 0x67c126815b0909 0x5fe02b803f123e 0x24bc0bf817b0025)))) (q (q (q (w 0x3d4167816f0f2e 0x15520bdc0570c32 0x127c0bd816b0b22 0x17c27a417f895a) (w 0x1140ac888680bf 0xbfc4e5847d033a 0xd242f782a5122e 0x49401f815b00be)) (q (w 0x146c28580f502d6 0x24bc12a838f02f6 0x15c11f861902fe 0x121430e838a80bf) (w 0x136c12a838f02b6 0x1b1c2798495125e 0x93415f862b0cb6 0x186448f82cf02de))) (q (q (w 0x128c02b823f007e 0x5ec285805f0026 0x1f1a02fc0f5024a 0x16843a841598b42) (w 0x94c11388ca82b7 0x15c01f820f0416 0x1ea0bdc05f024a 0x156c0ab407b8b42)) (q (w 0x14841918585051e 0x1aac27b84f305d2 0x12540a58605094e 0x204a0a5c56d10ee) (w 0x4c43f841578b42 0x17c01f810882ff 0x158c258418580ae 0x1cc52c418991fe))))) (q (q (q (q (w 0x884149801501c2 0x2c5413f820f0a8a 0x161c0ce855b0412 0x93409284df0982) (w 0xd8a00ac0570566 0x13dc27982210526 0x55c24a814b0646 0x202c3f38713002a)) (q (w 0x15b402f81250f0a 0x5ea00ac5a101ea 0x2902039c05f00f6 0x28e426f843f0876) (w 0x1b2400a80a700e6 0x18a446686c70b6e 0x56412682bf0c56 0x4940c480130946))) (q (q (w 0x15c167805f02d6 0x29cc0534015830a 0xafc31685bb1836 0x62400987f1049a) (w 0x5ac092815902b6 0x15c16982cf00be 0x17c49d8015030a 0x17e12482c0802b)) (q (w 0x1312039c3af01b1 0x22a4009407b8662 0x496159805681c3 0x154615857102b1) (w 0x1fc407282d3059e 0x15c01f812f0212 0x5c00d8013014e 0x1fc202ac47d0406)))) (q (q (q (w 0x56c438817f145a 0x67c25a82d30d3e 0x2eb40ab84930992 0x42400a863d0a0e) (w 0xb3c0ac803f008a 0x4bc092805700aa 0x5644f383a08297 0x4243f880f3059e)) (q (w 0xfc02a8045025e 0x9fc30f85bb00ae 0x93402287f101e6 0xb3c0ac814b0026) (w 0xfc097810900aa 0x55c0cf814b80ae 0x15c097803f0212 0xfbc26e807a825f))) (q (q (w 0x52c0ce8ab909be 0x154092812f002e 0x15a02ac20300ae 0x15449d8015022e) (w 0x15c16782f280f7 0x15449d80150406 0x1542ce8754825f 0x17bc09e8a288297)) (q (w 0x119c0b7845f117e 0x19f434f85bd047e 0x274c26484b50d3a 0x67c49d80150a2a) (w 0x4bc249803f123e 0xb4c0a5807b125e 0x141209ec05700aa 0x40c583807f03ba)))))) (q (q (q (q (q (w 0x4f44b685670be2 0x132425a869f0c1a 0x8fc11189d3099a 0x67c49d80150a2a) (w 0xfc02a891f125e 0x4bc250849300ae 0x14ec3f8401580f6 0x7542c38af900e2)) (q (w 0xdbc0ac893b0a0a 0xb3c169864708e6 0x16542c98015001a 0x32c202ac05705c2) (w 0x245a03dc58717b6 0xb3c169816f0a76 0x15403d807100ae 0x1fe2c9805705c2))) (q (q (w 0x1ec03f88bf1275 0x15402b82e10b26 0x164c03d407f83aa 0x4be02a805705c2) (w 0x5400684d91275 0x1fe03f812f027b 0x1ec0e285351275 0x342ca8593042a)) (q (w 0x15402b82e1002a 0x494172405580fe 0x24ea03dc05700aa 0x154172807b1142) (w 0x15c1678015001a 0xc2419c891680ab 0xe3c02b803f123e 0xea203dc09f0206)))) (q (q (q (w 0x1fe26682050ad6 0x1fc00d807b0089 0x45c172892f013e 0x4f449d82051142) (w 0x3402a82cf007e 0x2af202ac057002a 0x114038843b15f2 0x306c5168177014e)) (q (w 0x15c00a800d007e 0xfc08485bb0fe2 0x564169815b02fe 0x1ee02b8619059e) (w 0xb0c00981d51235 0x5fc03d862d12ea 0xacc084815902b6 0xb4c01f80550c32))) (q (q (w 0x540068057059e 0x15c00a800d0462 0x54118800c80ab 0x9bc4aa407b80ae) (w 0x740f181db016a 0x1d1c2a48545094e 0x2e8425c84f30242 0x18a434d86c70d92)) (q (w 0x25d447d88fd0c56 0x1254126819d0a16 0x2e940d7892f01ea 0xb3c49d816d0a6a) (w 0x3403d805500ae 0x4c43aa407f802a 0x1a6c5d085750ee2 0x32a04fc05705a6))))) (q (q (q (q (w 0xf74255856f04de 0x15242a2818d03b6 0x27c31586cb057e 0x11742f7409f892a) (w 0x15241a1844f075e 0x19435886cd09e2 0x125403f812b013e 0x165428580f5049a)) (q (w 0x2e940d7892f033a 0xb3c49d816d0a6a 0x3403d805500ae 0x192c0094065802a) (w 0x2e4c2c8806500ff 0x24ec0b68535174a 0x15400a800d00f6 0x19602b803f059e))) (q (q (w 0x306c02288f5014d 0x1fc402b803f145a 0x16ec36485450ab6 0x4944ba862d0c52) (w 0x125412682d302b6 0x342518b8f02ae 0x62400980f5002a 0x15403286190192)) (q (w 0x18640ad817f00ae 0x5602b82d300ca 0xfc48f86190211 0x56200ac01500ae) (w 0x15c16780150c32 0x15c167801502de 0x28b402ac885002b 0x19600a85f280af)))) (q (q (q (w 0x179c4a0865b0135 0xe6c19680dd02f2 0x874038811d103e 0x543b8808b0e2e) (w 0x206c5bd880480f7 0x314c49c409b802a 0x27e00a85f30c42 0x1fe2053c21d0429)) (q (w 0x87404f80f30036 0x1edc3b880151252 0x1f744d382cb048a 0x29c494409f859e) (w 0x5401f87dd036e 0x29e002809f04ca 0x19f43b8806b111d 0x23a035c0151102))) (q (q (w 0x106c136821b013a 0x217c379828f033a 0x1dc41848a5301e6 0x1ac402847d0ff2) (w 0x27c00988151036 0x1edc05e8b09048a 0x1884053800904b2 0x1fe2035c0150be6)) (q (w 0x1c41c6830908fa 0x2d6c5ac83430f26 0x2054440865d00d6 0x1ae00a809f0942) (w 0x1f740d58c3f13e5 0x1ac5868015007e 0x3fa035c2cb013e 0x543b887dd0256)))))))) (q (q (q (q (q (q (q (w 0x2c3c132409d859e 0xb2c04784550052 0x72c5a28b470f26 0x1ac57e8233035e) (w 0x1ec586402983da 0x6bc0e58b450052 0x7b4035879315fa 0x26a03dc09d0053)) (q (w 0x964666409d8732 0x3cc07387b70e6e 0x11f43fc893901ba 0x27e00a80710ee2) (w 0x236046808b0011 0x39c3db8bef0e6d 0x1dc408c80dd01e6 0x1fe404f808d0e2e))) (q (q (w 0x27204fc01508fa 0x27604f807b00e2 0x271a053c7990025 0x28431189c907b2) (w 0x5dc00e81450b4e 0xe4432d85bb071a 0x166444089390726 0x203c3f580710136)) (q (w 0x20141a487710f12 0x2bc03d881b013e 0x5404e8717011a 0x1ee00d8012803b) (w 0xf9c3af80cf0c7d 0x11940998cb4811b 0x2940bb409b802a 0x16ec13980f101da)))) (q (q (q (w 0x22044e386170722 0x1de43af80150d16 0x2f2204ec7d30f9a 0x16ec1398025010e) (w 0x1a2c44089c70722 0x1d7c04e81310f72 0x543e987cd0ef2 0x2f241818cc8804b)) (q (w 0x27600a808702e6 0x19941398b430785 0x3b43d285b3004e 0x21c04e8617145a) (w 0x1de43af8b390106 0x11a43e787d30f9a 0x16ec37788d508d6 0x1e9204ec0151102))) (q (q (w 0x1dcc06e87b91366 0x16ec04e893906a6 0x1f3c3af853d1102 0x1d7c04d8025002a) (w 0x6e00d87cf0e86 0x2a72012c01513d9 0x541e8409b846e 0x9341488048813b)) (q (w 0x27e1558c3c8093 0x4a052c9f70ee1 0x127400940b58aae 0x32644b8012817b) (w 0x4a065c53d0945 0x152c00940f58a9a 0x40e00a82de81ff 0x4a084c015091d))))) (q (q (q (q (w 0xf3c00941178ac6 0x48600a848c823b 0x98a092c25b0025 0x974009412f8a7a) (w 0x52e00a8938827b 0x271a0abc53d0941 0x540884159802a 0x56e00a88828223)) (q (w 0x19a20b5c0151439 0x54505416f802a 0x5fe423801282f7 0x215a0c2c0150b7d) (w 0x543774189802a 0x65600a86ec831b 0x16620cdc0151101 0x544e441a1802a))) (q (q (w 0x6c623780128353 0x4a0d9c0150c2d 0x5442d41b58d02 0x70e29e8b0c8377) (w 0x217a0e4cafb0025 0x544de41cd802a 0x76600a868a83a7 0x4a0edcbad0025)) (q (w 0xedc00941dd9616 0x79600a898283c7 0x2faa0f4c0151845 0x17d400941f1802a) (w 0x7de00a85dc83e7 0x2cba0fcc0151a09 0x5454d41fb802a 0x82600a83028403)))) (q (q (q (w 0x7fa08cc0150231 0x543cd41ff802a 0x83e29e8c4c8417 0x27ea0fec1fd0025) (w 0x542054211802a 0x88600a868c843f 0x1b12113c5d50025 0x5434b422b802a)) (q (w 0x8fe00a8a0e8463 0x1492121c0151941 0x541064247802a 0x61e00a8186841b) (w 0x84a125c0150de5 0x5403742138a7a 0x94e4d9801280df 0x151a12bc53d10f5))) (q (q (w 0x5405f425b802a 0x17600a805c817f 0x26212ec3810025 0x5428b4099802a) (w 0x98600a887284bf 0x57a005c00b0025 0x14f406d415f802a 0x24600a809081b7)) (q (w 0x4a0a4c0150291 0x5401e426385b2 0x4e00d8012802b 0x311200dccef0e09) (w 0x1ec201ec1a1092a 0xe5c088420d841a 0x99e20887c684cb 0x1a12136c4110f65)))))) (q (q (q (q (q (w 0x23540c6426f830a 0xa06342810884eb 0x682143c2450169 0x4ac0ff42898d36) (w 0xa3609583d283ff 0x682148c9690c99 0x156c14342938cb6 0x19741778a50850f)) (q (w 0x107420f819b03b2 0x111c3d387ad0376 0x13ac1cb847d008a 0xf0c46b8176852b) (w 0x2b5c2d986610106 0x3b407881130c46 0x6c414882fe853b 0xa4605e84af0a2a))) (q (q (w 0x35c32b83910539 0x1dd43d687b711e2 0x11f402284470f4e 0x26a214ec19b116a) (w 0x23c414e818707b6 0x19b423e80450f6e 0x22c214ec19b116a 0x14540f1811712c6)) (q (w 0x1ecc14887af053a 0x5fa148c7a3052a 0xc243d78093038a 0x11f402282910602) (w 0x5fe11d832a8127 0x32a148c6c90319 0x71c1648afd03da 0x1dc0658316838f)))) (q (q (q (w 0x2cfc0f780ca852b 0xd4093429d8012 0x9e02980268543 0x8640f680cb1639) (w 0xa6458b4053842a 0x1be147806e8547 0x1002152cbcf0335 0x230422b42a991e6)) (q (w 0x2a62158c14712ea 0x17343af40ff81fe 0x2e453c83c48567 0xc2411f82a507b2) (w 0x52c0d98047010e 0xa9613b8b6a8173 0xba400681df048d 0xe320efc7bb05da))) (q (q (w 0x19740ea821700e2 0xba4173819b048e 0x77c11c821785da 0x28c43f541df859e) (w 0x1d1c1c7850b0cea 0x65432e86ab070e 0x13ac17482e70336 0x85c10e81df0f9a)) (q (w 0x197460a8760842f 0x3417482e71056 0x2bba0efc1df042e 0x85e26d8afd178a) (w 0x1ec3c582b10f75 0xbac174844708fe 0x1da158c1df0fca 0x1f9415887e108fa))))) (q (q (q (q (w 0x10dc393407783be 0x1e4400b8089182a 0x1de17482e700ee 0x77e17582ed12e1) (w 0xba417382931829 0x77e14881de8563 0x12ca03bc0770ec1 0x196c34d83870e7a)) (q (w 0xbb417482e70cd6 0x108401687ea856b 0xb9c17582b507fe 0x8e408187cc8573) (w 0x12cc2648b51043a 0x197c32c863b0d32 0x1f7c15c838f070e 0x1f8c17682e905ce))) (q (q (w 0x77c15cc07b00ee 0x77c35b87ba83bf 0x77e03b82b902ae 0x1e440cf82890971) (w 0xbb417381df033f 0x1b7a0efc0770fc6 0x12cc13b84c9114e 0x1c9c0c686990972)) (q (w 0xb9c14c82970fd6 0xa3c03b87e305da 0x12e45d4838c84ef 0x6340d086990cb6) (w 0x8e417682e905ce 0x1f8c15a82770f9a 0xb9c0cf81df00ee 0x77e03b87e305da)))) (q (q (q (w 0x18ec46a82770205 0x132429a821d00ca 0xb9c0c686990966 0x68436384f10a16) (w 0x1f8c0ef87e505da 0x1f3213bc2e900ee 0x142c29a82770472 0x1b1c25984f10992)) (q (w 0xb9c0c681a10d32 0x77c3f282ed05d2 0x1f8c0cf80770fc6 0x1de17682e700ee) (w 0xba41738b870341 0xbac17380d0833f 0x67e0cf87e681a3 0xa442a4407780ee))) (q (q (w 0x1e9c11a869283bf 0x39c028427780ee 0xb9c3c880170e4e 0x1d840cf827705d2) (w 0x342028c07b0fbe 0x34603d87df04ea 0x14606880510fd5 0x77a068c07b08fd)) (q (w 0x14602882eb05da 0x63412286991111 0x23443e6405180a2 0x67e03b87a7007e) (w 0x87410382190f21 0x1c425c819d033e 0xb9c0c6814b0d32 0x3743f1876105da))))))) (q (q (q (q (q (q (w 0xbb417387e300a2 0x1d82028c0770f4e 0x11e40bc419f8562 0x77e31d88710206) (w 0x1c43f38aed0e0d 0xe1c1c688270732 0x6e414982e905ce 0x67c3c880770f4e)) (q (w 0x54c004405180a2 0x1de0db8891113a 0x516041814502ed 0x67e02880df1795) (w 0x5d40a581411369 0x1c940af8145033e 0x21c43af87790fa6 0x1620bac05100ca))) (q (q (w 0x17c429b41b78466 0x133c41781e8840f 0x3064023826883d3 0x1884516877304fe) (w 0x862134c05110e2 0x13443c04275946e 0x97213bc18b0322 0x108408d42898836)) (q (w 0x1dc402a804a8237 0x11f401080d70097 0x3cc551870081af 0x11f401081b301ba) (w 0x1bc5be42918df6 0x1c0401f870500df 0xa443878309140a 0xe6438186fb0262)))) (q (q (q (w 0x12c21080d71746 0xca025c47d0042 0x3c404a85ab0b82 0xe0c1b580b10286) (w 0x1be4236807d14c2 0x1ce43a587410e76 0x173c438810d088e 0x107420f812100ca)) (q (w 0x14423e80210212 0x1bf438687f28067 0x298407880ed0106 0x14409889e706a6) (w 0x9cc03e83a68163 0x2c43e087030eee 0x8a43af40b180a2 0x9243ad85b5007e))) (q (q (w 0x35e3b38757049a 0x35c13f85e50eb5 0x25c04a800f0022 0x4d409c81610b66) (w 0x1443ab875d04ba 0x4606b82c0801f 0x75c3af89750915 0x1d7412e800f0022)) (q (w 0x17c2b0825a801f 0x16cc17b813504a2 0x1b4c007807500f2 0x1d9c37d82730c8a) (w 0x11ac058875d0eae 0x107c20e825d0066 0x8408481210836 0x18ec025856d08fa))))) (q (q (q (q (w 0x16f431085cf10e2 0x2b02007c05100ca 0xfac21f8a8511da 0x12c007838f1936) (w 0x1b9c39c400f84de 0xe0c1a98c048023 0x108c0dd403380fa 0x44019871b0732)) (q (w 0x46007847d0042 0x42019c4230211 0x154360401180aa 0x1bdc38186fb0df2) (w 0x11f4010800f0022 0x12e12089d68023 0x26a02ac3ad0da1 0x4c4037405f8306))) (q (q (w 0x75402c835280df 0x234410085bb043a 0x28203ac1310336 0xe4c03cc1451892) (w 0x66c0dd81590b76 0x1840e1409580a2 0xc8400a406196b2 0x5602884810142)) (q (w 0x6a41c983d90c45 0x51462480150242 0x25434285bb043e 0x18440881850336) (w 0x1ec00b87fd02ae 0x1da400f804508fa 0x14440387810f5e 0x26e0e28040812f)))) (q (q (q (w 0x1e4a058c2ad1552 0x1f6206bc77300e2 0x3044314131846e 0x7fc3e340c1818e) (w 0x31e06087b302a6 0x4ac03d80570fe9 0x31c06087b30eda 0x1ee2be864e80af)) (q (w 0xd0c27f8247102d 0x124c0ea859308ba 0x3240b880a7016a 0x47402b8007000a) (w 0x1fd40c3881e814f 0x382060c45f08fa 0xd740fa40c7823a 0xd6c27b84f10762))) (q (q (w 0x197405780070686 0x684363819b0cda 0x30422e40c980a2 0x205c06387950192) (w 0x1f1c23e87f500ae 0x6143428493014e 0x1eca060c11d02e2 0x5ec06e828f050a)) (q (w 0x207c3ca815d0312 0x3840cd866d0fea 0x204c0f084b9033a 0x68434d80c1017a) (w 0x5c405a84930ab6 0x1db423e87f5023a 0x8fc26f8812816b 0xa3c2c485870836)))))) (q (q (q (q (q (w 0x3cc122811702b6 0x1db405a813d0f66 0x1d42060c47d0fea 0x10244f38017104a) (w 0x5ac0ad85bb0e66 0x1db43d980f30336 0x30440f847d0fea 0x1f1c05a8245027a)) (q (w 0x1c457c40a7814e 0x92c1c281ba816b 0x39c0a585090183 0x5a063c7f50e66) (w 0x52a064c0c717de 0x1db405d80e181e6 0xa3c2c384088177 0x1ecc0798b7d0132))) (q (q (w 0x1f6406380170afa 0x1db423e87f5059e 0x1c12c807a822f 0x4be09780a680f7) (w 0x1fd465580170e65 0x66c2dd876d08fa 0xd7408941358406 0x32441ad8bc9083a)) (q (w 0x82422e80870182 0x164c3b980f3145a 0x1db423e81170fea 0x342be8acd0f66) (w 0x1c0cd85bb026a 0x111c4058785015e 0x45e02880570576 0x218c39981e90f65)))) (q (q (q (w 0xb3c3ec800d002e 0x45c0628acd0eda 0x6bc4bd40c580ae 0xe0c00680710e26) (w 0x66c2dd80bb0296 0x10140f0876d01e6 0x31403d87b301e6 0xf2c3fa83af0eda)) (q (w 0x15c0cd866d022e 0x1f40db871280af 0x3cc05d800d0296 0x11f43d987f50eda) (w 0x1402b86f1058e 0x3243b64057800e 0x11f400280071612 0x1db203dc057025e))) (q (q (w 0xbbc0ec40bb818e 0x9cc0d383910612 0x3042d885b30bf6 0x6cc0a58143010e) (w 0x1440cd865d03f6 0x207a063c27f018b 0x1f6414782af0986 0x1ec003803f05c6)) (q (w 0x31a003c47d0176 0x1c3d9824d01e6 0x11f43fa818d0b6e 0x202c3c280af0eda) (w 0x1e05380570f8e 0x1ee1a48aa71779 0x16ca03cc05100f1 0x14432240a780a2))))) (q (q (q (q (w 0x31e02886228177 0x169a064c0510225 0x1442d5411380a2 0x4be02883ba822f) (w 0x312209ac0510e3d 0x144612413980a2 0x50e0288272827b 0x20a9c05102bd)) (q (w 0x144050400180a2 0x14602880b88143 0x56a05cc63b0545 0x820afc189050e) (w 0xfc01341618576 0x4461c78110804f 0x3620b5c0f30109 0x97c0ad819b0a82))) (q (q (w 0xe7a06cc29b01d2 0x11c00c831f06ca 0x227c516803302b2 0x10042dd81850d0a) (w 0xce0cd866d01d2 0x49c06a80350011 0x44a01ac17d0246 0x4c2023c0a10106)) (q (w 0xc240f840e98476 0x4c60f78d02824f 0x1bea0b8c5130f65 0x4841cc86d10482) (w 0x2344459412184de 0x87409084650e72 0x6ea090c47d0eca 0x26c2f241838836)))) (q (q (q (w 0xab436881830b16 0x134261409b875a 0x1364ec809b0ee2 0xa3c20d84c90625) (w 0x2dac208809d112a 0x22cc39c409b830a 0x60e36881d908ca 0x29439c8825002d)) (q (w 0x2960ec81bb08ca 0x13c424a80690ed1 0x814285876b0276 0x1b1c052838f04d6) (w 0xeb406887650342 0x2344034c75f0306 0x296090847d0eca 0x5b2034c0690ec9))) (q (q (w 0x1734024858b09d6 0x1d74147804d0eb6 0x1ce42de82d116fa 0x10440fb80650836) (w 0x1db43688225001a 0x1a43b3876501a2 0x29623e8121014a 0x4ee1d685cd00d1)) (q (w 0x29409d804d00d1 0x114a026c47d0242 0x55a034c21702ae 0x2960f689670e8a) (w 0x1eb4090c0a702a5 0x133c07180df0eea 0x66c2dd814503f6 0x21c0a080a681bf))))))))) (q (q (q (q (q (q (q (q (w 0x54c0cf814b0366 0x16ec0a287750f5a 0x1bf4090413b8336 0x8dc0c0416d8e1a) (w 0x21c0ba814102da 0x252444f82970366 0x37c006813b01ca 0x66c2dd810d028a)) (q (w 0x8f43854181851e 0x13a43d5838300da 0x66c2dd810d0302 0xb3c0364181851e) (w 0x43427487ab06f6 0x482036c19b0b76 0x21c3a5873b0282 0x39444f80d30366))) (q (q (w 0x60403681450276 0x5d2036c19b0b76 0x8640ef816d046e 0x1c4043819d049e) (w 0x252444f827d02b6 0x37c09d800d01ca 0x66c2dd810d028a 0x1f42069c0650c42)) (q (w 0x67410c81df046e 0x9f400680710e16 0x1eac0fd814b0706 0x43403680d309d2) (w 0x194310819b0b76 0xe0c639870a80db 0x52c038819b0b76 0x13403681fb001a)))) (q (q (q (w 0x30e2069c47d01a2 0xd840ec40df8082 0x66c32e83910712 0x1f440878b1681cb) (w 0x6944024121807e 0xe3c38583e50482 0xc6c08480911002 0x61434286330242)) (q (w 0x344036803f0fa2 0x34e02680d308fa 0xf63ff803d0ff9 0x6cc04381410225) (w 0x16ec0a2819f0296 0x64c63441218336 0x1b4c090818f0322 0x1b240a980bb018e))) (q (q (w 0x614342821f031a 0x2ee2168429085e 0x52c10880870001 0x4ee0cd85bb028a) (w 0x51c5bb8a61045d 0x44c00081030c1e 0xefc09d80e3021e 0x1dfc4fe854503a6)) (q (w 0x129425481970332 0x18cc05d84ab094e 0x63436481850d76 0x66c2dd814504e2) (w 0x5dc1c284b28003 0x203c025844b100e 0x7e4405870d03a6 0x1b6425584a7094a))))) (q (q (q (q (w 0x1a640cd85bb030a 0x1e12025c38f031a 0x31c09081070446 0xe3c1c9804b02a6) (w 0xc6c084809108c2 0x87c0ba800102b2 0x1b1c036803f01a6 0x3440c281a10d0a)) (q (w 0x6086804d08fa 0x12e08582ad0145 0x2bfc036c08703cd 0x1b40bb40a38266) (w 0x2ee0dc80de80db 0x44c043830d0719 0x125403d81490d66 0x1ccc27187310692))) (q (q (w 0x684363865d0e3a 0x1cac0cd85bb028a 0x34e05885e480f7 0x87c03d84110836) (w 0x1cac39781850d0a 0x231410940df82ae 0x229c21d83330832 0x5c08082af10f2)) (q (w 0x11f4068804b01be 0x1ea025c001009a 0x37e39781570822 0x66c45a821f00f5) (w 0x38e39781570e56 0x1ba42ae829f18c9 0x32407183970462 0x1cb439780df084e)))) (q (q (q (w 0x87c0c286d90e3a 0x1cac0cd88b50cae 0x18ec1ce40df8e6e 0x71c45040e380ca) (w 0x37c0718733187a 0x134025803f0e4a 0x2764000847d01a2 0x38e11d825481bf)) (q (w 0x2e42080c11512f1 0x4041c78539038a 0x87411280dd0e66 0x22411081fb004a) (w 0x19432e80df001a 0x1cac39287370336 0x11f401f804b13b2 0x1cba025c001009a))) (q (q (w 0x87c4eb815700f6 0xe3c39581850d0a 0x243c39b83970e66 0x1c641668725029a) (w 0x1c840a381330e46 0x1e4036407b8e56 0xe4c03d806d8366 0x19f42dd871d0e5a)) (q (w 0x1e639587210336 0x1cdc1198af904e9 0x1c437b80c70cae 0x5dc5308139001a) (w 0x1c7439681b3004a 0x5140c28685043e 0x106c1ef819b0b76 0xc8408980a0804b)))))) (q (q (q (q (q (w 0x11341c383890032 0x6ec01280198282 0x19740a2807903b2 0x1cb438e819b0b76) (w 0x62012c7210e56 0xa6413e4019828a 0xb4c10c87d1033a 0x10c423587490466)) (q (w 0x1e61ef8671018e 0xa3c0be8c270541 0x9ec3a481c30ca2 0x93c09687bf04ae) (w 0x1e4089813d015e 0x20c04381730e16 0x9400b807100fa 0x34402680010096))) (q (q (w 0x106c032862107f2 0x29a03cc47d0256 0x3bc07580c9009e 0x1e40a580e50712) (w 0x16ec32e801907be 0x1340ec81bb0336 0x2344647827e80f3 0x1ee0328621049a)) (q (w 0xadc044caf9114d 0x20141c580af80e2 0x6403c86570642 0x40258025002e) (w 0x76423e80d1009a 0x16ec0c286850376 0x5a03cc19b0cba 0x22400b40af815e)))) (q (q (q (w 0xa8c4024089819a 0x402580250112 0x61431980d1009a 0x29cc3e8408988fa) (w 0x402580250112 0x1c2c23e80d1009a 0x5dc0388a6108fa 0x226026819b0b76)) (q (w 0x8ac38182cf0e09 0x27415281d501d2 0x67464782190436 0x11240188497096e) (w 0x195c1908329070e 0x1b5404480a1002a 0x20c05381130d2a 0x298407780eb00e2))) (q (q (w 0x5c03c81b302ee 0x134000804b004a 0x614342847d01a2 0x1a640cd865d0b76) (w 0x7641ef818d0d92 0x45c07b40158376 0xc405981e48063 0x5dc0438ac30f46)) (q (w 0x1eac0a280190366 0x134000804b002a 0x16ec0dd83f908fa 0x560ec819b0cba) (w 0x15cc2ad88f50f11 0x1dd413c8545051e 0x3440c7818b0322 0x294404401988fa))))) (q (q (q (q (w 0x93430184f10f82 0x150c2a289fd0892 0x66417887ad0ff6 0x129425482f5032e) (w 0x6400a84ab094e 0x188436486c707be 0x6840ec81bb0d76 0x5c0c28065031a)) (q (w 0x134000804b004a 0x20200ac47d01a2 0x1eac102820d03aa 0x8ec29b850b0a72) (w 0x1340008025002e 0xe64380847d01a2 0x541cb87b3071e 0x8d412a40198096))) (q (q (w 0x29cc15187d88063 0x614319881f1936 0x1d540a6874280f3 0x29cc5af8009023e) (w 0x8d429c81d1039e 0x1a43814089871e 0x90c1308089017e 0x1c402d80dd03aa)) (q (w 0x14e457c809906f2 0x1e41cc838f046a 0x16e1cb850b002e 0x28a034c42702b1) (w 0x1e14405875110fe 0x25421380c680f3 0x16c01240898272 0x13400a80010096)))) (q (q (q (w 0x16e23e80d10032 0x66c2dd81450111 0x11c03480c88113 0x6cc0438141014e) (w 0x202c3c280890296 0xe441c98397103e 0x11e0cd85bb028a 0x87411d82390bd9)) (q (w 0x5c02d80470a6e 0x134000804b004a 0x6400a8399071e 0x1824023c47d01a2) (w 0x134000804b004a 0x32ca02dc47d01a2 0x24c400480fb01aa 0x5c0be879d0876))) (q (q (w 0x16ec1c9806c80d3 0xd2036c19b0cfa 0x87406e8b6b051e 0x70c05780690296) (w 0x1f64036812b0d4a 0x202c3c2807900be 0x11c21d805b1936 0x40258025002e)) (q (w 0xe4c1cb838f009a 0x66c33e85bb002a 0xd623e80d10032 0x20403081d50079) (w 0xc201ec50b02ae 0x14dc29c803d071e 0xe3c1cc870b0476 0x75402c4031930a))))))) (q (q (q (q (q (q (w 0x66c2dd81770456 0xa8c3048804807b 0xf442788250fa2 0x1c2c11d80310f7e) (w 0x6143198035130a 0x5c00a83990032 0x344000804b004a 0x1312000c04d08fa)) (q (w 0x82a00ac1bf0396 0x5ea00cc1bb13ba 0x2e434740258066 0xff409740318212) (w 0x7041de403381da 0x2640068071171a 0x3600081fb0296 0xd445ae8c9505fd))) (q (q (w 0x1c6c15e800c806b 0x44c3841b01a6 0xf61c78ca8801b 0x108c02280b10041) (w 0x106c0008987001a 0x11e000847e801b 0x43fc887d0f9d 0x3040a5404b807e)) (q (w 0x1b4202cc771009b 0x1dc43af838f00ce 0x2d0a02dc185020a 0x92c02c887d004e) (w 0xfc000805b01ce 0x1d6a025c00d0096 0x16406c805b809a 0x340258045057a)))) (q (q (q (w 0x14440a40598002 0x66c039815e80bf 0x114006805a80c3 0x16e0258001057a) (w 0x1dc2030c29b00c1 0x1844078789004a 0x11402c800d00b6 0x960258001057a)) (q (w 0x24d2025c0d706cd 0xe6414586f70482 0x37415e828f071e 0x13426181bb0e66) (w 0x1ca439b800d0822 0x1c94012871b0002 0x340264059804a 0x9415e871b0e52))) (q (q (w 0x9602c803f0002 0x1c2201fc4110fe9 0x6ec048838f1952 0xfc0008025001a) (w 0x13201fc001001a 0xfe006803f01ce 0x6ea020c1ab0081 0x94006805580aa)) (q (w 0x1ab4125403f807e 0x13c0934059809a 0x26a417b808302ee 0x235432d82ef0726) (w 0x5640dd80f110e2 0x8fc032818d0342 0x32a437b404f8612 0x10441c783990e66))))) (q (q (q (q (w 0xfc012800d0376 0x24ac49e8008801b 0x5e40ef8071051e 0x243c0294025801a) (w 0x11401087cf0372 0x3e414e403f8002 0xa3c49381bd161e 0x40bc81df00e2)) (q (w 0x2a8a029c1b9001a 0x5c013805301ba 0x6bc61d4027801a 0x1ec3de80d70196) (w 0x1c407984210fba 0x19401388f10ee6 0x401f819b0b76 0xfc477800d002e))) (q (q (w 0x192029c00d002e 0x9e0cd85bb004e 0x134079829504d9 0x4013800d002e) (w 0x3400b803f00a6 0xa3c58083e6804f 0x1b4437d823b0032 0x9c3b881050732)) (q (w 0x9e029800d002e 0x5e402581b7016d 0xabc05d403f83da 0x12e013800d002e) (w 0x106c029ca0d0019 0x112030c02700b7 0x184000804b009a 0x135c11a845080cf)))) (q (q (q (w 0x3cc3d2826d14e2 0x9c006801700ce 0x12c02281850d0a 0x1bea025c0610002) (w 0x1b441cc89d70476 0x1840844067871e 0x9c006801700ce 0x9e02581850d0a)) (q (w 0x12e0b7828d0551 0x18600687a117dd 0x1a600682ab1871 0x18600080610089) (w 0x21d2034c1ab00d1 0x1dc5f780ad011e 0x2244006806903da 0x1e8c0b5870280db))) (q (q (w 0x115412b40738f86 0x7b45ad845b0f26 0x184036815700e6 0x2fba036c1571122) (w 0x36c006800901f2 0x13a039c891001a 0x7c03cc8f10f5a 0x66c2dd814b0ee6)) (q (w 0x2060c6869904ee 0x5cc06184210099 0x1cc044c05d0102 0x2244030806d0576) (w 0x9c0ab800108fe 0x442036c00d002e 0xc2445582050686 0x1843e187cb0dea)))))) (q (q (q (q (q (w 0x55c000847f1122 0x32048c00d002e 0x3cc30d4095813e 0x27403c87ae813b) (w 0x1a645768277033a 0x1940c680710c42 0x400680170102 0x22440308079804e)) (q (w 0x8ec35b80950122 0x55c000847f00da 0x2060068017004e 0x1bd43e08777009d) (w 0x27e3e180918f96 0x2f4c0b140a18042 0x2d6c03b8bef08b6 0x5c0508891001a))) (q (q (w 0x423f8157001a 0x1c4598805680ef 0xa43c982570842 0x7b45ad834308b6) (w 0x55c0068017013e 0x20403b804508fe 0xa6000802700da 0xe5c18482ef0269)) (q (w 0x1e5440a8057956a 0x9dc208806d8842 0x1a640cd866d0cba 0x202c0274077831a) (w 0x9dc03b806d1026 0x1a640cd866d0cba 0x5840c28685031a 0x13ac01380810052)))) (q (q (q (w 0xa6000847f088e 0x1c3a036c5cb0019 0x1a8a03bc7af0c2a 0x312040c701016e) (w 0x3cc04e80850e1a 0x1a6413b80770102 0x4fc2dd865d0c42 0x1740cd8065031a)) (q (w 0x7c03d877280bb 0x66c2dd87d50f5e 0xa4257806c803f 0x9c0ab800108fe) (w 0x34157820e80db 0x107420f802e80ef 0x199c1848ab5072e 0x1f1c3e187c104ce))) (q (q (w 0x1c5af8008805f 0x294c02488d0813b 0x1f6440581710f66 0x80c00f827700ae) (w 0x1a14010800d002e 0x66c336865d030a 0x19431081951186 0x4013818d0d32)) (q (w 0x8422384eb005e 0x66c32e81850d0a 0x11fc014806d00ee 0x3400b80270002) (w 0x2a1454b8034805f 0xa401781ed06e2 0x3400b800108fe 0x138a014c02702ae))))) (q (q (q (q (w 0x5c039802702ae 0xbe0138157001a 0x6633a821d0031 0x1d7c3b883e70842) (w 0x84014802f0eb6 0x1adc01483ad0002 0x9c0ab800d002e 0x107c32e8036805f)) (q (w 0x10440cd81d9083a 0x1d9c3b686ad0da2 0x40108047088e 0x9c017802909d6) (w 0x9945ae8372806b 0x1d8c3b686ad0992 0x4dc1a1850b10da 0xa4017803516b6))) (q (q (w 0x55c00680170002 0x2443ae4029804e 0x32740dd402f8042 0x1c3c1cc807d0232) (w 0x24037874d0152 0x343b487d50f86 0x66c32e80010042 0x340348016806b)) (q (w 0x5c42e8060806f 0x5540354049801a 0x102034c00903d6 0x11fc2108069055e) (w 0x37407c80fd00b2 0x4006801717de 0x9c01b80490083 0x1da400f87c28093)))) (q (q (q (w 0x17200fc001008a 0x114017877100f2 0x9c024801f0002 0x3420d842107d6) (w 0xbe0008049008a 0x6ec1c782350055 0xa40068017005e 0xbe03d814a8057)) (q (w 0x2240e6819d15d9 0x7440d87710612 0x1140068017102a 0x10841f5801d8002) (w 0x4022800d0836 0x3cc3ba804e80bb 0x1d6c1f38018809f 0x740fc804f0ebe))) (q (q (w 0x16404b81850db2 0x340148001008a 0x660158049004e 0x7607987ad009d) (w 0x6ec1c7802d0031 0x9c006801700ba 0x6601580490052 0xfc406e82830049)) (q (w 0x340308bef0006 0x1f3c3b180010042 0x66c2dd80650002 0xae2088812804b) (w 0x2cac04d8c8f0399 0x1b443b6876b0d5a 0x66c32e875f0ed2 0x940208036805b)))))))) (q (q (q (q (q (w 0x4006801708fe 0x7402c4025804e 0x1ecc079802e806f 0x402287d90f8e) (w 0x44c25380c6805f 0x2cac24a80870966 0x15c17789ab069a 0x2ad41848667072e)) (q (w 0x107c017804184ee 0x111c0168037083a 0x614342801f008e 0x1a640cd866d0cba) (w 0xa40138019031a 0x7e0008025008a 0x25c40a80991555 0x44c350402f801a))) (q (q (w 0x1dcc52281a30106 0x202c3d98495039a 0xc2402089ab102e 0x108420e841f005e) (w 0x16ec0c286850836 0x7c0cd866d0cba 0x9dc023802d088e 0xa400c818d0d32)) (q (w 0x9c0008025008a 0x16400e802a803f 0x9c00c802d003e 0x401280450052) (w 0x76478826c8033 0x7e0068a73001d 0x209400640258032 0x9c1678024804f)))) (q (q (q (w 0x3400b8019008e 0x8d401c83168033 0x8ec10340258002 0xfd403a85c68053) (w 0x6400985cd16fa 0xa60d880288027 0x8cc5af82631749 0x5c00c8001035e)) (q (w 0x34007802d801a 0x384046400f808e 0x1c40008021003a 0x147423a8596805f) (w 0x3d400a8be905f2 0x2f9c1538b0104c6 0x641558a17012a 0x5c0d78001008e))) (q (q (w 0x2f435a4037801a 0x5c0d780190002 0xbe407f4039801a 0x5440318be908ba) (w 0xbc575821b0006 0xb401b801908ea 0x401286b5001e 0xe45d28015008e)) (q (w 0xe0068017035e 0xc15b84df03b5 0x22001c00d0032 0x3400b823310ce) (w 0x20540428716801f 0x190a00ac04b0842 0x1da43b680cf0842 0x5664d80150ee2))))) (q (q (q (q (w 0x9638280850fa9 0x11d400ac0150ebe 0x3e427e800f0022 0x2fbc50b809501ba) (w 0x84023800d002e 0x48a007c0030002 0x1174011816702d2 0x2c1c57c81b5011e)) (q (w 0x88c2668b510262 0xed411a88a10a2a 0x11d400680170002 0x8e02380190022) (w 0x6a016c0f30125 0xbe0eb8b17045a 0x22d40bc811b0185 0xde3198639105a))) (q (q (w 0x1c01b802f0049 0x64016801509fa 0x3c00180010042 0xc2003c0471936) (w 0x1d7c3b8875b0842 0x1c40b2800a804b 0x77427f821b042a 0x5400281ad08b2)) (q (w 0x5c012802d000e 0xc0008021001a 0x640088475001e 0x1602380231936) (w 0x5c00c85150051 0x4a003c047001a 0x21ac094400b801e 0x1c410c80ab0382)))) (q (q (w 0x11c00c81b10886 0x5f401d80170466 0x1fa008c343001a 0x4e00c859109f2) (w 0xe5c012802d0021 0x1c04e80010042 0x35408e845d0026 0x8cc4338009029e)) (q (w 0x5c0028b5f0032 0x2c0078475001a 0x14640f14005808e 0x340f9843f150a) (w 0x11c00682b70032 0x5800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,215),(1,15503720634),(2,15772156090),(3,16175161489),(6,152),(11,1425561),(12,115),(13,9150449851753615007760),(14,1117024663346004022),(15,120409476776092),(16,14362820694),(19,12953444509),(21,131956831207512),(25,1012735900725291188674200068119),(26,40047658869505203064775808533771894886),(30,136905372082257),(31,708172733763041911618972934166),(33,12618608874393092939858),(34,14362787926),(35,218),(38,48384350347286),(40,34458186293667913147867158),(41,16711999704),(42,16710828062),(45,16711999577),(47,5030607070395666391524850436136982),(50,432),(51,1121523312552976414),(58,35738087579677),(64,100952021201239343393849375),(74,16174735535),(90,15637798927),(91,819734300642762767),(113,1085494517749375121),(114,630798),(130,136345348079646),(141,193522167373904),(146,102816619585650),(161,1837523629521952844),(165,2080555022),(172,753752),(174,1540297599927115798),(191,9187564043224904753297),(198,420),(205,428),(221,720976),(228,8338914712448710787186),(235,21475369008),(249,136903694680178),(254,1017933924591100018),(275,136904365981810),(297,102816619348082),(308,8782565635006407006921443971874822),(310,131953609867318),(315,196828017123363),(320,27649572944),(324,16711041113),(345,136352328237086),(441,1044936274593112094),(504,986391134678147211),(797,3547457),(811,23623311433),(814,3514703),(822,3514711),(844,3449191),(872,16106790942),(1084,828762948495417479),(1114,3514721),(1131,2810143),(1134,30226576990133040641015836),(1144,1117010367546597430),(1153,3383631),(1176,842269899086766219),(1346,136903761952921),(1403,3506241),(1429,1504258906229702670),(1438,824256600088977543),(1455,11745239175),(1470,532536),(1527,100617059246230),(1593,100617059180686),(1607,3288653839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082397 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x17a005c0dd17dd 0x3e02684210f12 0x84008c4470032 0xc0058001008e) (w 0x1b42009c00d002e 0x1dc42108105012a 0x8400680170026 0xe4446e40138002)) (q (w 0x6ec0ac80430cae 0x1e8c47887b700ea 0x22d407987a50f5a 0x640cd800f0cda) (w 0x40238021088e 0x4c15980130006 0x4e0458c72801f 0xd4015841b03e5))) (q (q (w 0xc002849f03fa 0xabc43c80470032 0x560068017001e 0x9dc00a800b00a1) (w 0x40108447002e 0x63434c8019001a 0xdca005c003008e 0xe640dd8b2b016a)) (q (w 0x66c009865d0df6 0x8400587690012 0x1424f81fd0002 0x21e402380190006) (w 0x3400b800f055e 0x10c1d782268017 0x127c01080190512 0x4005819b0cda)))) (q (q (q (w 0xe0078003000a 0x2cf400480f904a5 0x5c00c812507e2 0x75a002c047001a) (w 0x108413487dd191e 0x52c026808711e2 0x19431d82bb0032 0xc0028001008a)) (q (w 0xe64071801a8013 0x740dd8b7d071e 0x2407987a511e2 0x4022800d002e) (w 0x141598003000a 0x16c02640098006 0xc0008005008a 0xcc0a1400b8012))) (q (q (w 0x2bdc07281bb0cba 0x1eb438080b70732 0x9b2007c0f30eea 0x14c20d8a8502fe) (w 0x2c07987a5001e 0x14022800d002e 0x2e00480030002 0x2c03382890375)) (q (w 0x2400c800d002e 0x57446b803e8013 0x14022800d002e 0x1c007400b8002) (w 0x1e0008045003a 0x240c1cc86850235 0x2a007c0810e02 0x143db87af000e))))) (q (q (q (w 0x2d7c49881c8800f 0x3c003849f0466 0x643d287b70f5e 0x114023800d002e) (w 0x240008003000a 0x240088046800f 0x14022800701e6 0x1415980010006)) (q (w 0xe6414040078006 0x2e04087011206 0x2c0dd803d04d9 0x11400c87af0512) (w 0xc00280010012 0xa240264009800e 0x11400c800901e6 0x1c00180050002))) (q (w 0x414480548003 0x11a000c0070032 0x9c1678001003e 0x800d002e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R (R Z2193 u47 47) u59 59),Z3524⟩,⟨Z314,Z1370,(R u48 Z2446 48),Z3745⟩,⟨Z548,Z1746,(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨Z817,(R u39 Z1959 39),Z3111,Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1185,(R u48 Z2229 48),Z3579⟩,⟨Z394,Z1413,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3793⟩,⟨Z613,(R u34 Z1801 34),Z2870,Z3923⟩,⟨Z936,(R u48 Z2031 48),(R u63 (R u48 Z3272 48) 63),Z4032⟩⟩,⟨⟨(R Z189 u66 66),(R u84 Z1227 84),(R Z2270 u112 112),Z3633⟩,⟨(R u65 Z443 65),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨Z631,Z1850,Z2922,Z3945⟩,⟨(R u84 (R u82 Z998 82) 84),Z2086,Z3352,Z4057⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1282 u81 81) u90 90),(R u48 Z2330 48),Z3697⟩,⟨Z515,(R u94 Z1644 94),Z2690,Z3864⟩,⟨Z680,(R u34 Z1910 34),(R Z2991 u62 62),(R Z3967 u79 79)⟩,⟨Z1039,(R u34 Z2132 34),Z3460,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4143,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1151 u31 31) u55 55),Z2198,Z3540⟩,⟨(R u39 Z320 39),(R (R Z1390 u95 95) u123 123),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3761⟩,⟨(R Z560 u79 79),(R u39 Z1763 39),(R (R Z2752 u119 119) u125 125),Z3907⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z4013⟩⟩,⟨⟨(R u65 Z128 65),Z1196,(R u48 Z2236 48),Z3593⟩,⟨Z403,Z1427,(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨Z617,(R u34 Z1813 34),(R Z2883 u55 55),Z3929⟩,⟨(R Z941 u20 20),(R (R Z2059 u103 103) u112 112),Z3318,Z4039⟩⟩,⟨⟨(R u1 Z206 1),Z1242,Z2281,Z3641⟩,⟨(R u65 Z452 65),(R u94 Z1479 94),Z2647,Z3837⟩,⟨Z637,(R u39 Z1866 39),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2096,Z3392,Z4062⟩⟩,⟨⟨Z275,(R u18 Z1290 18),(R u48 Z2342 48),Z3719⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),(R Z2694 u114 114),Z3880⟩,⟨(R u94 Z703 94),(R u34 Z1922 34),(R u126 Z3003 126),(R Z3975 u79 79)⟩,⟨Z1048,(R u98 Z2151 98),Z3465,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4153,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1161,Z2205,Z3553⟩,⟨(R (R Z352 u79 79) u103 103),Z1395,(R u48 (R Z2461 u16 16) 48),Z3765⟩,⟨(R Z590 u16 16),Z1780,(R Z2778 u62 62),Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 (R u39 Z2013 39) 48),(R u126 (R u94 Z3221 94) 126),Z4020⟩⟩,⟨⟨Z141,(R u84 Z1213 84),Z2247,Z3613⟩,⟨(R u1 Z417 1),(R u84 Z1437 84),Z2604,Z3809⟩,⟨Z621,(R u98 Z1827 98),Z2901,Z3935⟩,⟨(R u84 Z951 84),Z2065,Z3325,Z4045⟩⟩,⟨⟨(R u1 Z213 1),Z1254,(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨Z471,(R u126 (R u94 Z1536 94) 126),Z2664,Z3847⟩,⟨Z653,Z1886,Z2958,Z3957⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2112 u97 97),Z3422,Z4069⟩⟩,⟨⟨Z300,Z1341,Z2362,Z3725⟩,⟨Z530,(R u34 Z1721 34),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z719,(R u98 Z1937 98),Z3085,(R Z3979 u79 79)⟩,⟨Z1069,(R u98 Z2158 98),Z3491,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2220 u123 123),Z3574⟩,⟨(R Z378 u16 16),Z1401,Z2512,Z3787⟩,⟨Z597,(R (R Z1795 u97 97) u103 103),(R u126 Z2787 126),Z3918⟩,⟨(R u18 Z898 18),(R u48 (R u39 Z2020 39) 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4028⟩⟩,⟨⟨(R u84 Z175 84),Z1217,Z2258,Z3618⟩,⟨(R u1 Z424 1),(R Z1443 u90 90),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z626,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),(R Z3940 u79 79)⟩,⟨Z961,Z2076,Z3335,Z4050⟩⟩,⟨⟨(R u65 Z231 65),Z1273,(R u111 Z2313 111),Z3683⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1628 u30 30) u31 31),Z2679,Z3858⟩,⟨(R Z666 u79 79),(R (R Z1900 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨Z1027,(R u34 Z2119 34),Z3451,Z4075⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1363 u31 31) u59 59),(R u126 Z2375 126),Z3735⟩,⟨Z541,(R u98 Z1735 98),Z2732,Z3896⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1948 98),(R Z3092 u59 59),Z3987⟩,⟨(R u18 Z1077 18),Z2170,Z3503,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R (R Z2195 u47 47) u59 59),Z3536⟩,⟨(R u39 Z315 39),Z1381,(R u48 Z2449 48),Z3756⟩,⟨Z554,(R u39 Z1751 39),(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨Z820,(R u39 Z1962 39),Z3113,Z4007⟩⟩,⟨⟨(R u65 Z125 65),Z1190,(R u48 Z2230 48),Z3582⟩,⟨Z400,(R Z1418 u20 20),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3794⟩,⟨Z614,(R u34 Z1802 34),Z2872,Z3924⟩,⟨Z937,Z2053,(R u63 Z3273 63),Z4034⟩⟩,⟨⟨Z194,Z1228,(R Z2271 u112 112),Z3635⟩,⟨(R u65 Z446 65),(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2643 u119 119),Z3832⟩,⟨Z632,Z1852,(R (R Z2933 u59 59) u61 61),Z3946⟩,⟨(R u84 (R u82 Z999 82) 84),Z2088,Z3353,Z4059⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1283 u81 81) u90 90),(R u48 Z2331 48),Z3703⟩,⟨Z517,(R u94 Z1646 94),(R u84 Z2691 84),Z3866⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1911 34),(R u126 Z2992 126),(R Z3970 u79 79)⟩,⟨Z1043,(R u34 Z2134 34),Z3462,Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R (R Z1153 u31 31) u55 55),Z2200,Z3542⟩,⟨Z329,(R (R Z1392 u95 95) u123 123),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3762⟩,⟨(R Z564 u79 79),(R u39 Z1764 39),Z2753,Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4017⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R u48 Z2240 48),Z3594⟩,⟨Z404,(R u84 Z1428 84),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z618,(R u34 Z1814 34),(R Z2884 u55 55),Z3930⟩,⟨(R u84 Z948 84),(R (R Z2061 u103 103) u112 112),Z3319,Z4040⟩⟩,⟨⟨(R u1 Z207 1),Z1247,Z2283,Z3644⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),Z2652,Z3839⟩,⟨Z638,(R u39 Z1867 39),Z2946,Z3953⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2103,Z3395,Z4063⟩⟩,⟨⟨Z282,(R u18 Z1297 18),(R u48 Z2344 48),Z3721⟩,⟨Z524,(R u34 (R u1 Z1668 1) 34),Z2700,Z3881⟩,⟨(R u94 Z705 94),(R u34 Z1923 34),(R (R Z3015 u90 90) u114 114),(R Z3976 u79 79)⟩,⟨Z1063,(R u98 Z2152 98),Z3467,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1176 u95 95),(R u111 Z2207 111),Z3559⟩,⟨Z353,Z1397,Z2488,Z3773⟩,⟨Z594,Z1782,(R Z2779 u62 62),Z3914⟩,⟨(R u18 Z887 18),(R u48 (R u39 Z2016 39) 48),(R u126 (R u94 Z3222 94) 126),Z4023⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u84 Z1214 84),Z2252,Z3614⟩,⟨(R u1 Z420 1),(R u84 Z1438 84),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨Z622,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3936⟩,⟨(R u84 Z952 84),Z2067,Z3327,Z4046⟩⟩,⟨⟨(R u65 Z221 65),Z1256,(R (R Z2299 u47 47) u61 61),Z3665⟩,⟨Z472,(R u126 (R u94 Z1542 94) 126),(R Z2670 u20 20),Z3848⟩,⟨Z663,Z1887,(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨(R u84 Z1021 84),(R Z2114 u97 97),Z3424,Z4071⟩⟩,⟨⟨Z303,Z1343,(R u126 Z2363 126),Z3726⟩,⟨Z531,(R u34 Z1723 34),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z735,(R u98 Z1938 98),Z3087,Z3981⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2160 98),Z3495,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),Z2223,Z3575⟩,⟨Z380,Z1404,Z2513,Z3789⟩,⟨Z598,(R (R Z1798 u97 97) u103 103),(R u126 Z2793 126),(R Z3919 u79 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u39 Z2021 39),(R u63 Z3269 63),Z4029⟩⟩,⟨⟨(R u84 Z184 84),Z1218,Z2259,Z3619⟩,⟨(R u65 Z434 65),Z1447,Z2623,Z3826⟩,⟨Z627,(R u98 Z1838 98),(R Z2911 u128 128),Z3941⟩,⟨Z962,Z2077,Z3337,Z4051⟩⟩,⟨⟨(R u65 Z232 65),Z1274,(R u111 Z2317 111),Z3684⟩,⟨(R (R Z511 u66 66) u90 90),(R (R (R Z1629 u16 16) u30 30) u31 31),(R u84 Z2680 84),Z3860⟩,⟨(R Z667 u79 79),(R (R Z1901 u97 97) u103 103),Z2965,(R Z3964 u79 79)⟩,⟨Z1032,(R u34 Z2122 34),Z3452,Z4076⟩⟩,⟨⟨Z308,(R (R Z1364 u31 31) u59 59),(R Z2377 u112 112),Z3738⟩,⟨Z542,(R u98 Z1736 98),Z2733,(R Z3897 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1949 98),(R Z3093 u59 59),Z3995⟩,⟨(R u18 Z1082 18),Z2174,Z3505,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R (R Z2196 u47 47) u59 59),Z3538⟩,⟨Z317,(R Z1388 u95 95),(R u48 Z2452 48),Z3758⟩,⟨Z558,(R u39 Z1752 39),(R (R Z2750 u119 119) u125 125),Z3903⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1965 39),(R (R Z3118 u123 123) u128 128),Z4009⟩⟩,⟨⟨(R u65 Z126 65),Z1191,Z2233,Z3589⟩,⟨Z401,(R u84 Z1425 84),(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨Z615,(R u34 Z1810 34),(R Z2880 u55 55),Z3925⟩,⟨(R Z938 u20 20),Z2056,(R u63 (R u48 Z3274 48) 63),Z4035⟩⟩,⟨⟨(R u1 Z195 1),Z1235,(R Z2275 u112 112),Z3637⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z633,(R u39 Z1854 39),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2089,Z3359,Z4060⟩⟩,⟨⟨Z244,(R (R Z1285 u81 81) u90 90),(R u48 Z2333 48),Z3706⟩,⟨Z518,(R (R Z1657 u95 95) u128 128),(R u84 Z2692 84),Z3868⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1916 34),Z2994,(R Z3971 u79 79)⟩,⟨Z1044,(R u98 Z2145 98),Z3463,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4147,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1154 u31 31) u55 55),(R u111 Z2201 111),Z3543⟩,⟨Z332,(R (R Z1393 u95 95) u123 123),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3763⟩,⟨Z565,(R u39 Z1765 39),Z2756,Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3123 u128 128),Z4018⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R u48 Z2241 48),Z3595⟩,⟨Z405,(R u84 Z1429 84),Z2594,Z3806⟩,⟨Z619,Z1824,Z2897,Z3932⟩,⟨(R u84 Z949 84),(R (R Z2062 u103 103) u112 112),Z3321,Z4042⟩⟩,⟨⟨(R u1 Z211 1),Z1248,Z2285,Z3651⟩,⟨Z459,(R u94 Z1529 94),Z2653,Z3841⟩,⟨Z643,(R u39 Z1868 39),Z2947,Z3955⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2106,Z3397,Z4065⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u18 Z1302 18),(R Z2354 u62 62),Z3722⟩,⟨Z525,(R u34 (R u1 Z1669 1) 34),Z2710,Z3882⟩,⟨(R u94 Z709 94),(R u98 Z1932 98),Z3071,(R Z3977 u79 79)⟩,⟨Z1064,(R u98 Z2154 98),Z3488,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),(R u111 Z2209 111),Z3560⟩,⟨(R Z375 u16 16),Z1398,Z2499,Z3774⟩,⟨Z595,Z1792,(R u126 Z2781 126),Z3915⟩,⟨(R u18 Z894 18),(R u39 Z2017 39),(R u126 (R u94 Z3223 94) 126),Z4024⟩⟩,⟨⟨Z172,(R u84 Z1215 84),Z2253,Z3616⟩,⟨(R u1 Z421 1),Z1439,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z624,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3937⟩,⟨(R u84 Z953 84),Z2068,Z3328,Z4047⟩⟩,⟨⟨(R u65 Z226 65),Z1259,(R (R Z2300 u47 47) u61 61),Z3670⟩,⟨Z486,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z2673 u20 20),Z3849⟩,⟨Z664,Z1888,(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨Z1023,(R Z2115 u97 97),Z3437,Z4073⟩⟩,⟨⟨(R u39 Z304 39),Z1344,(R u126 Z2365 126),Z3729⟩,⟨Z534,(R u34 Z1724 34),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1942 98),Z3089,Z3983⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2163 98),Z3496,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u48 Z2224 48),Z3577⟩,⟨Z384,Z1406,Z2525,Z3791⟩,⟨Z600,Z1799,(R (R Z2802 u86 86) u114 114),Z3920⟩,⟨Z917,(R u48 Z2025 48),(R u63 (R u48 Z3270 48) 63),Z4030⟩⟩,⟨⟨Z185,(R u84 Z1225 84),Z2265,Z3620⟩,⟨(R u65 Z440 65),Z1464,Z2636,Z3829⟩,⟨Z628,(R u98 Z1839 98),Z2912,Z3943⟩,⟨Z963,Z2080,Z3339,Z4054⟩⟩,⟨⟨(R u65 Z233 65),Z1277,(R Z2327 u125 125),Z3686⟩,⟨Z512,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2681,Z3861⟩,⟨(R Z668 u79 79),Z1905,Z2969,(R Z3965 u79 79)⟩,⟨Z1037,(R u34 Z2125 34),Z3456,Z4077⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1366 u31 31) u59 59),(R u127 (R u111 Z2420 111) 127),Z3739⟩,⟨Z546,(R u98 Z1739 98),Z2736,Z3898⟩,⟨Z814,(R u98 Z1950 98),(R Z3094 u59 59),Z3997⟩,⟨(R u18 Z1083 18),Z2179,Z3517,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1135,(R u111 Z2197 111),Z3539⟩,⟨(R u39 Z318 39),(R (R Z1389 u95 95) u123 123),(R u48 (R Z2456 u47 47) 48),Z3760⟩,⟨(R Z559 u79 79),Z1754,(R Z2751 u125 125),Z3904⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4011⟩⟩,⟨⟨(R u65 Z127 65),Z1192,(R u48 Z2235 48),Z3591⟩,⟨Z402,Z1426,(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z616,(R u34 Z1811 34),(R Z2881 u55 55),Z3926⟩,⟨(R Z940 u20 20),(R (R Z2058 u103 103) u112 112),Z3317,Z4036⟩⟩,⟨⟨(R u1 Z205 1),Z1236,Z2276,Z3639⟩,⟨(R u65 Z449 65),(R u94 Z1478 94),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z634,(R u39 Z1855 39),(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2093,Z3375,Z4061⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1286 u81 81) u90 90),Z2338,Z3716⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),(R u84 Z2693 84),Z3875⟩,⟨(R u94 Z700 94),(R u34 Z1917 34),(R u126 Z2997 126),(R Z3973 u79 79)⟩,⟨Z1046,(R u98 Z2148 98),Z3464,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1155 u31 31) u55 55),(R u111 Z2203 111),Z3545⟩,⟨(R (R Z348 u79 79) u103 103),Z1394,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3764⟩,⟨Z575,Z1770,Z2757,Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R u126 Z3220 126),Z4019⟩⟩,⟨⟨Z139,(R Z1205 u20 20),(R u48 Z2242 48),Z3596⟩,⟨Z406,Z1430,Z2597,Z3808⟩,⟨Z620,(R u98 Z1826 98),Z2898,Z3934⟩,⟨(R u84 Z950 84),Z2064,Z3323,Z4044⟩⟩,⟨⟨(R u1 Z212 1),Z1251,Z2294,Z3654⟩,⟨Z460,(R u126 (R u94 Z1530 94) 126),Z2655,Z3843⟩,⟨Z651,Z1877,Z2948,Z3956⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2109,Z3399,Z4068⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u18 Z1303 18),(R u126 Z2361 126),Z3724⟩,⟨Z529,(R u34 Z1720 34),Z2719,Z3883⟩,⟨(R u94 Z711 94),(R u98 Z1936 98),Z3084,(R Z3978 u79 79)⟩,⟨Z1065,(R u98 Z2157 98),Z3489,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4158,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1179 u95 95) u119 119),(R u111 Z2214 111),Z3572⟩,⟨(R Z377 u16 16),Z1400,Z2511,Z3784⟩,⟨Z596,(R (R Z1794 u97 97) u103 103),Z2782,Z3916⟩,⟨(R u18 Z896 18),(R u48 (R u39 Z2019 39) 48),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4026⟩⟩,⟨⟨(R u84 Z173 84),Z1216,Z2257,Z3617⟩,⟨(R u1 Z423 1),(R u84 Z1440 84),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z625,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3938⟩,⟨Z960,Z2070,Z3333,Z4048⟩⟩,⟨⟨(R u65 Z227 65),Z1260,(R (R Z2302 u47 47) u61 61),Z3680⟩,⟨Z498,Z1606,Z2678,Z3854⟩,⟨(R Z665 u79 79),Z1898,(R (R Z2961 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z1025,Z2117,Z3445,Z4074⟩⟩,⟨⟨Z305,Z1349,(R u126 Z2374 126),Z3733⟩,⟨Z536,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1943 98),Z3091,Z3985⟩,⟨(R (R Z1074 u81 81) u86 86),Z2166,Z3500,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,(R u48 Z2228 48),Z3578⟩,⟨Z388,Z1407,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3792⟩,⟨Z612,(R u34 Z1800 34),Z2859,Z3922⟩,⟨Z935,(R u48 Z2028 48),(R u63 Z3271 63),Z4031⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1226 84),Z2269,Z3632⟩,⟨(R u65 Z441 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨Z630,(R u98 Z1840 98),Z2920,Z3944⟩,⟨(R u84 (R u82 Z997 82) 84),Z2083,Z3341,Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2329,Z3688⟩,⟨Z513,(R (R Z1631 u16 16) u31 31),(R u84 Z2682 84),Z3862⟩,⟨Z671,(R u34 Z1906 34),(R Z2990 u62 62),(R Z3966 u79 79)⟩,⟨Z1038,(R u34 Z2128 34),Z3458,Z4081⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1367 u31 31) u59 59),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3741⟩,⟨Z547,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,Z3900⟩,⟨Z815,Z1955,(R Z3096 u59 59),Z4001⟩,⟨(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),Z3521,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
