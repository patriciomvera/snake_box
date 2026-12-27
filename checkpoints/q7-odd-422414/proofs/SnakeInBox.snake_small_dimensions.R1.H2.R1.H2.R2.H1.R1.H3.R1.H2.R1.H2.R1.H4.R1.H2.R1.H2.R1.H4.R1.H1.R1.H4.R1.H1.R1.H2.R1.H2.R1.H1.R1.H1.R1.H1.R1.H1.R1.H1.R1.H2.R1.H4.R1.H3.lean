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
private def s2568089 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 50033618214931) (lf 3244315)) (node (lf 2080497675) (lf 8929061901273753084066) (lf 1117012018962530504) (lf 3440975)) (node (lf 1253401) (lf 172627285393450) (lf 15638257891) (lf 3359103)) (node (lf 1368227) (lf 13490512009) (lf 134706483716275) (lf 1875998))) (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 26941189349391) (lf 1089988771796639890) (lf 3260711)) (node (lf 7674638256168252833928) (lf 31339772796951) (lf 120410617757850) (lf 3490139)) (node (lf 32437673631771) (lf 12953428125) (lf 136904835915977) (lf 128652524994576)) (node (lf 1368103) (lf 129207314784459) (lf 16443662517) (lf 14362632278))) (node (node (node (lf 900812294652502150) (lf 16107913306) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 1761367) (lf 3359031)) (node (lf 7748434236364146507923) (lf 35737953558581) (lf 6241853521) (lf 3457383)) (node (lf 120407060603019) (lf 827477) (lf 15772442827) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 136904835801273) (lf 105564793733166))) (node (node (node (lf 9887797121270329483274) (lf 136354877866086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225475784723) (lf 5973401673) (lf 3473729)) (node (lf 47832446984211) (lf 106115288719513) (lf 827491) (lf 3285391)) (node (lf 8117288054694580748428) (lf 98531217821732469624815622) (lf 1925351) (lf 15369207836)) (node (lf 15637881001) (lf 1712209) (lf 3162371) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 119859653066816) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 102158438002440724053245970) (lf 3359007)) (node (lf 3154239495) (lf 3825639475) (lf 51133398278219) (lf 3162451)) (node (lf 119307280507017) (lf 12550824107) (lf 15638257831) (lf 3473791)) (node (lf 434221) (lf 15638143177) (lf 134156727763122) (lf 16241279006))) (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 6241820755) (lf 3359023)) (node (lf 5570224147) (lf 1396146674501730326) (lf 6241869853) (lf 3293533)) (node (lf 50031738724379) (lf 1417373) (lf 132506789159081) (lf 85772107743256)) (node (lf 56628540203047) (lf 128657491853515) (lf 2039929) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 1540279456911474710) (lf 3506487)) (node (lf 86321931657363) (lf 66524816023607) (lf 193522637176920) (lf 3309929)) (node (lf 837755303000948874) (lf 1876169) (lf 59930564993069) (lf 136349643374616)) (node (lf 2751782921) (lf 15906513101) (lf 1121530463204868280) (lf 11677769774))) (node (node (node (lf 112711552835723) (lf 16242311282) (lf 112711552835723) (lf 112711552835723)) (lf 63225878437907) (lf 8120901717) (lf 3178821)) (node (lf 47832446984199) (lf 136901614297241) (lf 1876195) (lf 3473779)) (node (lf 157232243326990) (lf 117661167575174) (lf 16175177961) (lf 133051376877596)) (node (lf 32438747504683) (lf 5436448785) (lf 3260675) (lf 16107618358)))) (node (node (node (node (lf 1105927) (lf 128655746220096) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 133605361361107) (lf 3490079)) (node (lf 95667109314694) (lf 12416622771) (lf 1558296054712582170) (lf 3424599)) (node (lf 6789122479188201341064) (lf 12953542837) (lf 15503777959) (lf 9663922192)) (node (lf 1482915) (lf 1663051) (lf 66528306159701) (lf 12214255651))) (node (node (node (lf 84122371432583) (lf 128657222615126) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622125) (lf 14564368595) (lf 3506479)) (node (lf 12013707411) (lf 100617327796375) (lf 14832853205) (lf 3440993)) (node (lf 50029859659787) (lf 175930450911288) (lf 1925227) (lf 95667712540696)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 66527500640313) (lf 1966115))) (node (node (node (lf 10403029131) (lf 1966309) (lf 10403029131) (lf 10403029131)) (lf 132504104607889) (lf 119311441649815) (lf 3391803)) (node (lf 1237015) (lf 35737953443865) (lf 63229100089443) (lf 3441003)) (node (lf 981886983751221386) (lf 125358554317000) (lf 15906726061) (lf 95667980976156)) (node (lf 7046897705) (lf 5436432455) (lf 2007277) (lf 16107552814))) (node (node (lf 918828892453707914) (lf 102816619602099) (lf 8120901657) (lf 3293509)) (node (lf 118207768879251) (lf 106115288604825) (lf 1892455) (lf 3342709)) (node (lf 106113677893777) (lf 5973286983) (lf 132507057856721) (lf 11677319198)) (node (lf 58827831894059) (lf 131955422757064) (lf 3449251) (lf 12482797626)))) (node (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (lf 1417357) (lf 133605092909203) (lf 3260709)) (node (lf 7674566190327676371080) (lf 1515701) (lf 120960977617098) (lf 3359067)) (node (lf 7969822190145161560200) (lf 1532077) (lf 66527500754985) (lf 105562780467216)) (node (lf 1482925) (lf 6107521035) (lf 13724918087123332661300) (lf 12885426211))) (node (node (node (lf 110512261177481) (lf 14630559834) (lf 110512261177481) (lf 110512261177481)) (lf 11215908654132547092496) (lf 16443449557) (lf 3162419)) (node (lf 14161207443) (lf 828762948696850582) (lf 14832853149) (lf 3162467)) (node (lf 85232590957988797898440714) (lf 581699) (lf 1630361895557480490) (lf 10201096216)) (node (lf 127005875314855) (lf 7315529805) (lf 13872528070709319761976) (lf 16643981347))) (node (node (node (lf 11476885643) (lf 16644874360) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 118761685827734) (lf 3522875)) (node (lf 47830836387863) (lf 106115288719541) (lf 1053968771944571042) (lf 3178861)) (node (lf 1279072873654419468) (lf 6912925767) (lf 8855504637150434525356) (lf 10469531676)) (node (lf 15637749927) (lf 183623811153990) (lf 3129472) (lf 105565330604086))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 119311441666201) (lf 3244363)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 1612345848116297798) (lf 3449251)) (node (lf 319523) (lf 99135754527527676485877768) (lf 1666395641519816786) (lf 548894)) (node (lf 90068884532266470469812234) (lf 63227757764691) (lf 3383707) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 63227757748243) (lf 3375389)) (node (lf 3154239499) (lf 8929043885775664726162) (lf 977398781112287384) (lf 3457359)) (node (lf 101715631349911) (lf 172627285393434) (lf 128108608643271) (lf 3383707)) (node (lf 1400995) (lf 14564335817) (lf 134706483585203) (lf 15435874334))) (node (node (node (lf 13355786375) (lf 1966147) (lf 13355786375) (lf 13355786375)) (lf 26941189316623) (lf 1089990970819895442) (lf 3309863)) (node (lf 1204243) (lf 31339772698647) (lf 1810525) (lf 3539291)) (node (lf 50029859676187) (lf 1581229) (lf 136904835915945) (lf 16107307024)) (node (lf 30239724216359) (lf 120410282221707) (lf 16712114389) (lf 14630469667))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 48934106587159) (lf 3408183)) (node (lf 15944596496403) (lf 66524279136309) (lf 8657805393) (lf 3539303)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 15772442795) (lf 128653061865496)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 136905574121688) (lf 11677491246))) (node (node (node (lf 86321394720907) (lf 16108044394) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 8120901719) (lf 3506497)) (node (lf 30238650327047) (lf 136902151184567) (lf 860261) (lf 3482023)) (node (lf 17044242358287) (lf 127008023060679) (lf 1925295) (lf 126454307012636)) (node (lf 15637749897) (lf 663629) (lf 3187075) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 12885729344) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 102158438020455122562727954) (lf 3408159)) (node (lf 3154370575) (lf 7852171315) (lf 51133398278171) (lf 3277139)) (node (lf 119307817394325) (lf 12550824091) (lf 128108608413863) (lf 3506559)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1099011914909499570) (lf 16643981342))) (node (node (node (lf 11208417415) (lf 14362124374) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 7852433491) (lf 3408175)) (node (lf 3422773267) (lf 1396146124410372118) (lf 6241820701) (lf 3342685)) (node (lf 32437673615379) (lf 864793395117523100) (lf 136904835670185) (lf 10200793112)) (node (lf 56628003266567) (lf 119860459298954) (lf 66528306077785) (lf 15436374118))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 106114751733905) (lf 1540279456911376406) (lf 3522871)) (node (lf 99516339658901) (lf 66524279136281) (lf 193522637176912) (lf 3342697)) (node (lf 981870491076804746) (lf 1745101) (lf 1639370194458083372) (lf 10469228572)) (node (lf 7046766631) (lf 15906611405) (lf 136904768684216) (lf 15369355310))) (node (node (node (lf 95118293082253) (lf 16644964472) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 5973385241) (lf 3195205)) (node (lf 84023517438318590189256710) (lf 106115288703129) (lf 1908965) (lf 3539315)) (node (lf 1288046537603203086) (lf 126457260597382) (lf 16175177937) (lf 136349911810076)) (node (lf 58827026571307) (lf 5436416017) (lf 3293443) (lf 133053121708086)))) (node (node (node (node (lf 1006706695) (lf 16107700288) (lf 1006706695) (lf 1006706695)) (lf 1417387) (lf 120410819158163) (lf 3522847)) (node (lf 1187857) (lf 1482931) (lf 1558295504352788506) (lf 3473751)) (node (lf 7969822190145161576596) (lf 12953542829) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 1417385) (lf 6107537483) (lf 66528306159669) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 16107880534) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622121) (lf 14832804051) (lf 3522863)) (node (lf 14161191059) (lf 828762948696850582) (lf 121510733455517) (lf 3490145)) (node (lf 50031738740763) (lf 175930450911280) (lf 58830516477995) (lf 100065759117336)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 13872528070710125199448) (lf 1966243))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 7084346957107568115856) (lf 118211661586583) (lf 3440955)) (node (lf 17044108140563) (lf 66524816023593) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 1286173) (lf 1630279) (lf 16175177933) (lf 100066027552796)) (node (lf 11879653543) (lf 5436432399) (lf 2007261) (lf 133052584837166))) (node (node (lf 1171471) (lf 133602945179827) (lf 136903762043093) (lf 3342661)) (node (lf 100615582834823) (lf 136902151184553) (lf 57731273482311) (lf 3252619)) (node (lf 106113677861009) (lf 7047028807) (lf 1085497268139327664) (lf 12214255646)) (node (lf 58827026554891) (lf 114912656949392) (lf 3482023) (lf 117660227125306)))) (node (node (node (node (lf 2617434119) (lf 14630469699) (lf 2617434119) (lf 2617434119)) (lf 1941677) (lf 133605361344659) (lf 3309861)) (node (lf 7674638247921714299016) (lf 2007221) (lf 120960977617050) (lf 3391835)) (node (lf 1269787) (lf 1532061) (lf 13282128667113555558440) (lf 117657408552976)) (node (lf 1876141) (lf 7181262859) (lf 16712114419) (lf 12886237248))) (node (node (node (lf 110512261243017) (lf 15369715802) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526737) (lf 16443482325) (lf 3277107)) (node (lf 12013756563) (lf 101167352037526) (lf 14832803997) (lf 3342691)) (node (lf 102814874558611) (lf 614467) (lf 15906726115) (lf 117657945423896)) (node (lf 100617059360903) (lf 5436448781) (lf 136905641238745) (lf 16644333688))) (node (node (node (lf 13624369291) (lf 128658296356966) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 118211594469526) (lf 3350935)) (node (lf 47832447000599) (lf 101717107974297) (lf 1089997568963535010) (lf 3244397)) (node (lf 10805813403) (lf 5839052807) (lf 1974507) (lf 117658213859356)) (node (lf 12416589993) (lf 183623811153934) (lf 1056889) (lf 12214362166))) (node (node (lf 2080514063) (lf 133602945163411) (lf 136903762043033) (lf 3342667)) (node (lf 118209782145159) (lf 9150449853405299277976) (lf 1612345848116297766) (lf 3187075)) (node (lf 352291) (lf 14027399367) (lf 1666395641519816754) (lf 14362001438)) (node (lf 102816082665643) (lf 63228026200147) (lf 3178765) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 63228026183699) (lf 3391773)) (node (lf 25840603750407) (lf 8929061900174174208146) (lf 1117012018828214424) (lf 3490127)) (node (lf 119307817394327) (lf 172627285327898) (lf 128108608643239) (lf 3408255)) (node (lf 1466531) (lf 15638077641) (lf 134156727894226) (lf 15704342558))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 1744981) (lf 3162411)) (node (lf 1812127763) (lf 1396146674501828646) (lf 6241869909) (lf 3178845)) (node (lf 50029725442067) (lf 1581213) (lf 136905372803273) (lf 133050571571216)) (node (lf 56628003282983) (lf 129206375243915) (lf 16712114357) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 48934106488855) (lf 3424567)) (node (lf 46731190542357) (lf 35737953558569) (lf 1585337443753328720) (lf 3178857)) (node (lf 120409073868947) (lf 1679561) (lf 1062978719843958954) (lf 16107372568)) (node (lf 1384489) (lf 13758980237) (lf 136905574121656) (lf 117659421818926))) (node (node (node (lf 95117487743115) (lf 133056611369066) (lf 95117487743115) (lf 95117487743115)) (lf 63225878470707) (lf 5973401625) (lf 3522881)) (node (lf 47830836371463) (lf 101717107875993) (lf 893029) (lf 3391859)) (node (lf 157232243359766) (lf 118210990497927) (lf 1892527) (lf 128653330300956)) (node (lf 8560118009301034123400) (lf 663625) (lf 3195139) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 15369502784) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 120410953392339) (lf 3440927)) (node (lf 95667176464522) (lf 3825639445) (lf 1558296054712647754) (lf 3342675)) (node (lf 119307280490633) (lf 12550758555) (lf 15504007367) (lf 3539327)) (node (lf 1384611) (lf 15638012041) (lf 133605831098546) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 15369683030) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 5973385237) (lf 3440943)) (node (lf 5570256915) (lf 101717107957911) (lf 6241755165) (lf 3318163)) (node (lf 50029859659795) (lf 1581121) (lf 8855486620552901755048) (lf 10200834072)) (node (lf 56628540137479) (lf 128656552321162) (lf 66528306077753) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 132504104607913) (lf 1540278906820018198) (lf 3211577)) (node (lf 117108525703317) (lf 35737953542169) (lf 193522637144144) (lf 3359083)) (node (lf 981886983818403986) (lf 1876173) (lf 16175177963) (lf 10469269532)) (node (lf 3825606697) (lf 14832738445) (lf 1121530463204868280) (lf 126455514972206))) (node (node (node (lf 112710479126669) (lf 136355683172466) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 8120901705) (lf 3227973)) (node (lf 84023517546404981246148614) (lf 136902151184565) (lf 1941733) (lf 3277173)) (node (lf 88521223381137) (lf 1646665) (lf 16175145137) (lf 286750)) (node (lf 58827831877675) (lf 132505178579089) (lf 3326211) (lf 136351656640566)))) (node (node (node (node (lf 1543626759) (lf 133053792796736) (lf 1543626759) (lf 1543626759)) (lf 1450157) (lf 133605361377491) (lf 3178789)) (node (lf 44533509398543) (lf 12148170901) (lf 121510733439179) (lf 3490135)) (node (lf 7969822186296669536392) (lf 1581243) (lf 1908841) (lf 100065222246416)) (node (lf 1482921) (lf 7181279307) (lf 66528305913909) (lf 12482723875))) (node (node (node (lf 92919001391241) (lf 133055269191766) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 16443416787) (lf 3178801)) (node (lf 10403111059) (lf 101167352135846) (lf 14832853197) (lf 3514795)) (node (lf 50031738707987) (lf 1441222253865271344) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 100617059377319) (lf 7315497035) (lf 13872528070710125199416) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 16242221170) (lf 10403045515) (lf 10403045515)) (lf 8855301943827497320616) (lf 118761685926086) (lf 3473723)) (node (lf 17044108140551) (lf 66524816023577) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 1279072873654468628) (lf 6912811079) (lf 16175177901) (lf 102265050841116)) (node (lf 12416524455) (lf 5436399631) (lf 1941725) (lf 136351119769646))) (node (node (lf 17043571204103) (lf 133603213615283) (lf 119311441764505) (lf 3211591)) (node (lf 118207768879239) (lf 136902151184537) (lf 57731273482279) (lf 3375481)) (node (lf 88521156264080) (lf 5973352521) (lf 1990771) (lf 12482723870)) (node (lf 58827831861259) (lf 1728595) (lf 3514795) (lf 119859250413626)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 1089990970954121427) (lf 3326245)) (node (lf 7674638256168252850316) (lf 1499191) (lf 120960977551514) (lf 3440987)) (node (lf 17044376608787) (lf 12953493661) (lf 13282196222757233557544) (lf 119856431841296)) (node (lf 1876149) (lf 58829979607051) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 900803498022609030) (lf 126458467762266) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030849709) (lf 16443416725) (lf 3309875)) (node (lf 14161240211) (lf 100617260679318) (lf 14832738461) (lf 3359079)) (node (lf 120407060603027) (lf 680003) (lf 15906726091) (lf 119856968712216)) (node (lf 127005875364007) (lf 7315628109) (lf 136905641238713) (lf 100067235512366))) (node (node (node (lf 13624500363) (lf 16108011622) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 1777753) (lf 3375425)) (node (lf 30238650327059) (lf 136901614297269) (lf 1089999767986790562) (lf 3309933)) (node (lf 10537361557) (lf 6912794631) (lf 1974503) (lf 119857237147676)) (node (lf 15637815465) (lf 183623811121166) (lf 8658034753) (lf 117659958689846))) (node (node (lf 3154255887) (lf 133603213598867) (lf 136903762026649) (lf 3359055)) (node (lf 819738705199775878) (lf 1531963) (lf 1612345848116068390) (lf 3219847)) (node (lf 417827) (lf 14564270279) (lf 1666395641519685682) (lf 14630469662)) (node (lf 129205167038635) (lf 63227623530515) (lf 3162391) (lf 128655343566906))))) (node (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 3490077)) (node (lf 2080497671) (lf 1482805) (lf 1794139) (lf 3539279)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 15638257863) (lf 3441023)) (node (lf 1859747) (lf 14027399305) (lf 134156727894194) (lf 1966110))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 5973385299) (lf 3309867)) (node (lf 3422740499) (lf 1396146674501828630) (lf 6241869901) (lf 3244381)) (node (lf 32437539397643) (lf 1482909) (lf 136905372803241) (lf 136349106503696)) (node (lf 56628540153895) (lf 129207314768011) (lf 9150688575524852891828) (lf 1335397))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 132504104607917) (lf 1540279456911474758) (lf 3473719)) (node (lf 46732801187861) (lf 35737953558553) (lf 193520221225040) (lf 3211625)) (node (lf 120409073868939) (lf 1745097) (lf 1941613) (lf 133051108442136)) (node (lf 3825541159) (lf 14832771277) (lf 136905573990584) (lf 119858445107246))) (node (node (node (lf 112709673787531) (lf 136355146301546) (lf 112709673787531) (lf 112709673787531)) (lf 63225610002451) (lf 66526426882073) (lf 3547567)) (node (lf 47832447049751) (lf 136901614297257) (lf 958565) (lf 3424627)) (node (lf 157232243359758) (lf 127008023044231) (lf 131957100691630) (lf 16107405340)) (node (lf 1400875) (lf 663569) (lf 3227907) (lf 128655075131446)))) (node (node (node (node (lf 89070240874630) (lf 126456722931776) (lf 89070240874630) (lf 89070240874630)) (lf 3288702989) (lf 133605092925651) (lf 3473695)) (node (lf 95667176464518) (lf 7852204085) (lf 1558296054712647706) (lf 3359063)) (node (lf 119307817394313) (lf 102816283967642) (lf 15504007335) (lf 85771570872336)) (node (lf 1417379) (lf 8560262142083443769480) (lf 2007157) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 7852499029) (lf 3457327)) (node (lf 5570453523) (lf 101717107859607) (lf 12839352759550854397980) (lf 3375457)) (node (lf 32437673615371) (lf 1441222253865271344) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 66528305946681) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 1966181) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 119311441748119) (lf 3359035)) (node (lf 954862087519248530) (lf 66524816023605) (lf 1859683) (lf 3391851)) (node (lf 981886983818403978) (lf 1876181) (lf 15906726093) (lf 10940022812)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 16443613405) (lf 128654538260526))) (node (node (lf 112711552868493) (lf 92487031319405306755432466) (lf 5973286937) (lf 3260741)) (node (lf 100615582834835) (lf 136901614280857) (lf 2007269) (lf 3309941)) (node (lf 106113677893785) (lf 5436416071) (lf 16174948529) (lf 1335326)) (node (lf 32438747488267) (lf 132505178546321) (lf 3350935) (lf 105565599039546)))) (node (node (node (node (lf 2617368583) (lf 136352327729216) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 120410953375891) (lf 3195173)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 121510733439131) (lf 3539287)) (node (lf 7969822190145161576584) (lf 1532085) (lf 66527500755017) (lf 102264245534736)) (node (lf 1876137) (lf 7181393995) (lf 13724904574675183108148) (lf 12483584058))) (node (node (node (lf 110511187435657) (lf 136353804124246) (lf 110511187435657) (lf 110511187435657)) (lf 11215841098488869093392) (lf 14832836821) (lf 3211569)) (node (lf 12013723795) (lf 101167352135830) (lf 121510733389981) (lf 3539297)) (node (lf 50031738707979) (lf 106115221553312) (lf 1630362445917470762) (lf 105563317338136)) (node (lf 100616656707719) (lf 6241787981) (lf 13872528070710125068344) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 16643981413) (lf 13624270987) (lf 13624270987)) (lf 8855234388183685070992) (lf 118761685926038) (lf 3506491)) (node (lf 30238650343447) (lf 94300641405253634983526424) (lf 133606435250403) (lf 3539307)) (node (lf 1279072873654468620) (lf 56630687899719) (lf 132507057627309) (lf 105563585773596)) (node (lf 11342766217) (lf 5033746447) (lf 16376496348) (lf 102266795671606))) (node (node (lf 1140973575) (lf 102816619585683) (lf 136903762043081) (lf 3424585)) (node (lf 118209782161559) (lf 136901614182553) (lf 56631493189671) (lf 3424633)) (node (lf 105563922071704) (lf 7047094345) (lf 64329148555315) (lf 12885426206)) (node (lf 90067113590792198824411146) (lf 50033618231379) (lf 3547567) (lf 12483076154)))) (node (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 26941189349415) (lf 981902380739747986) (lf 3211559)) (node (lf 7674638256168252850312) (lf 31339772796967) (lf 990912328639266970) (lf 3473755)) (node (lf 17044376608779) (lf 1581237) (lf 136905372803303) (lf 126453501706256)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 16443662549) (lf 14362001443))) (node (node (node (lf 900812294115631238) (lf 128657491050586) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783081) (lf 9003002018649834406036) (lf 3326259)) (node (lf 14161436819) (lf 1515577) (lf 995415378645057692) (lf 3424615)) (node (lf 102814874558603) (lf 811075) (lf 130307900137643) (lf 10201374744)) (node (lf 127005875298439) (lf 14027432139) (lf 136905641107641) (lf 102266258800686))) (node (node (node (lf 7453250302387237781643) (lf 133056342933606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 5973401685) (lf 3440961)) (node (lf 47830836371475) (lf 106115288719529) (lf 1876069) (lf 3342701)) (node (lf 14832345237) (lf 56630687883271) (lf 1974447) (lf 10469810204)) (node (lf 12416524425) (lf 183623408467982) (lf 1056833) (lf 119858981978166))) (node (node (lf 25840603750411) (lf 6863008549520194945170) (lf 136903761928345) (lf 3408207)) (node (lf 963853893275631750) (lf 32439015923739) (lf 1612345298024710182) (lf 3416479)) (node (lf 811043) (lf 15638012103) (lf 1666395090623021106) (lf 827422)) (node (lf 102816082649227) (lf 63228026216531) (lf 3211543) (lf 16107651130))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea437c41508a9 0xd42438c17902fe 0x1c0c35e48738706 0x182638186088d7b) (w 0x1d0243ac1650cba 0x1c0c32e487788e2 0x21ac238874490f3 0x21f6099816490f7)) (q (w 0x21fe422878b1006 0x1832332c5f70cc9 0x2182440c6bf0df2 0x1be437b487790ee) (w 0xd42442c65f1107 0x1c0c314488788f2 0x1bdc37c86b08c53 0x1bde30486ae8d63))) (q (q (w 0x1c042ec488982d2 0x1c0c38045f98bf2 0x22362ec86af1117 0x1c0c327488f899a) (w 0x19c4356861a8c9f 0x224e1a188918316 0x13fc44ac5f30d81 0x222e44586f4912f)) (q (w 0xafc15b48998bb2 0x227620a84989137 0x133244fc3bf10e5 0x17dc30948a18d5e) (w 0x1c3409981671147 0x6a411248a58bb2 0x3cc0dd82ba914f 0x210425487669153)))) (q (q (q (w 0x22b638585d89157 0x22be2ec85f70e19 0x1b8c30746138c26 0x68415e48b18c5e) (w 0x3d422c48b389fe 0x22de0998166916b 0x22e642e81b90fd1 0x3a45dc1f1044d)) (q (w 0x18e245ec18504fa 0x9b430a86398df6 0xb2415248bf8316 0x8601080409183) (w 0x230e1bd838308b1 0x231601783630385 0x9fa463c8b102cd 0x11ec2e548c98522))) (q (q (w 0x23362cd85889197 0x3a467c5250b85 0xb9408848d18f42 0x2356192877691a7) (w 0x198c359c6b50d65 0x1a0e371868291af 0x93419b48d98e12 0x23762ef877691b7)) (q (w 0x1a1246fc5df0e6d 0x238631886858d6a 0x132a2f8c5f10c89 0x1c0c34c46458dee) (w 0x195a471c6af0d33 0x1bfc32848e58bea 0x1a82474c60b11cf 0x177c3f748e591ca))))) (q (q (q (q (w 0x23b62ef880891d7 0x3a3d2c7a5001d 0x1e5c007479b8f36 0x1c1e38385d88f2f) (w 0x221a457c8af0c95 0x235c199488788ea 0x17ce2f9862e91df 0x532330c6610452)) (q (w 0x19020a6c14f0012 0x22142db414f8e06 0x23c612c83028c83 0xaa4479c5f50c91) (w 0x13bc2eb48f58c22 0x1be434848f789da 0x23e6225860d0d23 0x1832347c7030d1d))) (q (q (w 0x23cc15548fb8be2 0x1e4c00748f38c22 0x23f637187088f27 0x8a4317c5d90c5e) (w 0x18ce2fb863291ff 0x20da480c6910d01 0x240e40387dd0592 0xd42482c1bd0579)) (q (w 0x118c3f64907896a 0x17d430849098fba 0x242e23d85c68beb 0x62c32686fd0c2d) (w 0x243617482b68c9b 0x1e8641687a1033d 0x1872487c6690685 0x22422f7c18b0bde)))) (q (q (q (w 0x171a146c343051a 0x13bc2c3461d8b36 0x115a488c4e91123 0x61415e4913882e) (w 0x166c2c349158302 0x19863308332922f 0x1abc33ec7030cf9 0x246e37f869a9233)) (q (w 0x183a48ec59b0b85 0x24861ee891f8d06 0x205a491c5db0f15 0x1fb2492c5df0bb6) (w 0x23e40b449278bb6 0x1a0637c868091f3 0x24a642f83ff1079 0x176419988790e01))) (q (q (w 0x215c32682d68e03 0x19363c7800e85af 0x1e123c7c915001d 0x24563c4887989a2) (w 0x582067c295019d 0x176c4304295896e 0x13a427785849257 0x8a44588168925b)) (q (w 0x70e0c081c2925f 0x1fec3c181210ec5 0x1c2e35a870a9263 0x184c0b446118c22) (w 0x24d62ed886a9267 0x24de27584ef0b89 0x24e60778277056d 0x24ee3e284630fa9)))))) (q (q (q (q (q (w 0x1b9a366c7030d99 0xf041d647038df2 0x94a49ec49b0942 0x1bec2f0425383b6) (w 0x62c0008615127f 0x250e0f581f31283 0x16da4a2c5910b6d 0x1bfc372494788e2)) (q (w 0x252e0f8822a9293 0x253643382c91021 0x17862f185e10001 0x19442f1c6ff0c55) (w 0xb1c16487488ca3 0x200c0f887d4929f 0x1ef416487c092a3 0x17de2fb865892a7))) (q (q (w 0x13fa32cc2cb128d 0x13a426d49478352 0x163c2eb44db830e 0x255e2a685d692ab) (w 0x1264483c4b1120d 0x178e2f186e492b3 0x1b962bc854712a9 0x1b4a4aac1450935)) (q (w 0xa6c2eb495b8dc6 0x175c14d85a692bb 0x2586132830292bf 0x190c367c6ff0d9d) (w 0x259621a842092c7 0x1b9e37386f90da1 0xc024b3c5790a6a 0x6a415249698bee)))) (q (q (q (w 0x1a2637d868892d7 0x8d4391496d8cd2 0x25c6165881692df 0x1afa4b9c4150941) (w 0xbc22d49758df2 0x10dc1a849778056 0x10e41c5835092f3 0x25f610a832a92f7)) (q (w 0x20424bfc2590579 0x14d24c0c80f09a2 0x163c2e146e58dca 0x14542e549838a2a) (w 0x171c0f0852c930b 0x7540e149878b86 0xaf44c5c2b71313 0x3a4c7c0bb131b))) (q (q (w 0x24fc334472f8e5e 0x9fa334c3430002 0x158c26c493f8526 0x63400749918aca) (w 0x264e2678586831b 0xc3a4cac2790579 0x85419b499784f2 0x266e11785729333)) (q (w 0xc0a4cec4390bad 0x4a43ad499f8bee 0x14ac2e149a19052 0x136627484d89347) (w 0xe60cb803906a1 0x13221b4c37d06d1 0xe8424e49a591de 0x221c45a49a7896a))))) (q (q (q (q (w 0x26a621d8584916b 0x26ae2e181e10b8d 0x26b622d837d08ad 0x26be1e383cd0135) (w 0x26c60b286f70991 0x26ce24c811b0946 0x26d625083c10935 0x16324dbc0d902c9)) (q (w 0x1bfc30549b984f2 0x176444585b69377 0x26f644684c89117 0x1764246891b0e09) (w 0xe4c1cc8668937f 0xe6647483048727 0x126c24c805b0759 0xa9c47d81689383))) (q (q (w 0xa5c2c185a691f7 0x177432083309387 0x14e417f857e8c83 0x8c1c08040938b) (w 0x1a6e4dd869a8703 0xfde20083f70cd1 0x26ee1cb81230921 0x1b4e36986e30d3d)) (q (w 0xf9c0b386f70999 0x4840b246e380f6 0x27400f8040938f 0x238c264401f8142) (w 0x18440b349c9891e 0x272e04586118bb2 0xa9a4e6c2790b0d 0x184c0b248af915e)))) (q (q (q (w 0x274625489bc939f 0x1332101c203132d 0x74c0e149d387ca 0x1764385869493ab) (w 0xd644ebc44b0e17 0x276e309887c93b3 0x1d42382c7050bb1 0x277e25489dd8636)) (q (w 0x27860db82e50575 0x1cc2339c6730685 0x23f436049e38226 0x3dc39846c18bb2) (w 0x1a5635a869491fb 0x1c324f2c0e713ad 0x176418389e78bee 0x192e333864a93d3))) (q (q (w 0x199e22a802d08ad 0x11520f0c1e1066d 0x11744f5c66706d6 0xadc01581c293db) (w 0x4cc4f449ef856a 0x27ce174873093e3 0xad24fac0e702c9 0x27cc3de49f785be)) (q (w 0x19b6336834293e7 0xaea4fcc51f0b85 0x166c2c249fb85c6 0x27fe2cd85d693fb) (w 0x26f2500c133060d 0x28162518a0388ba 0x1242503c1d90a59 0x19c41a14a098266))))))) (q (q (q (q (q (q (w 0x282e25185d68ce3 0x13e427f81cb0a39 0x115c0788730941b 0x132a507c45d08e2) (w 0x1efa508c3db1232 0x2776099812313ba 0x1f024b6c96d0685 0x1ad43504a138666)) (q (w 0x28560a384a08d43 0xa9a4f3c9e70bb1 0x33421f4a1781ce 0x279e4f38302887f) (w 0x1f044a982d511f9 0x1a0634086be91fb 0x128c35fc88d0995 0x236646c85d8911b))) (q (q (w 0x1efa4a9c07b02cd 0x24840b34a19860a 0xb8c2e34a1b80f6 0x860eb8020943b) (w 0x1362058c0b1019d 0x61414240cf830e 0x7060c081c0850b 0x137226cc4ef0b4d)) (q (w 0x61414144dd830e 0x8160c182048507 0xa02103c183040d 0x61413f4281830a) (w 0x1566276855884ff 0x14ba296c4eb0a59 0x614464452f89d6 0x2326277897a8b4f)))) (q (q (q (w 0x270a4bdc1871321 0x604462499189de 0x146e271851a918b 0x13322cbc4e70b2d) (w 0xce41b049c38bbe 0xe7e19d839e86c3 0x14720fcc17b03f1 0x139c2cc451d89c6)) (q (w 0x9be0be826e8b33 0x9aa136c17d04d9 0x5e40d7426b82fa 0x152e272854a835f) (w 0x101a205c33d0815 0xcf42044407867a 0x7de0bd81f68813 0x6c20d9c1790365))) (q (q (w 0x5fc26941b182f2 0x13560bf84d489a7 0x278232cc5db0cb1 0x61449f49e181e6) (w 0x22fe0be88be927f 0x250a16bc7b905ad 0xcec1c9494382f6 0x26962ef89a48727)) (q (w 0x21fbc33d07ed 0x17b400045eb8bd6 0x17962f280008bdb 0x22f3c5e70001) (w 0x18540c540018bd2 0x185630b818a8bd3 0x62a30bc6190315 0x19ac1a1418b8c36))))) (q (q (q (q (w 0xd0e33783428c33 0x17621bcc67706f1 0x1c242ec461b8e1a 0x181637f86048bb3) (w 0x181a1bcc6f906f1 0x1bec35c46078d6a 0x17f637d85fc8cd7 0x1792312c6fb0c49)) (q (w 0x1bf430a45e58dfa 0x186637e86188c2b 0x19b22f3c6f30bcd 0x1b84310466d8de6) (w 0x637080008c43 0xd0a30bc6e10c2d 0x1ab435443438dc2 0x17ae35685ea8cdf))) (q (q (w 0x18fa338c6ad0ce1 0x196c2f6463f8cb6 0x6060c0800e8bdb 0x3a0c8c191001d) (w 0x60c0074187830e 0x6160c2800e8307 0x3a0c7c18f001d 0x1e9c007465b8f3a)) (q (w 0x1aa63b7800e8cef 0x3a356c7ab001d 0x1ecc00746b58f6e 0x1b863a7800e8d73) (w 0x3a379c7bb001d 0x1c0cf400f8f5e 0x2e005819e800f 0x134a006c00d033d)))) (q (q (q (w 0xcfc26a419f867e 0x67e270819e89a7 0x1372269c4e109a5 0x13a44bd44d589d2) (w 0x1be621a899089bb 0x61237dc2ad0b4d 0x224a37ec00b000e 0x263237fc5170a32)) (q (w 0x81a384c0050172 0x2f4386c30f0426 0x17e432e474f8012 0x1e7633283328edf) (w 0xf7a31ec5eb0c79 0x10cc4d447a79202 0x161c21a858c8f57 0x1ece48f81668f5f))) (q (q (w 0x59c3b847b787be 0x156610d85588f77 0x5a407280df0bd9 0x264605c841e92f7) (w 0x16324d4c0bf083d 0x1dbc19a4a1f899e 0x288e2f6868c9443 0x2c00680070c99)) (q (w 0x9641fa8588944b 0x9641fa8a1e944f 0x264e12c8992943f 0x126a514c1d30569) (w 0x28ae224811b07ea 0x116a516c41908b5 0xd741ee4a2f86ce 0xbcc512407780ee)))))) (q (q (q (q (q (w 0xcc2518c7cb05da 0x1a0c1ef4a338ede 0x28de0b28770946b 0xafc47e82d513c5) (w 0x34422c49e38f82 0x28ee06d84489473 0x1b2251ec58f0af1 0x17b43654a3f8ce2)) (q (w 0x290e4a485789483 0x291630a86c70a35 0x111c29a895b0d25 0xffc1cb835909a2) (w 0x199c05a864c8d27 0x16c3264a4788ae 0x199c24c849b016a 0x292e2068a4988ae))) (q (q (w 0x95e19b821504ad 0x168c2acc5590bad 0xe4408d849c949b 0x27ce4fa89f2949f) (w 0x1262528c5a30bad 0x27d2529c3f50722 0xfd422b4a558236 0x1c2605f870894af)) (q (w 0x1a7226cc29b09b1 0xa422d469d8e06 0x136626c85d694b3 0x1dc252dc67506c1) (w 0x152a4eec49113ba 0x14e452ec535041a 0x29862ad87ce94bf 0x1022512c7cb1449)))) (q (q (q (w 0x1574067496d92da 0x26fe1cb89be94c7 0x19a21b0c01906c1 0x15743e64a65810e) (w 0x151c29a84d114cf 0x29a62a687cf072e 0x14d2535c1d10a35 0x15343e7839709a2)) (q (w 0xcc43e04a6d8a8e 0x10f419289e314df 0x128c3ea8a0b09b2 0xd4221ec4a90ea2) (w 0x284a4f1c4bb097a 0x1c4c509c22f04a2 0x29ce1fa89be94e3 0x10fe2cf840f087d))) (q (q (w 0x267253ac5ef0dbd 0x29de26c899d886e 0xd8253cc9c50925 0x18641ed83d90cea) (w 0x11521b0c46d0982 0x108a33ac35307ea 0x29ee22c84550172 0x1f3c53ec55b0fa1)) (q (w 0x1f342688a5e94ff 0x1c1436787d10aba 0x2a0604385ec94bf 0x19b436d839714bd) (w 0x11a453f86bf07c6 0x1f543e187c908da 0xe5c1b04a5f937a 0x1f242a68a6d0f9e))))) (q (q (q (q (w 0x118c25284a70f86 0x1dc403d88b686c3 0x277c0b687bf0e26 0x11742548751087a) (w 0x1f5423887311276 0x1a1433286cf06c2 0x22b430d87050bea 0x1f4452f87d50aea)) (q (w 0x267421a89ea86c3 0x15744af85d7068e 0x10f62ba87cb14d2 0xffc223835914cd) (w 0x1a54367843d0f8a 0x297c25188ad0e0a 0x10221b0c3610fa2 0xd0c3b8812d0d16))) (q (q (w 0x1afc48d83e30922 0x1f241cb89bf0e0a 0x118c2348a610f86 0x1f541b087d108da) (w 0x94419a87c08813 0x10244de443d845e 0x112c00a83de8813 0x4d4136435b86b6)) (q (w 0x62c10583050602 0xcc419982cf0592 0x71430d86650bee 0xc9c3df87c1144a) (w 0x1e344ef8329064a 0x19c41b084a90ea2 0x1f5423683430c76 0x129425387c30f92)))) (q (q (q (w 0xa3c2cb426d8812 0x103c2c245978b72 0x29862ae87d094bf 0x16ca2cfc59f14bd) (w 0xc9453745978b2e 0x45a52fc61b0cca 0x1cc423c816d006e 0xafc3e088fd05aa)) (q (w 0xf9c3898a5f064a 0x1bb42cb84f307b2 0x167c1a8836d0686 0x1f3c06783970a6a) (w 0x1f2c2a3854d0aa6 0x129c3e987c30f92 0x220c2548751094a 0x1a1438286cf0e0e))) (q (q (w 0x266a279c7cd115a 0x133419988fd87c2 0x163c3e085b30a2a 0x1acc2798a0b064a) (w 0x1c1c45686651106 0x1f543e88a610c36 0xd8420484a90ea2 0x299c3e8436184da)) (q (w 0x11c4ef8a1889e7 0xf641ef83e507ee 0x111c244848b06b6 0x22b42fb86910d0a) (w 0x13cc1ac861b0e0e 0x1e343e483610f8a 0x9b61368409094e 0xd8613985a10b0d)))))))) (q (q (q (q (q (q (q (w 0x17b41cd808107bd 0x13341f283e30ce6 0x15343e7877101ca 0x10263c687c30f92) (w 0x72400982a3035d 0xde41ee84fd0b72 0x18841a183e50a2e 0x220c4ba87c30f92)) (q (w 0x1acc34284088027 0x112c0548429115a 0xd643838691088e 0xedc1d983d88393) (w 0xd2c2ad89c086f3 0x102c2ba840989b2 0x7241bc80130d16 0x112c1fa84290152))) (q (q (w 0x22b43488685088e 0x1f1c3ea83590e0e 0x24ec3e284a304da 0x7261f286708027) (w 0x10242eb843509b1 0x4e0098a668813 0x16862d98a6b0b6d 0x188633686a7095d)) (q (w 0x101a009c0130fa1 0x1a9e2bd8579015e 0x46c26683d30f75 0x134429a8391093a) (w 0x15343e7855d0f9a 0x228c25184090a8e 0x1acc38286cf0c36 0x15d413687c7115a)))) (q (q (q (w 0x284c2b944098fa2 0x14542ad89c10aa6 0x1f2433886ef0b2e 0x1eee3e384a30f86) (w 0x1214011816d0131 0x3441a283c508b6 0x59c0b289c100e6 0x4f432687710ab6)) (q (w 0x1eec21284ab0ea2 0xf8c1f387d10e26 0x46c3ea83e107ca 0x126c24c805b148e) (w 0x1f1c3e984150946 0x220c3598409099a 0x1c1c45686651146 0x102613680130c36))) (q (q (w 0x28da3ddc0fb145d 0xd4c22c4a1381a2 0x46c2d58a1309f2 0xe441fa849d0af2) (w 0x151c2a985351382 0x11743ea8a4b09b2 0x284e3e784d10aea 0xef61de83b30a69)) (q (w 0x186c4518a130f8d 0x1b3c383870312ea 0x13cc53e87d10e0a 0x102413680130946) (w 0x284e20a8a4889e7 0x117450984f30fa5 0x1f1c25180130812 0x1152009c9bd04da))))) (q (q (q (q (w 0x235c264440986c6 0x2bc51144f38662 0x6b42bc857b0d4e 0x13e427f80430b56) (w 0x3dc1a9864d0f7a 0x283c22b84550cce 0x118c22e878d0f86 0x235e238873108d2)) (q (w 0x17a41ca85490a69 0x10c2f685e10ce6 0x1ef43268267034e 0xd7422c80f701ea) (w 0x164c27c84fb06a6 0x105c2bc857f0b56 0x1f0c3e488d707ea 0x11a4236845d0f1a))) (q (q (w 0x134423887310f8e 0x1c0c367855d0f9a 0x1f3c383870512ea 0x4c49d87d30ab6) (w 0x15ca0d3c26d0faa 0x173c03d866514e2 0x33c2c289330c36 0xdfc3b883630ab6)) (q (w 0x115448380d106f6 0x69c20a8a1308ae 0x1f1c49d845d0f96 0x4e3e8801304da) (w 0x69e0a383a70939 0x19a2136c0b10229 0xd9c22c45498102 0xc3c14982828b57)))) (q (q (q (w 0x235e32281648c9b 0x24ee24e80bd0841 0x126c2c4811b11e1 0x283e1ac844691e3) (w 0x1d3a509c3f5088d 0x2866210874f817e 0x15f2517c0d114ad 0xe4424e4a3787ea)) (q (w 0x29261d6849c948f 0x27042108009017a 0x297e13c82b49497 0xd42533c2bf0661) (w 0xcda259c4b70966 0xd9422c425184a2 0x29ae2a985d694d3 0x12741fa83910dc9))) (q (q (w 0xa4414246e58936 0x15ca536c2bd0576 0x172c2e782bf087a 0x1f4438985250b86) (w 0x26f41f083e708ba 0x1acc00984a30996 0x10f630d8665115a 0x1c4e20180df0899)) (q (w 0xfe41f283e30a91 0x1c4c22383d907be 0xd422a4c35906b6 0x812537c47708e6) (w 0x3ec2d54a7180b2 0x11fc23e83508b57 0x2a0e17a833694ff 0xf7c22f808114c9)))))) (q (q (q (q (q (w 0xf941ac87130a92 0xf1c439454987c6 0x24ec24c4873886e 0x299614c8a249277) (w 0xaea21ec43d120d 0x3dc2e584590a16 0x2a1609e849a8a17 0x1a54342854907b1)) (q (w 0x26dc4f9454986b2 0x15241c8849f0236 0x170c2c7857907ea 0xd6427c85150b96) (w 0x17d43c687c30f92 0x15e44c184f8893f 0x115c22c83f506a6 0x1b9408d89cf01a2))) (q (q (w 0x22b4009849f0f8a 0x1b3c383870312ea 0x15743e684d10e0a 0x75415781c0893f) (w 0x70622c85130056 0x29f43e7849f0fa1 0xabe3e987c70ee2 0x127e2d282dd0b89)) (q (w 0x6c0d785eb0c45 0x2794225839b0396 0x152427c84ff0e26 0x1e343e187c906b2) (w 0x19ca0d7c69509a2 0x15e41f285ed0852 0x26f406a80d30102 0x273c0b3858f099a)))) (q (q (q (w 0x1e343e187c90bae 0x22b42fa85f90d5e 0x1f420e5c7070e06 0x1cc408d81cb0aa6) (w 0x29bc23d86e5075e 0x1c0c36781af0f8a 0x22b4383870512ea 0x117453087cd09a2)) (q (w 0x1f4c00987cb055e 0x29f43e787710f8e 0xd8c0e085ca835f 0x1f2c21e81ae8383) (w 0xc342a241af8f8e 0x72e1d089a70a9e 0x15e2157c56109b5 0xaf221ec7070e06))) (q (q (w 0xb9c2e5454984ee 0x17b24c1c5230e63 0x1efc53c81f5080a 0x129c25289df0ce6) (w 0x14e43c687c30f92 0x22b435089dc8f1b 0x29f43e4c7cf072e 0xffc50749b7835e)) (q (w 0xd741aa878c93bb 0x1e324efc4d1072e 0xf7c27f83e5002e 0x13444db89df07b2) (w 0x1b3c53e87cf072e 0x1a1435089750e06 0x1f3445687070e0a 0x6be3e981af14c2))))) (q (q (q (q (w 0x1c1a3c6c70b13b9 0x106c2c649b78e06 0x279648389fe93bf 0x155c4f9c2490ae5) (w 0x282c2a9856694f3 0x2a1e06b81649417 0x2a261e583c30931 0x29bc54484b513fd)) (q (w 0xf1c1a84a89882a 0xd6450985849517 0x1622509c7cd019e 0x26fa546c59d04ea) (w 0x33c2c283f51416 0x166c3e58a6f14c2 0x29f43e781af0026 0x1f145308a129417))) (q (q (w 0x117445686951416 0x29f40d780130b36 0xfd438584469417 0x1f3406783590b0a) (w 0x1f1c54487c514c2 0x11742cd8a7d1416 0x1c2e00981af0f96 0x12fa505c06b012d)) (q (w 0x27fa509c9ff0636 0x241c530c3510aa6 0x1f243e34a7d8822 0x156c067858514fa) (w 0x1f2c3e8851f0a4a 0x6bc385859b0b86 0x86c53247c98026 0x171c3e484a313fe)))) (q (q (q (w 0x6bc385859b1356 0x26a42c340138026 0x9e44f741af8b0a 0x1f2633585e88e17) (w 0x18da0eec1dd0a59 0x261a11bc2370c2a 0x166231bc3470b46 0x26a62bc857f0516)) (q (w 0xd4251dc4651475 0x173c2e14a4d949a 0x241c528835094cb 0x59c08f897a94a3) (w 0x2a46259849c951f 0x2892358c6b10991 0x12fa549c323063e 0x39c0b44a95868e))) (q (q (w 0x2a6614488be952f 0x80a54dc3c112f1 0x3e422b4a9d828e 0xe242404a9f8832) (w 0x226644c85b88903 0x2a12550c1f50a71 0x10c42114a858836 0xd2c2a984d89547)) (q (w 0x2a9e1f0888e954b 0x2aa629182e70b89 0x1122555c2cf0bdd 0xffc2234aad87fe) (w 0x23964728304955f 0x19ca558c0db0551 0x18fe145826b0c7e 0x2a4a559c5a50b8d))))))) (q (q (q (q (q (q (w 0x16942e24ab58a4e 0x91c1268a31144a 0x28c42e885c4956f 0x21cc2e14a318aaa) (w 0x238c2634ab98bae 0x1efc09484a90922 0x117419283150ea2 0x1d461f085df0f82)) (q (w 0x2a4e2e582f31525 0x2adc51885730ea2 0x156c3e78397156a 0x176c3e087d50fa2) (w 0x23ea3a8c7c70bbe 0x1a1436a4abb81ae 0x2afe2fb8304957b 0x15ca3a8c7510025))) (q (q (w 0x1f0455a8ab71462 0x1f442ed87d50bbe 0x2ade21889c09463 0x2b062a9854d06a2) (w 0x1ef43758265133d 0x134414282b70af2 0x46c1fa8417089e 0x12643e687cf0f7e)) (q (w 0x163c2df893b093a 0x156c3e9831f062a 0x27fc2eb83bf0aba 0x21cc5608a51133a) (w 0x1f543e88a310706 0x1f2c2ef85db0f82 0x1f523a8c7510026 0x2ad454947cb8bb6)))) (q (q (q (w 0x1f3e2e985c28f9b 0x1d442ef87cd0f81 0x4c3e580130fa2 0x1f06094848e8027) (w 0x83c1dd842d0519 0x55e0ab8155039a 0xc3a107c2d50fd9 0x2ac45f42018402)) (q (w 0x11c416a84f2851b 0x4ac09785ec8777 0x8c411985e8885b 0x4b409885ea89e7) (w 0x1f361dc854a8f97 0x62a3e8c2cd0661 0xc3a45fc2310466 0x2c3c9499f8526))) (q (q (w 0x28c600387e3001a 0x2a4e21c84310b09 0x1fa255ac431083d 0x2f424c4ac18ab6) (w 0x36447c4ac3893a 0x2646218899091f3 0x238e26488e30919 0x1e9e1ac87a713b9)) (q (w 0xcda518c7e31461 0x177c4564ac585e2 0x78c1c6801e958f 0x22f44ef4ac98142) (w 0x16742c347938f26 0x1abc264427584ea 0x2b2e09181668b3b 0x1722566c9070935))))) (q (q (q (q (w 0x10dc24d45c98b1e 0x2b461df83f2959f 0x2b32567cacf06a1 0x2b4e22d845706fa) (w 0x61256ac2b1061d 0x10cc5454ad7816e 0x9fa545c4a1093a 0x2b662c68585052e)) (q (w 0x116c22b837d06d5 0x163256ec41715b7 0xa5c2c64adf882a 0x1632570c4150b0a) (w 0x2b8e20a8ae104fe 0x2b3a326c1ff0c99 0x19441804acf936a 0x75414282b68ca3))) (q (q (w 0x2b9653681c3032a 0x6960d581a51281 0x2162573c4d10af1 0x25242be4ae9926e) (w 0x2bb6319822495d7 0x2502577c2650549 0x1162578c33f09c2 0x29b2579c38906fe)) (q (w 0x8aa57acae5004e 0xd8c56746518ca2 0x1272567c45b08ae 0x285650a84210866) (w 0x2b3257bc4330841 0x25fa57cc3510822 0x134441f497f8342 0x494061815495f7)))) (q (q (q (w 0x496268857a8187 0x9fa57ec59b1399 0xf0414985450612 0x151257fc54f0bae) (w 0x2c062eb84950612 0x1754581c30b0939 0x17142d38b010a7a 0xd445378389035e)) (q (w 0x161c2c280bf15fe 0x284a29eca930b36 0x674276827f1602 0x2fc57f8a930a7a) (w 0x14f62cd85870b0a 0xa4427583190df9 0x171c4d585c30b4e 0x161c2c280bf0a7a))) (q (q (w 0x22c388453d8b36 0xd641ee4a1380fa 0x2c06045893295ff 0x1d9a3a8c96b0ea1) (w 0x25ae3ff87870242 0xf7a582c1db0b89 0x186a583c85d06b2 0x22c3bb496992d2)) (q (w 0x7dc2f586269613 0x2c00386b49617 0x1c3cb4b0d90aa 0x2a587c7f90016) (w 0x1e040034b118f02 0x2c4c58886a89627 0x2c3e0068b0e9623 0x2c463c0800d1621)))))) (q (q (q (q (q (w 0x1c005800d0f35 0x1ac42db4b13901a 0x203c1ac88068d63 0x2c5e219841e962b) (w 0x125c58cc21b0bad 0x158426a4b1b8df2 0x7541164b1d8a26 0x13742c34b1f83b6)) (q (w 0x1dac23887289643 0x2114238873c9647 0x2c9e2548754964b 0xf62594c67d07b5) (w 0xe5c1ed4b2b872e 0x2cbe20c8ada965b 0x12341a98a350d3d 0xbb417980068d3f))) (q (q (w 0x298e2ad8a62946b 0xcda598c4d10fc9 0x199c07e4b3385e6 0xe245034b3588ae) (w 0x127259bc5c50b8e 0x288259cc3a70282 0xd2c1f94b3b8bbe 0x2cfe1ac8a0c967b)) (q (w 0x2d06124824f1621 0xf6a5a1c29b12ad 0x2d161cb88ad0d0a 0x14ba5a3c05b0291) (w 0x28ca297c5730aba 0x2d2e3bb8b498bbe 0x26f25a6c2990b89 0x76c2b94b4f8bbe)))) (q (q (q (w 0x177c1f086be96a3 0xbcc0ed87770ae6 0x149c4d585cb0b9e 0x192c5584b538946) (w 0x1e0c35b877b0352 0x15742648a6f0ee2 0x15cc2ef85530abe 0x76c3bb872b0ee6)) (q (w 0xafc17982f705ce 0x21cc22e84a30a4e 0x177c4474ab18f02 0x934388877707ce) (w 0x17142e785731682 0x2d4c22e88731562 0x1df2558c5270f02 0x13241fa84a91382))) (q (q (w 0x198c34786b31476 0x1dec2ef83310cba 0x1ddc39587730e96 0xbdc173831b14de) (w 0x17142a982bf05e6 0x149c3c085d712ae 0x2a9c2b9468f88ba 0x2a9e2ef8333045e)) (q (w 0x1e0c52586930ef9 0x1e143c4845d0aba 0x26dc2bd4b538ef6 0x154c5378b52936f) (w 0x1e042a3854d16a7 0x1dbc5534b559562 0x168c2ef845d16aa 0x149c558868f0b36))))) (q (q (q (q (w 0x1a3c18a87768d1f 0xfd422a877a8d1f 0x13fc2bc835306b2 0x22544a489150352) (w 0x176438287710f06 0x177c3c4855f0aba 0xbcc17387770ee6 0x26ac2e5858f0b36)) (q (w 0x149c347876f8ab6 0x1dba347c3171622 0x15c42eb476f8a4e 0x169414c85c68ae3) (w 0x224a3b7c76f1622 0x13e40f682d106ae 0x197444a85370662 0x17644de83b70d9e))) (q (q (w 0x177c44787050bf2 0x2a4c18f89150eee 0xd443bd872b084a 0x151c2a98a6f14fe) (w 0x1de43b687810bae 0xa1c28a845d0efe 0x255c3c280cf0a4a 0xa1e28f87830b76)) (q (w 0x128c18f8b4f0eed 0x1dd42938b11050e 0xa1e3b7845d0d1e 0x1ddc251845d169d) (w 0x2a9e2d285c505da 0x1dbc5538ab11621 0xbcc5a54aa7850e 0x2d4a558c5c5057e)))) (q (q (q (w 0x156c3c085730a8e 0x99415a87729697 0x18ac473830104b2 0x2d040e98a13044e) (w 0x1dc40f88b4b045e 0x1dd42ad87850abe 0x166c3c485bf0b46 0xbcc2e24ab19562)) (q (w 0x2d4e1cb87a69697 0x1e243bd893b0efa 0x23540ba8b3296ab 0x11ec44785df0eee) (w 0xd441f68a1316aa 0x1e143c189ff113e 0x15ac2b7899d0ee2 0xe0c2af855b0aba))) (q (q (w 0x1e045888ab107c2 0xa1c3b7845d0d1e 0x16945a6456f954e 0x1df2143c2870ade) (w 0xe5c248456f872e 0x1dbe1f783508d1f 0xdaa340c68109f1 0x1dc62118a7b000a)) (q (w 0x8a246ac1f10a6d 0xb8c15a48e191c2 0x177c1638a20954f 0x134444b85d89563) (w 0x2d3617185ca912f 0x2d5623184650e91 0x1caa5abc4710e75 0xb7c19b4b5988e2))))))))) (q (q (q (q (q (q (q (q (w 0x2fc142423f847e 0x160e14b858316b7 0x2d565aa8b57106d 0x27aa14bc2970569) (w 0xa125abc45506fe 0x2d7615d82b5016e 0x3a5afc0f70ef5 0x213451a800b001a)) (q (w 0x172a51ac2f305da 0x4625b0c45506fe 0x1fc2f64b638196 0xbbc5b14b658ce6) (w 0x1b41954b6394fe 0x2646227899096cf 0x29e2503c4eb140d 0x3437e4a7987da))) (q (q (w 0x10fe23a843e8dfb 0xcc2578c17f15e1 0x11dc5b04b698bbe 0x25b619e896c96c3) (w 0x2c2a31bc34f0c6d 0x24dc59b4b0b82f6 0x2d8e0ce8b62966f 0x6921ddc5db0775)) (q (w 0x138c37f41a582f2 0x1be0378b668dff 0x2360468003011d 0x1932047c4bb087d) (w 0x1f41ee443f8012 0x2c3a326c35907ce 0x9452c4b0f8ff2 0x1dd44e587be94b3)))) (q (q (q (w 0x2d9e0dd8a6c8f7f 0x13ea5b5c4a30935 0xf9c3874b6d89a2 0x2dc61ac84fc96df) (w 0x28925b9c293056d 0x70a5bac2df05b2 0x11625bbc285000a 0x166c2e24b7986d6)) (q (w 0x2df62cd8b3696f7 0x2dfe15d81bd166d 0x2c425c0c3230f41 0x143c2c34b83863e) (w 0x2e1e1ab83f6970b 0x1c005800d0de5 0xe5c2494b8990b2 0x2e361cb85389717))) (q (q (w 0x1caa5c7c0f7056d 0x1b4c29c4b5f96be 0x2e461ff85788da7 0x1c2e38581d314bd) (w 0x1c005800d030d 0x340c04b9389d2 0x2e5e20a8584972b 0x17b2333c4150ccd)) (q (w 0x17b25ccc11f023a 0x1a542264b9b81aa 0xabe1578544973b 0xada030c06102b1) (w 0xae13c8a5f0056 0x115c22d837d12f1 0xe141c185ca82b3 0x25e64a4857a870b))))) (q (q (q (q (w 0xa9a5b5c3f516d5 0xbb45c942a784ca 0x2e4a5a5c5c51696 0xf7a5cfc2dd05ce) (w 0x25ca5d0c8ad0d0a 0x171a02cc05900ba 0x1c0074ba385f2 0x2e96426800d0016)) (q (w 0x2e9e00680070305 0x22dc5d4c1210eb9 0x1b9c2bd4bab82ce 0x994373c4d111aa) (w 0x15ec2f18224975b 0x13fc1eb85388bc7 0x17cc44a895b0456 0x6a40f883010caa))) (q (q (w 0x28943568ba509a2 0x9942af855d0ab6 0x245c5868315161e 0x2c0038b930dfa) (w 0xc8c2d48ae9001a 0xad45184baf863e 0x340038181175e 0x16a4574800b0dfa)) (q (w 0x18325d7c31f0646 0x13445d5857b0e06 0x20c43f98835105e 0x7c409087649763) (w 0x182c47383010606 0x1e9c3fd4bb39756 0x1ff43fa83971002 0x30412c8bb11766)))) (q (q (q (w 0xa1c0a68a13083a 0x5d423d81050216 0x2b0c009835107da 0x15cc44f855f070a) (w 0x166c2d1845d0aba 0x172c2c785d30ba2 0xc9419183150b8a 0x149c599855b032e)) (q (w 0x1fca085cbaf049a 0x20043fd87f516a6 0x193441847a78ffa 0x8ac0f8872110b6) (w 0x2eac30785f30d06 0x15741438b7b0f4e 0x11ec22e855b0646 0xc542af80131426))) (q (q (w 0x172c08781e50342 0x934599832502ea 0x2562087cbaf0a4e 0x172c23d810f12ca) (w 0x17442b9838515a2 0x2dec08581970b8a 0x9342938b3302ea 0xd42085c325175e)) (q (w 0x168c2b9838507da 0x149c12681970ba2 0x149c08585c5175e 0x4cc5d4410b975e) (w 0x23544b182a4821f 0x157c51247a78352 0xbcc1768555113f 0x13443d349638216)))))) (q (q (q (q (q (w 0xc5458747a784ca 0x258c2ae86ad0f4e 0x1c5d289170d6a 0x2e4c00586fd001a) (w 0x151c2a685551462 0xb8c17682bf09da 0x28fa4b1c10b05e6 0x73c28e83b50856)) (q (w 0x14e42bf857b06e6 0x1e9c11284fb09fe 0x22542f984d103e2 0x190c4a4864712b6) (w 0x190e0d48265054a 0x191e321855b1469 0x245c5868315161e 0x61433b865b0d5a))) (q (q (w 0xb8c51882bf0b52 0x42c17682f31726 0x245c3238b0c8f4f 0x16a417e86478b4e) (w 0x2e4c1718a31057e 0x259608582ed05e6 0x21244b283150ff1 0x1e9c00384df103a)) (q (w 0x1e9e08582f305da 0x212418a8647161d 0x1e9c00584df103a 0xb8c51882bf0b52) (w 0x42c17682f31726 0x12fc5cb88548c8f 0x156c5d285d70c86 0x28c415f85a9064a)))) (q (q (q (w 0x137c1a68b9305c6 0xd3c2418849103a 0xbd41a484eb0b86 0x342778315161e) (w 0xbb417989630c8e 0xbb444f855d0216 0x1cea26fc10b05e6 0x1f9a323c0e701ae)) (q (w 0x137a39dc7d703e2 0x176c35f44df8646 0x176c23889bc8f4f 0x1d1a44fc735103b) (w 0x12a43d24963903a 0x3400389658dc2 0x176c4474a258016 0x4a4099874a946b))) (q (q (w 0x1dd406c87f2947f 0x3643ee4b338e6a 0x1f9a323c6470e66 0x246c4dd4b53965a) (w 0x3400386ac974b 0x2c325d4c8490016 0x2bb430d4b0d801a 0x1fb40d4886095db)) (q (w 0x2b4e20a8ad2975f 0x2ec61bf838910dd 0x2ed61bd838310dd 0x1eac437850316ad) (w 0x25cc5d883511536 0x1eae20a849b136a 0xd6454dc08b07bd 0x2ee607382a8976f))))) (q (q (q (q (w 0x264a543c121150d 0x16d446084fb0b1e 0x264e44185f112ea 0xaaa5ddc2c70661) (w 0xa3c0c54bbd84c6 0x24925dfc4e7038e 0x22c4974bc18b4a 0x2f0e0458168925f)) (q (w 0x2f1627784eb0b85 0x9524b7c96f1025 0x17744354bc783b6 0x2f2e1648a209793) (w 0x15140e5856314e1 0x29c613c85888a8b 0x81e26e8543040d 0x59a2a1c8e50921))) (q (q (w 0x2f3609988e580f2 0x2da25e7c66516d1 0x11b44e94bd185aa 0x2f4e2ba8b5c93a7) (w 0x59a5eac95b0a6d 0x4bc2f04bd78116 0x2f6e068893297b3 0x186a5eec1210eb5)) (q (w 0xa844e74abf957e 0xf4427c4bdf93ce 0x16343d7841e97c3 0xc14474816a97c7) (w 0x2f9607185e091d3 0x20ca5f3c2bf1465 0x177c3804be98abe 0x2fb634d89ba97d7)))) (q (q (q (w 0x1f025f7cb49100d 0x10ac2cc4bf18952 0x28de2c78a368b33 0x201a5f9c22f1441) (w 0x9944f34bf58bbe 0x2fe626f883297ef 0x25825fdc4a90d7d 0x38c0b44bfd91ce)) (q (w 0x4bc2f0808517ff 0x2f7c27985f50256 0x2f7e5198701158e 0x2f7e5ef82c11465) (w 0x8ac27f81f109a5 0x17f40758015003a 0x96c13184f30cd6 0x6a415282a915de))) (q (q (w 0x13fc1b9851c81d7 0x58c155425b89f6 0x4ac5ec42638456 0x2f925ecc5e90cd7) (w 0x11b42624be581ba 0x25a60f88968898b 0xcba5efc5df17bd 0x192c4ba8bd101d6)) (q (w 0x186c38386650c66 0x20dc4818bdf0bbe 0x201c3cf882b1032 0x9644b440eb8fba) (w 0x133c29e89171062 0x166c2e2851509f6 0x1f7438389750352 0x2f7e2ad8832865f))))))) (q (q (q (q (q (q (w 0x9944b48c019062 0x2da415f832f106a 0x1f742ef861b0cca 0x2fa43e287f301d6) (w 0x157441940eb900e 0x15fa601c82f065f 0x14f22ccc57b0b32 0x3ac60144d789ae)) (q (w 0x1d6c090877a81d7 0x30040f88305064a 0x2e02600c70511ce 0x176c6004b81863e) (w 0x3ac5f487c50fe6 0x148c5a54c01906e 0x3ac5fc8c009697 0x21403f85ea81d7))) (q (q (w 0x30060f4822497f3 0x1dea601c0bf04fd 0x25a44184c058c8e 0x30264588226980f) (w 0x1dba605c3970a85 0x7c4180476f87da 0x93c12487a0981b 0xc040558a98981f)) (q (w 0xf941ec4a99860a 0x19ec339839f06aa 0x30462ef8be687b3 0x772609c0ef11a1) (w 0x77630e8b7b0712 0x169429683890b8d 0xdc08a452d893e 0x305e0d082b8982b)))) (q (q (q (w 0x152a60cca990661 0x1b7c2a54a7594ea 0x11fc2e546df876a 0x14e260dc2e90a42) (w 0x134460ec7050d9e 0x30865f487c4983f 0x307c2f786df11a9 0x1b3c60c825f09a2)) (q (w 0x8cc118865d11ce 0x25a438085f90e0a 0xa743cf882b105e 0x1fcc0f885df01d6) (w 0x2f7c4188c21065e 0x1b2c12d432f900e 0x22c45b46df8bde 0x277e13d89de97bf))) (q (q (w 0x9ba60cc1b516b9 0xf9c450426f8c7a 0x222644484cc8c7b 0x4e62f386010271) (w 0x18060b488b10455 0x2ac13748a183ce 0x11742ce426f82fa 0x22c61ac89468b3b)) (q (w 0x308604080870271 0x308e1a8852b0b95 0x1ddc0098b091265 0x309e11a8700984b) (w 0x1c8a01fc38d007d 0x11141ee438d87ce 0x22b444789330d0a 0x26c609189b09853))))) (q (q (q (q (w 0x171421b83890905 0x22c3b94c2b8b8e 0x253c1078732985b 0x253c4b88736841f) (w 0x191c06d872a92e3 0x3645e14c2f8882 0x2e9e0058ba69863 0x30ce2d282ef0b8d)) (q (w 0x123a61ac59b035d 0x52a221c6a10886 0x1fa20a5c00d0016 0x3444864c37952e) (w 0x23fe0d488fe9873 0x109c1d8808516c9 0x123c2488acb080a 0x26f448d83751146))) (q (q (w 0x12a438286bf0c36 0x93c37e4b658246 0x2d944364c3b8492 0x209c42b87b90ed6) (w 0x20843d68b64987b 0x30fe43287651096 0x28ca4e8c46313a1 0x110c4e74c418592)) (q (w 0x26c2221c9bd115a 0x122c22449b18952 0x22b44de89cf0d2a 0x311649688549887) (w 0x2b1a586c8551619 0x2a3c3394c478bea 0x26f445183e30956 0xad2624c61b111e)))) (q (q (q (w 0x1f438c4c4b8302 0x313e0688b00989b 0x31463b381231081 0xc3a629c5e10db1) (w 0x2fb262ac6fd174e 0x218c04581670952 0x1d9c3c38c511082 0x2fb65f68aca98af)) (q (w 0x2d944344c598952 0x1e1c42087b1109e 0x19ca62dc7671046 0x208262ec4ad0956) (w 0x317e19e881b137e 0x31063b98c410f15 0x2b2a630cc270e21 0x4cc2214c639146))) (q (q (w 0x6a44708afe8887 0x312422f867291c3 0xf941f185f512f6 0x1efc61488ad023e) (w 0x22c3fb87f10f2a 0x31723dfc0130eea 0x2a3c4e184c907ca 0x279a624c5f50d66)) (q (w 0x4843084c6584b2 0x31a6613871698cf 0x2afa635c1b916b9 0x7c455f4c6d8442) (w 0x16ca638c83f18df 0xcc2639c4e709c6 0xf9432e8c5d1556 0x2aae44785f9137a)))))) (q (q (q (q (q (w 0x2f7a634c5df18d1 0xafc15d4c47988e 0x31d611483350342 0x2e3a63bc5df0665) (w 0x177c6304c7984b2 0x31ee28f85ca98c3 0x31f641480e70fbd 0x1afc48d83b10921)) (q (w 0x1d6a63fc4a70e0a 0x20ac3cf882916ca 0x2a640c8351032 0xc6462a4c83862e) (w 0x4cc3eb4c55862e 0x321e0658110990b 0x312a644c1d916b9 0x25444334c4b830a))) (q (q (w 0x322e06f89ce92a3 0xbdc646c5271195 0x32461648b48991f 0x8aa649c5ff01d9) (w 0x9cc5c7462f8c5e 0xcec3db4c9585b6 0x1f2c6454c978672 0x1d923e5c08517f2)) (q (w 0x3bc3544c8b872e 0xf942624c9981e6 0x2dc60d48b70898b 0x17aa64dc35909fd) (w 0x177c6204c9d808e 0x1c00686e0993f 0x148c2e246e18016 0x8c45554ca185ee)))) (q (q (q (w 0x11841f2888e9557 0x1c00686b89947 0x118c4de400d8016 0x161c05f85a6994b) (w 0x19c04b4ca78b0a 0x2dea654c10914fe 0x18dc6114cab8a4e 0x32b618c87ee9847)) (q (w 0x6ac657c3f90cd1 0x111c1cd839507ca 0x2edc57f8713112e 0x1764341835908c6) (w 0x27c2658c7070d22 0x96413c87ef03e2 0x16062c085c493e3 0x2e1e2248b870895))) (q (q (w 0x1bbc33985170b2d 0x26f43e585ed094a 0x21403f8b8701be 0x1a442fc86f508c6) (w 0x129c4de45978e0e 0x28022cbc4630b2e 0x12a43ab46ef83e2 0x28062318a348f97)) (q (w 0x28225c3c4a91375 0x124a369c1f10da6 0x32ce098839d873a 0xe346148aff0f05) (w 0x176434181731426 0x32de0d48b6c996b 0x1e1265cc9dd10b5 0x4840b34cbb97be))))) (q (q (q (q (w 0x218c26f8866997b 0x3306231888a997f 0x1ff43c28bcd0e41 0x1d940458cbc979b) (w 0x2eaa661c7fd0f0a 0x33163fa877d0116 0x331e3fd864d0e2d 0x3326191831f1725)) (q (w 0x332e25486451595 0x137c191831f1711 0x333e5658cc4999b 0x33463ff81f110c5) (w 0x1d54669c7bf0fe5 0x3dc1368b8e99ab 0x9460b9825084db 0x1dd266bc45d04d9))) (q (q (w 0x7c43284cd98116 0x2ff65fe860a8ca3 0x12a45938bab0e95 0x22b435f85f5198a) (w 0x333e6678754964f 0x1c725eecbdd0fe5 0x2c9a387c70f1996 0x2c9e49a8a13071a)) (q (w 0x20fa665c3a70319 0x134446a4bcd979a 0x337608282ba99b7 0x1cf439a8bdf0e55) (w 0x119406c8c4299bf 0x36428800c9887 0x2172670cbdd17ad 0x3645804ce386b2)))) (q (q (q (w 0xb641918b1099cb 0x2f7c4204ce785be 0x11c44014ce98ffe 0x1fcc4d0830299d7) (w 0x1dd466c8cce9343 0x33ae6758734999f 0x239638d88e50ef5 0x236a676c87b0991)) (q (w 0x2ba437e48db85be 0x273c3488a2a99df 0x33c606c8a2b8e0e 0x2226509838d1111) (w 0x3324679c6fd122d 0x33d62cd8b19063e 0x120a67bca93035d 0x2dec30e8a930a56))) (q (q (w 0x120c6648a9299f3 0x33ee5bd861d0712 0x11944de84a319e1 0x6dc20d80fe99e3) (w 0xb7c4fb82b70b1a 0x116c0178ada99fb 0x1bdc6764cff8576 0x126408d84a302ca)) (q (w 0x340e287858c9a03 0x14042c04aa7954e 0x2d34283886e8b03 0xaec288845a8a0f) (w 0xac422885129a0b 0x16045cb85070b76 0xad2283c415154e 0x340425045819a06)))))))) (q (q (q (q (q (q (q (w 0x18242ce886e954f 0x128c5b0816506d6 0x25cc24c8aa70236 0x34407d80f91996) (w 0x167620a856119fe 0x86612282190135 0x17120bac32102e9 0x271c59145838b06)) (q (w 0xd2c2424d0199d6 0x3e407d81869a07 0x26d41d189b29a0f 0x34261f387249367) (w 0xd2c37e83f10431 0xe044628485069e 0x2fc048845b08ae 0x86615b82850012))) (q (q (w 0x1c24536802f15c9 0x23160ca8c6a8703 0x2ca635783e71651 0x31ae37e80071319) (w 0x157453183610646 0x2e5c19284be9a17 0x342c277834d11ee 0x8746278b810b3e)) (q (w 0x301c3f94b8194c6 0x33143778cc2980f 0x186c2fa85f7199e 0x301c67f8415115a) (w 0x33fa603c2b704b2 0x313c6034ccf882a 0x156c5c082df064a 0x2e525c0c3150aba)))) (q (q (q (w 0xa125cac00b000e 0x33fc4d04d0b863e 0x1c2405d83250936 0xadc12c831f050a) (w 0xc8c47b8c6a9343 0x313c4d082d905be 0x26f430d84a30bee 0x33945c0821d0aba)) (q (w 0x34447449a1862a 0xc945918c070242 0x156c10e895119d6 0x23a626f808b0aba) (w 0x23a647482df1999 0x1bb450686751351 0xed430c83430d8e 0x25244ba85390a6e))) (q (q (w 0x134438287070d9e 0x23a4436855d10ee 0x2d5422e821d12a2 0x156c4338857104e) (w 0x11bc238831509be 0x339408089a108d6 0x161428389908c33 0x14242808cfb0576)) (q (w 0x166c5bd861d0a46 0x126c02d8ad68a0f 0x10542c08675954e 0x128c45580fb01a2) (w 0x2f0c30486af0992 0x141c0688833064a 0xd2419186fc8b03 0x20cc22c859f090a))))) (q (q (q (q (w 0x9cc0dc85110a1e 0x141c2c082b70576 0x23245da809a8a0f 0x19402d805715f2) (w 0x26cc22a8589048a 0x14346838b93154e 0x34456f841509d2 0xc941918a24848b)) (q (w 0x1abc26484a311ee 0x914274cbc30c12 0x34415688331112 0x141c16f82e305b2) (w 0x14342cf8484848b 0x144622b845b06fa 0x144420a832518ad 0x141c17182451066))) (q (q (w 0x186467281010ac2 0x105433a89ee848b 0x159c068859d19ea 0x128c45588f701f6) (w 0x2f0c30486af0992 0x34410e8833064a 0x18744c885848a0f 0x150455345118b36)) (q (w 0x20cc274841515be 0x344080821d0ace 0xb6417182df055a 0x186467281010a0e) (w 0x333c41944e9848a 0x22ac4e488408a0f 0x33fc1fa832512d6 0x186467285071066)))) (q (q (q (w 0x1212122c4e9048a 0xdf622b845b06fa 0xb64274c3230019 0x1864122850785be) (w 0x117430e887a848b 0x1504171887a8a83 0x91630c8101048a 0x182435788ab0991)) (q (w 0x160a2a0cbc3064a 0x33944198d050a12 0x313c15d82b70c32 0x160e05f8d0a8b03) (w 0x1bf410c817504ad 0x23141be834f063e 0x160c15d81bf056e 0x40410e82b70b02))) (q (q (w 0x18644198c4f048a 0x5d630c850719ca 0x127402a80510135 0x75c0e981811996) (w 0xf8468582b513de 0x1abc26484cd0946 0x22242a08bc30c12 0x87406880fb01f2)) (q (w 0x33fc3848d0a8433 0x86610e8219056e 0x20cc283821d0ace 0x27bc002828484af) (w 0x16945ae81d90386 0x21ec1718b4d0b8e 0x40410e825708ba 0x5d4122861919ca)))))) (q (q (q (q (q (w 0x9cc5884175862a 0x28fc181424593de 0x141e085878684af 0x1e1a2a0c17505c6) (w 0x160e0ba85818aba 0x9643be8adf19f9 0xc9455f8969147e 0x298c122878503e2)) (q (w 0x1dd410e83230ab6 0x5d42c181010f0e 0x2e0a2cec17519ce 0x32242b946198646) (w 0x151c30c8195049a 0x156c3c2891511aa 0xf843c387830eea 0x1c143678471146a))) (q (q (w 0x15043c585830b3a 0xc540ba8ce702ea 0xb4228836882eb 0x11465ee88e486d3) (w 0x15063aa81230fe9 0xaec01780bf15c9 0x3dc5c7845908ae 0x167601781c28b07)) (q (w 0xaec20781d704d9 0x2d7230cc0f708ae 0x1c8233ac9ef16ee 0x219a444c71712d2) (w 0x301a472c80312d2 0x11ec28548e981a2 0x1ca409089ca8a17 0x5d439a872b064a)))) (q (q (q (w 0x2df466e8a8282eb 0x2686170861d03ba 0x11ec0d7890719e9 0x148c290850108fa) (w 0x2dec30e859b1342 0x284c63341af85c2 0x137c12888030ed6 0x26840d7886a9343)) (q (w 0x5d4170832515d2 0x117430c875a9353 0x2dbc3708a351852 0x184630881210ec2) (w 0x1d5458087bf11d1 0x1574509821d0c22 0xc944d482510ab6 0xb8453183610646))) (q (q (w 0x6e4274461182ea 0xb8407b8c950576 0x8ac0b189e889d3 0x330c12c81a103e2) (w 0x17d431982b70576 0x2c04456861b01a2 0x15842748cd50dc3 0x5d41708325043a)) (q (w 0x1c0e144e98c22 0x128c1c6824b11ee 0x26f444783371332 0x1efe10e8463196a) (w 0xadc15d827319c2 0x2c0445680d10bea 0x26a40ba82e1064a 0x70a139c4e90c22))))) (q (q (q (q (w 0xcdc088824b0062 0x10540588b2702e6 0x2e3c15d8cff081e 0x9cc170821d01ee) (w 0x26a42d48175064a 0x2682125c4e90c22 0x21f43ae427385c2 0x30fc41f44e9938e)) (q (w 0xb8419286e08c23 0x334a474c56102ea 0x23a43aa88030a16 0xc940ba82e1043a) (w 0xc7c0e98cee9343 0x11424d4c3371332 0xaec4d48173196a 0x2c042fa80d1056e))) (q (q (w 0xc9413982e1115a 0x862228c1751342 0x114410cc58308ba 0x92c13982e1043a) (w 0x159c4d0832502ea 0xc940ba82731342 0x23a43ff4273843a 0xc7c3df44518aba)) (q (w 0x5d417082188f7f 0x874125855b08a2 0x33843df82ba8433 0x22b458085f501a2) (w 0x156c0ba82e1064a 0x86610c845104e6 0x1dc2f68c5d0f4d 0x47408f89d307ce)))) (q (q (q (w 0x1fc43aa87fb0e2e 0x1b840b387950fee 0x17e435782511426 0x86445686850bea) (w 0x5d4170827308a2 0x86410e8567064a 0x1344372411d88a2 0xb8408581ae8433)) (q (w 0x6be17085068217 0x1dea125c11d0b01 0x28d422e84630c32 0xc8c388824507ce) (w 0x42c3c582e104a2 0xc9410e87870f02 0x42e08e824b02ea 0x28d43bd845d0b05))) (q (q (w 0x1e0c10e83e70c9a 0x1a1417082510e22 0x42c0d7878b115a 0x1e1c08e81750496) (w 0x2d94420410b823a 0x1ec442788690ece 0x231c113411d9046 0x42e18a810a82eb)) (q (w 0x6be3a284651065 0x102122ccc70fe5 0x10604b809d070e 0x1eaa04bc07d0e4d) (w 0x5e45df424b89d6 0x9ce14e8c2e84a3 0x2dca1c3c5db0989 0x139453a44518532))))))) (q (q (q (q (q (q (w 0x13962ed89d2898b 0x1512283c5dd1795 0x41465445458a9e 0x160e1f383da8b03) (w 0x292230cc3471679 0x24f421084330696 0x209455788188dc3 0x164444946e58672)) (q (w 0x91433e863c8f57 0x2d6c67f42458e2e 0x14542b9463d856e 0x1efe1ac87828cfb) (w 0x126c24c827b168d 0x3644e348938b1a 0xeae1d582ae918f 0x23a63b181291079))) (q (q (w 0x1fca4d0c2770309 0x231c3b347f388c6 0x20cc3ff87450f0e 0x26a61a98a38918f) (w 0x26ce5ae81d30ce9 0x1a641818a270f81 0x65460c49c98c9e 0x231616f88c493a7)) (q (w 0xd42512c1210605 0x117452b44098812 0x292616f89d29473 0x27ba52bc10b0025) (w 0x96437749ef9452 0x1a603483ce8ddf 0x20ca514c31f0019 0x231a53ac86b08c6)))) (q (q (q (w 0xe342fa817102e6 0x200a463c88f115a 0x29d44634a838fe6 0x8fc00648c7862a) (w 0xc7c52b823f8646 0xc8c51448c7918e 0x28a652b83151492 0x5c445584151125)) (q (w 0x26f444784a3071a 0x158c06783151452 0x8fa449ca57118e 0x8fe52b8893063e) (w 0xd4c2bf897f09fd 0x224e22b845907ea 0x225c006836110d1 0xaec1a981a1036a))) (q (q (w 0x3dc17084590646 0x33c42e886310f6 0x231c2b1823f08ba 0x157c52b423f94ae) (w 0x159452b423f847e 0x1344449423f847e 0x162421c837c85c3 0x106454f827b01f2)) (q (w 0x231e07c891286fb 0x26520e1c1d70385 0x26320ebc2791316 0x1522489c27701f2) (w 0x152607789391312 0xb823c7c0f70f1d 0xafc15c493981ee 0x3dc225832e9313))))) (q (q (q (q (w 0x174c24e498b81a2 0x33c02e89cd17c6 0x320a101c203061e 0x2c7c52f4a298632) (w 0x51c02a814b036a 0x7fc18783170632 0x9e41014a9f84f2 0x2d943a342038012)) (q (w 0x1ce439587290e7a 0x217a396c73f0e5a 0x1e0c3b1883d16ca 0x1cfe3d4881f108e) (w 0x3bc0c18ad7061d 0xb9401d826c954f 0x304a57cca29120e 0x32043bd4b2781ee))) (q (q (w 0x2d3618d8766967b 0x1d145aac2d51691 0x1e1a5adc23f1026 0x4c0688b659602) (w 0x2dce18d811c96df 0x218c5bbc08b1961 0x1ec44198a15074e 0x21a4004884f1046)) (q (w 0x22c55586609703 0x208c3d8831b0ece 0xaec0d081c5109e 0x214451482e50026) (w 0x103418d80b08cc3 0x263422e8457022a 0x2e0415d81c30cc2 0x2dbc0eb878716e6)))) (q (q (q (w 0x4c5148b5b05ca 0x2174428823f1026 0x127429f85d68163 0x190425188ab0b1e) (w 0x1d121ddc2d50776 0x29d418d83bb0a92 0x9dc489870d061e 0x8fc40980b10d72)) (q (w 0x21ec07b8a748163 0x4740eb80d11362 0x51c3c387671082 0x316a08ec013027e) (w 0x2d40a2813b03ae 0x4c058811d0d72 0x3240b681108163 0x118c22b832e823b))) (q (q (w 0x70c04d43bb88ba 0x1124197453f93aa 0x17d467480128c83 0x13dc1ef4661915a) (w 0x334429c808b0456 0x13de1c883a710c6 0x27560b38c6d17d5 0x13dc24e84b912d6)) (q (w 0x18cc36787870cc2 0x186c38285f50d0a 0x8fc4098013115a 0x13de42e80b10ffe) (w 0x22b42fa89d50f0d 0x46c3ff88130026 0x13de058823f09ee 0x2fc44de83f50775)))))) (q (q (q (q (q (w 0x1e1a330c7671156 0x275645685f519d2 0xe4420b8bb7065d 0x26f4251849d0936) (w 0xeea555c8ad0d0a 0x21ec53a8b27082e 0x27543c38aab08c6 0x1e1a4eac6b9047e)) (q (w 0x46c45685f517ae 0x2c400984f713aa 0x340439540b190ba 0x2c9227bc0d101ee) (w 0x3dc3958ceb10fa 0x13444e249d581a2 0xfd420a87430e8e 0x127424d8391074e))) (q (q (w 0x1cac67584b9139e 0x17d406880f709ee 0x1c144a486cf115a 0x3444e78b5e874f) (w 0x1cbe3c7872e9557 0xbea3c7c2d51115 0x312c0c681910202 0x1f2c404418d8e5e)) (q (w 0x17f40764191937a 0x2b2c4e7890f002a 0x20ac3ad877b18fe 0xbee45685f51052) (w 0x20222fec4b90935 0x26f2397c8111716 0x1cc5ed47cb94ea 0xafc117822d0576)))) (q (q (q (w 0x28a40da8b490e02 0x1e3c3a24b5b83fe 0xf54310898b085e 0x204c4de8a35076e) (w 0x22b434a884f1046 0x1e3e2fc86af09ca 0x1e3c23883a714e9 0x271c0b4887d1082)) (q (w 0x17d43c3823f01a2 0x19823c7c7ff115a 0x21043ff88ad0d42 0x17b465186728cc3) (w 0x2f424c5c01501be 0x1c025afc5f90cba 0x9040064095812a 0x584194809d0196))) (q (q (w 0x254391806302da 0x128c1f08b5f0e8a 0x2dbe03989bd146a 0x17b45b9c0a713cd) (w 0x2dbc234846d0ce6 0x22dc63f80150cc2 0x1ec442089db0266 0x17d4021884f1046)) (q (w 0x21445ad87ff115a 0x1782330c23f1026 0x279c4878015014e 0x25ac4e384ab02ce) (w 0x213c41187b10ece 0x1ffc45685f50f0e 0x5b401b809896df 0xd4444582d50e8a))))) (q (q (q (q (w 0x54c3108425085e 0xe8c1c684e516de 0xedc24e805700a6 0x26f451a84a307c2) (w 0x10c428884f1046 0x2dbe24385f90d5e 0x224c268856310c5 0x117453a8ad310d2)) (q (w 0x2d6c3c7866116de 0x1c14383894912ea 0x2174428823f1026 0x2a9c15946618f0e) (w 0xafc16a81b50e8a 0xc5c18c8b49001a 0x8fc40980b104ee 0xd408e478f8d72))) (q (q (w 0xc9c5a4800d057e 0x2543a287230652 0x276c45b80d116be 0x22b42fa88411156) (w 0x20ca04ac9bd146a 0x126c1fa8417141e 0x1a544de84a3012a 0x541c94095915a)) (q (w 0x276c09988b70926 0xeec1fa84171082 0x11b443d8a75164e 0x1a8404a846308d2) (w 0x8fc40988ad0bea 0x1ae4051884f0f62 0x2c4330878f0ffe 0xb8204ac78710ba)))) (q (q (q (w 0x25244ba80d108ba 0x1c1c4e789bd10c6 0x21a43e585630e0a 0x4fc0a38a9f1156) (w 0x1e1c42e88510162 0x2502058c0950236 0xb3c16980a70416 0x2fac5a489e7157e)) (q (w 0x273c2fa8167002a 0x10c05887ff115a 0x208c3d8823f1026 0x25408d8787109e) (w 0x117422b8a748163 0x51445589bc85c3 0x5464e43938276 0x82c0b3818b8316))) (q (q (w 0x2afc2fa82cf05a6 0x22b44e78beb1692 0xb841c987ff0cc3 0x1ae405180b5017a) (w 0x1ec411f88130162 0x46c3c3884f1046 0x1daa04ac86b012a 0xb8609080b18972)) (q (w 0x1a844de8a39091d 0xe4e4e780d1115a 0x1e323c7c0b5131d 0x1df43bd878908c6) (w 0x2de23c6c2030f06 0x108e21183470862 0x3dc449855b1229 0x1c0c22e84710e56)))))))))) (w 0x25438389bd12ea 0x218c7890f06 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,131953476337832),(7,1053922586415644778),(9,1425454),(15,515043509127709532471063355532),(16,109962371203209),(21,1094477526137757831),(28,954875282531164297),(31,1049431081818857606),(32,435805674616520401644369838214),(44,1094495120404078731),(48,5760867891106229318638368031113226),(52,71334740861516989502693515),(55,7564029863616033464461),(59,1504258905759424519),(70,11678122127),(71,1094492921246490777),(74,9150666050926625734784),(75,1116971880478531599),(88,1117014218320576540),(97,10478165015062468829203),(103,15705358563),(117,117660227911766),(133,106115154051119),(135,981870484633411611),(142,55616380669045303061651592),(146,13651113095330943262770),(156,1825580289944514897476308764278790),(165,68916815309192502525001883),(166,119859250954395),(167,3383607),(171,3166841946426044148032764345832170247262806042),(172,8412710711340798935190),(186,1771099123350428139534),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(197,16616688715104353277841031299877453839),(198,74961333780850447507079302),(199,95117554827398),(200,8043645193036317261888),(207,194620672491619),(210,2089335797133173826439968242941962),(211,1058466873409495179),(215,131955757875289),(216,10847144907794660253702),(217,10847144912192706764806),(224,616564265785070719723181252782),(225,1035923583015133318),(228,14942313105852398665794),(229,1058470171944526011),(235,73450729886136376067539078),(238,9187573055373639614641),(240,1049444827861950624),(251,10994520702001000833034),(252,10994736881380184383498),(256,1058448728716075162),(257,73450730007735765633810571),(258,837765199746654346),(259,124806113878154),(263,1116992773347090489),(268,916185044975410292786373419111),(283,247603725700719154157431570448),(287,136352395354240),(290,569517102465461693255388708911),(293,1094502817254269082),(296,1819518574713471015),(297,7084382987553988771984),(299,1414216051008692274),(301,108816532174561988472799270),(305,6288294709540321106910483858055195),(309,11289668611578937106450),(310,534855084556336815274632355976),(311,282270278373146871828672757766),(313,83568722632727),(314,1121529913046163637),(319,837769598330101906),(320,1089973376620331187),(321,1089971177462849682),(322,1089973376486105234),(323,136905372303390),(326,282280554095039643588122443803),(330,66196252509633430609363084),(331,1103483076057931942),(339,11437499272096421175318),(343,1090000867967975594),(363,614054529363309102598229131288),(368,74961555263341881505079323),(381,2431072534268464524938321731746864294831259666),(407,117660630597718),(417,14794739153262386675778),(429,12619077197077225750535),(432,133605830877365),(436,14564253847),(444,183624683593798),(446,9150679553479170785427),(448,599232500034174211926862971030),(450,136903225057464),(451,193522167414857),(454,16107307089),(457,7932676463031052656666),(460,157783878352922),(462,12765628834200420565003),(463,12175328519691929477130),(467,2765590527697995379682919871000300809920127000),(469,73148720008353628869181578),(477,7748497304351115518041),(478,1630361895557636173),(492,67797402372312751034125638329052971018),(507,2028466291749516060052333485178886),(515,12470404365078758055954),(516,69823878770938177635631308),(517,12470512453668838203410),(529,599232500292500700294515146886),(534,123615100291544634567647238),(536,41210976781973880350451710579868139550),(542,576524531696156754),(543,8929066404873044705419),(545,4722780864068981317663),(552,12282405014),(576,1117020815256895700),(591,136904768413877),(601,1026942225773822109),(610,4021732510230617849890),(617,194621209395299),(618,16242262243),(619,1121529913650503862),(620,1117025764334338260),(621,16242229475),(622,1859759),(623,16712081601),(626,23623311433),(628,10552519480646496935958),(633,117269494144196338226946082),(635,5801383229890489107191505777008664),(643,66524816007216),(645,9187518998431128805529),(648,9187573047676252913815),(653,1621353597059530792),(654,1621361843598065704),(662,75264487744095128357609640),(663,74962293209714411527602344),(670,1121529913650462902),(671,569515288634114005683500318854),(672,8043618171433854951451),(673,3394610777814538207258),(674,71032730817081812624703643),(676,69520134534379144507187334),(677,200118431744044),(684,1099010266179010764),(695,119853948690462),(696,1099010815867715793),(704,5050884557557899726109563908374667),(705,183623408033806),(715,1427412408315137891014343683195429323297513487),(716,112443752355270242096021554),(718,1035937327380496551),(719,133605831139541),(720,931039717589282765552942252104),(723,837771247731761298),(725,1040450275608289415),(740,1121523865061097589),(748,3473536),(752,14351864145614343323654),(753,287236849347309189185243791398),(754,14499438098204019736582),(755,14647012050793696149510),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,3481903),(762,3514655),(763,3547451),(764,3383424),(766,120410617389210),(768,1734183115005848895502),(770,3416349),(771,3514653),(772,3383583),(776,599233709218054556912988839967),(777,2351232),(778,14499591230488700059682),(779,14794739135668052885538),(780,14295900304),(781,3539072),(782,136905506881720),(784,247616118703174372530829410332),(786,3186987),(788,3383599),(791,576486593645559822),(793,3547439),(795,1121528264047395029),(796,3186995),(798,599232500181689616621871988886),(799,19441987887311658655405553198144315410),(800,103371053648307731068239894),(801,19940752678828459972228400124432670767),(802,157788509274192),(803,963870386016215063),(805,3547447),(806,1504258906229432337),(807,3383611),(808,3947868971642804027406),(812,1693419988129865753),(813,80273610948675),(816,21270102351728653350024367597133447186),(818,3547457),(819,1094495120471548039),(820,2028448957264014187361744988487686),(821,117570471193471488694116358),(822,14647165200672710262850),(823,3318109),(824,14942313105852063088706),(825,15052993570294320398402),(826,599232499111769452597506064552),(827,80273610948709),(830,1085497266528452713),(832,1508763056686776390),(833,3481935),(834,3514703),(836,3187027),(839,1558304301117038618),(840,3449175),(841,34760602292582301121052759),(842,3514711),(844,3383643),(845,2842911),(846,3039579),(847,7342218522535402225678),(848,3514715),(851,916177787583101432530488442964),(852,80273610948638),(854,1035908187906162790),(856,4722911482202406191160),(857,3514721),(858,1089951383434608754),(860,131951194357894),(862,3383655),(863,8590688336),(864,2941056),(870,3383659),(871,3416427),(873,264948790484262715057731133471),(879,59485386955573298366970991795922845730),(880,73148646149317537614151818),(881,576509132895633425),(882,12618662935181008764995),(883,287236849716500806075570077743),(887,94907281256061970101428255),(889,1116972981198831736),(891,2892063),(892,136355885244595),(893,837771247530205330),(894,1026919683100868776),(895,2454431560583041301546289728946210),(896,8590467120),(897,3449203),(898,3408000),(899,3440768),(900,1035943925054292115),(901,73450729886136926427553966),(902,8633918497494601515146),(903,539789010548629568357031608334),(905,12618090908207934595091),(918,73148055569746315778056216),(919,104580717454782197068726298),(920,1121523865061089449),(925,8633913996085943459883),(927,73148498570829460727971887),(935,1053958323832209555),(936,93699757690744714754973746),(951,1085492868750647441),(952,599232500292505206097327055048),(966,38219726974004788258548576799542943774),(967,8486326528306117238918),(969,601707171482019217629267410998),(971,837749804301860922),(973,864771402066083904),(974,238052857880624),(976,963869287847886934),(978,981864992377716826),(979,8120926288),(981,164716107881897286110960904074880293863458),(983,133605831123122),(985,184170278240270),(987,333304857412976654),(989,1040449725516931207),(991,126449676247070),(992,12765561280206010277917),(996,13097638680886774136866),(998,200118431785004),(999,136904768725208),(1000,1441222253865246745),(1017,963872582959571002),(1038,8120926233),(1079,1094495120471548102),(1080,196819561537571),(1081,125359158403281),(1082,176473696845846),(1083,1117019161626460249),(1084,1053905541636317214),(1085,136355549216857),(1086,1288079525166702614),(1087,10552654622728702066710),(1088,2941215),(1089,3449209),(1090,3088705),(1091,1026940026482163865),(1092,70729023284839945114869776),(1093,576527280542253112),(1094,14832107600),(1095,8590655568),(1096,133606032556210),(1097,7505377983709173572520184189345890),(1098,3481959),(1099,4722884455657577693222),(1100,576527279736946744),(1101,100617260548153),(1102,1094495670428688586),(1103,837753101695549498),(1104,6308998163283954548750),(1105,3547423),(1106,576510784042164238),(1107,11142297321521979711530),(1108,828762948495417479),(1109,131956026343517),(1110,3506304),(1111,576491542320398358),(1112,13208332681419566800943),(1113,108205613165563492789141574),(1114,8412683683694915035271),(1115,1288079525166702606),(1116,1080956830509482038),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,122105197422654854925770786),(1120,11437526296992653131814),(1121,118211527385238),(1122,8929264569304701395113),(1123,986407080079843475),(1124,134704738697353),(1125,1121523864993988761),(1126,136905506832562),(1127,1121530463808848073),(1128,963850593868234838),(1129,55314591967526261657600136),(1130,13355929156955920621615),(1131,4722780858017908998166),(1132,2744448),(1133,1085473625350676640),(1134,12885958686),(1135,105563317870616),(1136,31133049948863736691679246),(1137,4722780864069048614986),(1138,74962034730073412390502447),(1139,3416379),(1140,8486484144393913065499),(1141,105565599572026),(1142,119859653386330),(1143,194072392769584),(1144,94909679945352030904270907),(1145,1292563332980850710),(1146,1292563883072208918),(1147,1876188),(1148,3247018808625449869326),(1149,2066283061724846407694),(1150,1085497268138287153),(1151,4722830383871055749134),(1152,2810191),(1153,9150548936445525671993),(1154,1040432131183337622),(1155,125359158419656),(1156,1117010367546597430),(1157,1121530462063755417),(1158,1121496924475826326),(1159,14315123807345938333762),(1160,16309330098),(1161,69521167570066619963170950),(1162,1089999759597133854),(1163,136905506963634),(1164,2892111),(1165,3416411),(1166,136905507012824),(1167,2744607),(1168,157785287868430),(1169,16644055070),(1170,16644571265),(1171,136351656714294),(1172,8929260079443331440723),(1173,136354877939814),(1174,16309330130),(1175,216198623187427350),(1176,1035930179346415643),(1177,70370824732686),(1178,16644964481),(1179,16711983288),(1180,7505377983709173572521833456820327),(1181,8929215044004330766538),(1182,1053962723422060682),(1183,102266796662930),(1184,2028404384168011861222355525255174),(1185,2170465435547780508135207559380998),(1186,113643749955256794804297784),(1187,13208332681418425950255),(1188,3416435),(1189,11142315338119445266446),(1190,9150639008432972570679),(1191,1116976274834137143),(1192,9150639005139001606187),(1193,157232243359761),(1194,990912328639144083),(1195,134156593750236),(1196,1026941125658230984),(1197,3481963),(1198,15839494325),(1199,9150675061427435962580),(1200,1414193508872806426),(1201,1089954680828477532),(1202,8043483057952845250653),(1203,35063092006408789468790858),(1204,576519580135342127),(1205,131953878859803),(1206,282280555275775397087943393298),(1207,1080969473349263407),(1208,1116998270905163831),(1209,1094495120404332698),(1210,3449191),(1211,118211594215559),(1212,1878064824006230066),(1213,1012721393541574235948121702410),(1214,864793395117564060),(1215,100615380688935),(1216,8634112159971199967296),(1217,1121523315305275561),(1218,136903694680169),(1219,75264635363109006095352008),(1220,824256599484973113),(1221,174241188978245437157980063398028028010506),(1222,8486326530506415587462),(1224,119861331779735),(1225,69955552220664109067963232467118645286),(1226,1094477526070509718),(1227,1094477526070542490),(1228,106115221528736),(1229,1085497268139327537),(1230,15839469781),(1231,102816485294234),(1232,842273747645841542),(1233,1121530462131003561),(1234,50583440990256),(1235,129207314784410),(1236,118761684787223),(1237,136905573990569),(1238,118211594494102),(1239,8154384215269987958920),(1240,4722776358816328163350),(1241,599232499111769452597506089134),(1242,120410617782426),(1243,576524531696156722),(1244,1094498968359362743),(1245,12765628834750780399645),(1246,8590688344),(1247,576519582350270546),(1248,1053963273782313164),(1249,193519952724033),(1250,7505387856700126030729720984199195),(1251,1288061931101593622),(1252,1022612225890252600466632581146),(1253,70371898548250),(1254,1099011914909311159),(1255,70370824765462),(1256,576527278864523293),(1257,8929061902373466005673),(1258,5801383230798253396584395101118488),(1259,576509136654090262),(1260,576517383058546710),(1261,576510784042164246),(1262,12618090917005437370455),(1263,1094498968963309715),(1264,100616656593031),(1265,125359158263965),(1266,9187573053174482428104),(1267,70372704010266),(1268,576493191252230170),(1269,1035946675981140168),(1270,1035946125889699929),(1271,8486331036855090684078),(1272,40379195047750879291899890658758221855),(1273,8892393620597372199057),(1274,1288077325875011610),(1275,869295345343209638),(1276,1121530463808970968),(1277,1121502422369616022),(1278,136905506963666),(1279,136905507045596),(1280,8120885328),(1281,14563672156),(1282,14832836736),(1283,1080992019110232231),(1284,12765561280205473407007),(1285,53199119357155448965939336),(1286,891425031574011810672575840326),(1287,1540287703315832914),(1288,576511335207616526),(1289,9664061455),(1290,599229175598864247485581377675),(1291,11437373169657520209951),(1292,73148646126798443791212718),(1293,360326455177199633),(1294,1121530462130938039),(1295,133597307232307),(1296,70373106712624),(1297,12507189738243388162054),(1298,1414162721943052317),(1299,134156726722611),(1300,125356876300427),(1301,66499000329218026046218262),(1302,1094492920239800467),(1303,118761684885527),(1304,819754099772031030),(1305,8590467128),(1306,8120893520),(1307,1666466566462398514),(1309,1540278906819895321),(1310,1666466560019808338),(1311,85768014356507),(1312,13318846477486608433158),(1313,1878064824006230098),(1314,259998239548003133278107533346),(1315,120960977158219),(1316,8929093428670369226921),(1317,73148646153823890047664332),(1318,75264487762133718606119112),(1319,120960976511003),(1320,9187541523578440220872),(1321,120960976576587),(1322,1288114711418036255),(1323,106115154428032),(1324,118211594018951),(1325,14462706768234112671750),(1326,110025605509579661912916011),(1327,1094477526137757862),(1328,75264598474123358255087816),(1329,1974499),(1330,1121526614914212056),(1331,175934276632641),(1332,972895730502123655),(1333,134156593627341),(1334,8929061901822569136274),(1335,1121521666105204940),(1336,1099011913835569335),(1337,950329897300754523),(1338,136355549724761),(1339,1117025764334338265),(1340,1085495067303846033),(1341,8929206035155875692742),(1342,75264598474123358187970760),(1343,1121521666105114777),(1344,123615100178952993743429642),(1345,1117010367815032890),(1346,1094495670428213395),(1347,10551803352778528759833),(1348,9187573048775831920855),(1349,8412701700842472407194),(1350,1121529911972421813),(1351,1012721393541574235948121825294),(1352,8412701696994047139994),(1353,133605831155925),(1354,995415378108162204),(1355,1288077325875011598),(1356,6368958896100904042723409526079528),(1357,1504242962169978911),(1358,8966176086144348250251),(1359,73450656099160081296490635),(1360,13355924648406880313355),(1361,1089990971155439762),(1362,1117025764669882573),(1364,1121530463137489065),(1365,6752188444895944589336),(1366,12618090910408166268950),(1367,12618090910408166268998),(1368,35737819283481),(1369,136903694680245),(1370,981904030141407378),(1371,8634067138825179275468),(1372,9187577556774378307793),(1373,2066283061724846432270),(1374,2974031),(1375,70372703944730),(1376,15772074038),(1377,120960977551507),(1378,869291496448458905),(1379,3506241),(1380,70427603630808318149271692),(1381,1288079523287638030),(1382,1026941125658214554),(1383,69823878784448976383066262),(1384,114912589840528),(1385,8966144560948835467414),(1386,6899906535768877908119),(1387,98416425255046),(1388,8966135548799832473746),(1389,1035946125889290374),(1390,8486488680432355401862),(1391,1094498968963571890),(1392,1094498968963571893),(1393,73450582456316567458594962),(1394,599232499111764944048062873734),(1395,13651113095330943262802),(1396,15369437304),(1397,1878064824006098994),(1398,576487143736950822),(1399,11437499272096421175334),(1400,29922832695026112912244742),(1401,128107534688406),(1402,599232499111764944048062873743),(1403,1089992620221554834),(1404,310374242997661995263858782818334399471755),(1405,8634058074443668545626),(1406,1121529913046163639),(1407,1504258906229702670),(1408,70371898548246),(1409,990912328102273203),(1410,1121530463204548777),(1411,12323506031598225670158),(1412,105557411618831),(1413,163425616307353245215308726278),(1414,1089970077414260850),(1415,837768498281513018),(1416,98967590600734),(1417,864790096045736000),(1418,1035945574924869696),(1419,995415378779332754),(1420,16376365229),(1421,9150571464888822374555),(1422,1089998668676251814),(1423,833262149740863630),(1424,134156727500975),(1425,1116978479696125980),(1426,1117012564556595289),(1428,194068768497678),(1429,1504261105521393734),(1430,1504261105521393678),(1431,8966153565944704819334),(1432,8486321992267675230262),(1433,963872585039691799),(1434,7969961829223346929810),(1435,9187577558973266985127),(1436,1058466873409249419),(1437,4362534960),(1438,73148055830957293189120047),(1439,891425031574011810672575963208),(1440,1085466478122246174),(1441,132506923532469),(1442,576519582283071502),(1443,914332989407846546),(1444,532536),(1445,75264635322574957832405161),(1446,16107659292),(1447,6174736449),(1448,8892393620597372297385),(1449,100953939833753197487767566),(1450,8120705049),(1451,1049465171511795922),(1452,83571004612638),(1453,564557181948496926605052485663),(1454,8929061902373466046630),(1455,70376864882713),(1456,1121514518809747640),(1457,75263159357832243644145800),(1458,131949985652758),(1459,73146875099735434166681735),(1460,21475369016),(1461,120406858768467),(1462,13208386729564038815782),(1464,13208337187767973240879),(1465,576493189641461779),(1466,7121276478999942758446),(1467,174244678769698794867704234960512153305119),(1469,136905507012792),(1470,9187573055373639614631),(1471,75264635363083714307678358),(1473,106114416181278),(1474,1099011915244781735),(1475,1558304301049438237),(1476,1116991675178483832),(1477,1558304301049856026),(1478,1630361895557619754),(1479,968375087236792473),(1480,13651113095330339184727),(1481,124806650757288),(1482,1026919682631073959),(1483,1099011914909573335),(1484,123615100178952994481725446),(1485,1012654900665982928595003260938),(1486,1932092074401251350),(1487,1121521114201645228),(1488,70373710807054),(1489,616567892008974100318041473176),(1490,15385066493217536729117),(1491,1026919682631098536),(1492,1035926881885814886),(1493,10552519480646496935950),(1494,287236849716500806075570118703),(1495,9150620988537844391975),(1496,1094502817254269129),(1497,579421830598376856809151651854),(1498,1094495120404390089),(1499,12322888959833321889823),(1500,11437373169657520111647),(1501,1441222253865263129),(1502,11437247068317056942099),(1504,134703060787329),(1505,157233317142550),(1506,16711983320),(1507,8855301948225745174700),(1508,136355549028417),(1510,86446830160559465074343983),(1511,29058670648),(1512,175929981149209),(1513,6863017558368784269427),(1514,1914089222441812010),(1516,16616688732437931716369072554770653190),(1519,1288079525166833695),(1520,13208337187768711651403),(1521,8966135553199758000274),(1522,117570471175457090184601610),(1523,12416188481),(1524,14362730582),(1525,532528),(1526,3948017612969421807630),(1527,117660629778488),(1529,97315369525304),(1530,117660630130774),(1531,576523978181894170),(1532,122406174417886809864421391),(1533,70374851739677),(1534,1292596318933803034),(1535,1288059732078215175),(1536,11142099159290017587238),(1537,950361788171845811),(1538,963870386016665623),(1540,1292559484488859662),(1541,3948017612971300962330),(1542,1414189110826254383),(1543,8892294512816187121750),(1544,1515585),(1546,65289410679054060817121425),(1547,828762948696719399),(1549,1121523314298642585),(1550,576519582752784426),(1551,4722884455657577725994),(1552,1825580289944514910987658006249487),(1553,616566683599825468032627966121),(1554,864786794557210646),(1555,70373106638865),(1556,576508586428194830),(1557,9187577548526832779416),(1558,100059182391311),(1560,1288077325338140697),(1561,136903694655641),(1562,9187573047676253159636),(1563,10552618574133829296142),(1564,1121496924475826199),(1565,8892357563211104788625),(1566,614091405253595979141523824671),(1567,599233706930532178887803527199),(1568,1116992771736477726),(1569,576510785921212441),(1570,15369650290),(1571,409863304178425887),(1572,583945811312721826065770396177569878876174),(1573,828762946549137542),(1574,864770297587687439),(1575,83021718216735),(1576,1080983767805583387),(1577,13466420430076284846086),(1578,125356876300442),(1580,481935189988319246),(1582,15052993575241854238749),(1583,1053962168162811971),(1584,79169199661086),(1585,1950108668511100942),(1586,98414881103898),(1588,837748699890663471),(1591,576519580135317530),(1592,70730203804382178371297306),(1593,1693423836756484184),(1594,6491118844266153752437046743785486),(1595,21475369008),(1596,968375087236587571),(1597,1121528813870317752),(1598,8043744286519219970071),(1599,70374851715098),(1602,6863008500583537827867),(1603,55617266144289887205113992),(1605,1053928080819183644),(1606,9187564034427402395801),(1607,1121528812796190873),(1608,8120705079),(1609,118477903405421912725274630),(1610,1094492919233421465),(1611,36835720118286),(1612,824242854582894622),(1613,1612345298024849446),(1615,136351656189982),(1616,1121530463137374361),(1617,8590647369),(1618,70376865103959),(1619,9003105606937009922230),(1621,1121529914052772009),(1622,105564726624314),(1623,156546505898354161178027518096747805097990),(1625,12765628834200420605963),(1627,108203104088588605979025455),(1628,846821717517667809981486530647),(1629,10552591510754891882543),(1630,1288061931101593614),(1631,128655813443690),(1632,576527280542244920),(1634,10552519497145681395759),(1636,15235293352),(1640,1080992565912002603),(1643,532378296750379157181982376025),(1644,102258474082319),(1645,109412029912708484048576559),(1647,10552519497145412608024),(1649,131956831084615),(1652,10552618593931682504735),(1654,12987624852550709149788),(1655,6789212565475876470904),(1656,986358692977041433),(1657,75264598415575460902961320),(1659,9003105606939157668054),(1660,75264598406561664846864536),(1665,1117012018358452376),(1667,1022435325195247754),(1668,133050571571281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c4254831b0e95 0x1caa218c78d0efa 0x75c32e80f717a2 0x9e418781ff0bf2) (w 0x8fc3c687770862 0x1d345bb87688863 0x220c25486e518e6 0x30fc23189bd0d2a)) (q (w 0x2cf445687070e7e 0x27443ab478d8026 0x1d845ad47cb900e 0x20b45ad498f8952) (w 0x1f2c4c789bd08c6 0x80c11f855b0f1a 0x5f40bf857e8f1b 0xd5c33985ed0f97))) (q (q (w 0x2ab455780e501be 0xc6c3c6435787fe 0x4a3c6c431012a 0x156c41f8b5b16ee) (w 0x1e8c41c881b012a 0x80c421883d1076 0x20a4218823f1012 0x29dc449478d8f1a)) (q (w 0x2c0429a80d10a8e 0x12a43b484d1072e 0x24e43b449d18946 0x117423881230e5a) (w 0x1b3c4e889bd0726 0x1cfc61f89750e06 0x1cb600987070e0a 0x1cfe254898f0ead)))) (q (q (q (w 0x1d8c3b489390ec9 0x117423881230e52 0x1c0c39f89bd0726 0x1cb42ad870712ea) (w 0x10c404a823f0ab6 0x26a394c31b0f1a 0x313c0eb472d806a 0xc3c0ff80130e7f)) (q (w 0x1ca6218872904f2 0x3444498aa315b5 0x24e641e88431602 0x2542ad861109a2) (w 0x1c0c4ba88430012 0x1ca418d883d0e0e 0x2d6a308c4310f1a 0x10c430887c71076))) (q (q (w 0x1846394823f1012 0x75c16a80f70e79 0x20ec3088b5b1692 0x10c43c687291012) (w 0x32944684431847e 0x9dc386461192ca 0x632308c6110e53 0xc6c308478d9226)) (q (w 0x156c218823f0f1a 0x10c604a855f012a 0x27743fd8bdf0f05 0x165e2cb88b68c23) (w 0x217c40087b50f12 0x1a5437285f50c22 0x1c1c4418c73115a 0x4c11f832f08c6))))) (q (q (q (q (w 0x2d7c66f46118862 0x22b42fa8013184a 0x1fbc4ed87768f8f 0x34407b87c692cb) (w 0x2411f8ae50f8f 0x18462188611131f 0x1ed41af836f07ed 0x217c556844b0892)) (q (w 0x108c56d435f955a 0x27462ad80948847 0x20043da898b116d 0x22b434a85f506ae) (w 0x129c25287070e06 0x157c04a48b7937a 0x1e52308c6111473 0x2a9e0bd817d13d2))) (q (q (w 0x1224553835b07ed 0x112c224836f0916 0x33641ef43f7865e 0x12263fe8359072e) (w 0x122e40889f10eed 0x1eb441085970f09 0x2f8c12c848912d2 0x17d406785750012)) (q (w 0x1a14383888318e6 0x4c1978463115a 0xd6c09a86688913 0x9644f48ca3072e) (w 0x1fec42d81f117c6 0x2424487a9103e 0x1a5434280cf0086 0x1c1c4418c73115a)))) (q (q (q (w 0x118c4de84a7094a 0xd6e11f8013065e 0x28cc38082cf117d 0x1e5427284898ce2) (w 0x1acc00987ef0fe2 0x1c1c4418c73115a 0x8fc4de84a7094a 0x27c64b48cba8b2f)) (q (w 0x165c3e3898d04b2 0x10c400988ad0bea 0x13045954597847e 0x22b434287fd137e) (w 0x2a9e4df87848f8f 0x9641a989f10f8d 0xeec4c6845907ea 0xd6c22e847113aa))) (q (q (w 0x4c45685f50c22 0xd6c2cb823f0862 0x2542af84310c22 0xdbc31f435b93a2) (w 0xffc557857f087a 0x1c1c38188ad0d2a 0x18463848ada8b2f 0x165c197863f81f2)) (q (w 0x132426684a5094e 0x8fc2fc86af053a 0x134405187f10fee 0x224a2cbc7fb0ffa) (w 0x11742388a8313aa 0x25d445685f50b2e 0x13443cb87070e06 0x165e40087fb0ffa)))))) (q (q (q (q (q (w 0x17d44ee8bdf0f11 0x4c4568695065e 0x8fc218835b0b2e 0x178409b839c93e3) (w 0x2abc00e836f121e 0x24a442d80a3155a 0x27c43d486ad10be 0x1a8434a832f0dca)) (q (w 0x13341ad8597115a 0x129c25286f518e6 0x8fc2fc86af0992 0x18fc0c641378862) (w 0x4de11f835b026e 0x275422c83810775 0x11742318471065e 0x8fc45685f5026e))) (q (q (w 0x1c242c641378862 0x33c3cb839d84f6 0xe745ef86a88b2f 0x22b42cb85f5019e) (w 0x10c41ad81370026 0x122209bca3913a2 0x151c4af84251946 0xedc0f884d10a6e)) (q (w 0x223c41f86cf0946 0x206c2ad8705137a 0x20f441d87a31072 0xd6e23188430fea) (w 0xd6c1cec55f0025 0x25411f8809065e 0x1226218813706b7 0x1c0c4ba89390ef9)))) (q (q (q (w 0x156c41f84d10e0e 0x210c41e80950026 0x4dc2448a390c7e 0xb4c118828c8913) (w 0x1c044b48305059e 0x156c41f81f11466 0x1fd441c861b0bee 0x202414e839d0aea)) (q (w 0x165e11f8095051b 0x4de21881370912 0x224a218c55b1021 0x122626889750e06) (w 0x1c0c36782191021 0x1c1c382855b0946 0x18fe4078815137a 0xcfc26885ef07b1))) (q (q (w 0x1e22449c57f02fe 0x224e4498835176e 0x1e0c3b1808b1891 0x224c3d4881f105e) (w 0x10c02e830f04b2 0x224e1c88685090e 0x224a49cc1850e19 0xc6c1fa8421084a)) (q (w 0x1c9439687469127 0x5fc19f87aa8e5b 0xdb4396857f0afa 0x8d4449840d06a2) (w 0x964380822f0462 0x15c02e8053061e 0xb4c16a89391452 0x31cc1fa874f059e))))) (q (q (q (q (w 0x127455288f71466 0xf8437a87030936 0x22b438384a3076e 0x18fc4de888f0bf2) (w 0x8fc04a81370026 0x1c1a3a7c0950ab6 0x1cdc21880f70912 0x11744078815100e)) (q (w 0x13442ad88308913 0xb3c27986890d4e 0x197438183310b5e 0x20ac38085f90e0e) (w 0x121c417879f106a 0x1d0a344c46908c6 0x15f42688259171e 0xcc415f85af087a))) (q (q (w 0x1c1c38185f90cba 0xb9401b826c8f3f 0x258c6848a29120e 0x9b625c84a310aa) (w 0x1e7c4248af910ed 0x128c25c86bf04da 0x128424e83f50866 0x9b62ad847108ba)) (q (w 0x15f44af856b0e59 0x23dc1fa840d1452 0xf842b9472d8936 0x12542ea86bf16ae) (w 0x8d42d7872d0946 0x9643808331045e 0x15c02e8053061e 0x1c1c32e870304da)))) (q (q (q (w 0x1224344878d0bf2 0x117423184710026 0x25409b823f0e9e 0x1d0a136c0950abe) (w 0x8663a087470432 0x122606880f70c81 0x122424ac70915c9 0x28cc1fa82d50432)) (q (w 0x18fc4de84a30936 0x1c0c4568695026e 0x156c38286cf0e0e 0x86611f826d012a) (w 0x2b9407b83a710ed 0x1174463823f031a 0xeec25c84f6874f 0x118c19784710936))) (q (q (w 0x11c41d3832e8913 0x9b411f821908c6 0x86604a855f026e 0x156c38680590405) (w 0x2222101c279132e 0x9645098229046a 0xaec15b81a10a7e 0xafc30d86330026)) (q (w 0x15c0298b151466 0x11240688447093a 0x10544568695065e 0x126c1fa823f0406) (w 0x6144c48a3280a7 0x14c3cd826d8302 0x11242ad83e101a2 0x22b42318695111e))))))) (q (q (q (q (q (q (w 0xfd420d8415065e 0x4dc10c82030936 0x1222029c23f012a 0x17d4231832f082a) (w 0x14c25188ad137a 0x4dc10c80950406 0x14e04a855f047e 0xe62948039071d)) (q (w 0x11c41dd89d5065d 0xd5c3a5413788c6 0x1b943b4875b0ec6 0x262a10cc4a50952) (w 0x20a44e781670956 0x206c3d1877d0eba 0x22b434a85f50432 0x223c1db87070e06))) (q (q (w 0x2aac2114219937a 0xb5410c8441071f 0x17e437a8c731466 0x46c021813f0322) (w 0x129465983568433 0x31fc34a86a10e06 0x1c1c4de83ff0d52 0x196c35688d1115a)) (q (w 0x1e940c686b50cee 0x46c11f8219001e 0x86604a855b00a6 0x8fc0c8889b1465) (w 0x86405d80b50276 0x634468419180a6 0x1a84054848e8433 0x22b417d84a9139e)))) (q (q (q (w 0x20a440c875b0ef6 0x86409f838f05f7 0x14c08d823f053a 0x11b4234847108c6) (w 0x115c17d43578322 0xd5c05a80bd0276 0x1174029811b053a 0x11b4234847108c6)) (q (w 0x344136413b8322 0x51c354879b139e 0x46c11f813b028a 0x2e2c65c413b80a6) (w 0x22dc3c4419187fe 0xd7c372819110be 0x10c08d832f06b6 0x1a8434a805302a2))) (q (q (w 0x26f444783b7115a 0x8fc2fc86f518e6 0x157c4c741918276 0x4ec0298151012a) (w 0x157c57241518322 0x46c136caab0323 0x14c0a8846308e2 0x26320a8c13b012a)) (q (w 0x2ec05a82fb8abe 0x156c029809502a2 0xfd44e04151812a 0xd5e45686950892) (w 0x3e0078c6f0f2d 0x2a941ab80d10321 0x54404a89bd0946 0x64609d823f065e))))) (q (q (q (q (w 0x26f42518aa51381 0x2540298191017a 0x2d7c612419182a2 0x20521abc0d11556) (w 0x204440787ef19b6 0x8fc1ab8ae486b7 0x1e3c2af84410236 0x6442af813b00a6)) (q (w 0x231c1364191812a 0x11742318471065e 0x14c08d823f0322 0x156c0a8813b012a) (w 0x94c385413b812a 0xd4429480390ae6 0x12a44df4151879e 0x11c45928b230e86))) (q (q (w 0x114c0a883e1111e 0xbec0a580f71322 0x174c54f83190ba2 0x16c028813f0536) (w 0x2f4277841f031a 0x26e44e687af07ea 0x14c04a823f04f2 0x2f3209fc0cf0276)) (q (w 0xaec29f824512d2 0x122c51982bf0026 0x15412c83f701a2 0x3c5f1804300a2) (w 0x1a4408d8c7f019e 0x1764341861b1146 0xa344de888f07c2 0x4c383888318e6)))) (q (q (q (w 0x33020a5c32f08c6 0x2f42c5858f1136 0x33c0a580bb016a 0x25411f855f065e) (w 0x52e09f813b00a6 0x337c44381c30231 0x154c0ae815b0576 0x28cc2eb82bf05aa)) (q (w 0x263456d848b0df2 0x128c47b814d06ae 0x46c30d89bd1146 0x11042cb80950026) (w 0x4ec11f8053027e 0x31943e341518296 0xd4c09b83f505f6 0x275404a845d08b2))) (q (q (w 0x52c238861b1146 0x8fc2cb80530236 0x157c0a8813b027e 0x118c515413f812a) (w 0x125c10c86a901a2 0x8fc4dc814703ae 0x4ec09f80cf00a6 0xbec58d832a8297)) (q (w 0x12641fa844901a2 0x128c007805b0282 0x46c38389bd0d22 0x14c09f836108c6) (w 0x33c09d823f012a 0x8fc0a58013065e 0x2ec05e858c801f 0x11c45f587368297)))))) (q (q (q (q (q (w 0x15cc07b822f137a 0x173c0ac8bb1176a 0x126425184b5120e 0x2e5c496818500b6) (w 0x8fc007841515be 0x33c09f814b012a 0x2542af80530276 0x1a3c3c2400f93a2)) (q (w 0x20442688b8c80a7 0x305a02dc8151012 0x79c198822b057e 0x32ba09dc277061e) (w 0xc6c61e413f8806 0x546007878b108a 0x5440adcbdf1005 0x1e2c42288ad0bea))) (q (q (w 0x2eda0a8c00f0faa 0x57641b8a150722 0x15fc268855b10cd 0x2b6c4c683f504b2) (w 0x1bcc0ae8bc301a2 0x22b434285f510da 0x21843ea87070e06 0x97c1fc857c82bb)) (q (w 0xb5c1d88673051e 0x2edc6148ca312f6 0x215c41387b901b2 0x22c38387030d0a) (w 0x63645685f51786 0x2394115825f0349 0x18cc42b882712a2 0x156c40187d50c36)))) (q (q (q (w 0x59c380812b0462 0x17d40ae88030116 0x205c3c58095115a 0x1f543798043047e) (w 0x544007886d10c2 0x56c39f87d48087 0x1f543c588ad0bea 0x56e00788450086)) (q (w 0x8c454c855b12a1 0x17dc5a48701039a 0x15d43ea88570c36 0x10c0ad82031006) (w 0x8fc40b8095053a 0x10e04a855f001e 0x1d24077808b0275 0x1e2c489883719e2))) (q (q (w 0x17e432e81510086 0x205c3ea861b0c66 0xcba09dc23f001e 0x734118818d15ba) (w 0x2d2438080d1025e 0x200c0458b0102ce 0xa7445685f50276 0x10c11f88170f16)) (q (w 0x3c43688610faa 0x310c3a4413b82a2 0x5464898549106e 0x5444018c470fa9) (w 0x8fc40b8043108a 0x2b4a0a8c00f0f16 0xb843db415b81f2 0x22c0ad883706b2))))) (q (q (q (q (w 0x200c24d84a10722 0x4ec0a882030836 0x218442c80950faa 0x157c021800f0f16) (w 0xbc22c4043812a 0x9ec20c858c8277 0x5761d1849882a3 0x12720c6c0f915b9)) (q (w 0x28b20c8c3a3028e 0x70e26a81871a0e 0x30120aec15d1381 0x6a4460420384e6) (w 0xd2c20889c0848b 0x65c17c893684a7 0x21441a8426d833a 0xa364b887d884e7))) (q (q (w 0x1162147c3c10751 0x1df2012c029004a 0x4cc247429b954e 0xb8643e869b05af) (w 0x150a17dc1330725 0xd5e0f88397147e 0xd7e5dd80d710e9 0x303429c8a1f0919)) (q (w 0x1a64327839703e2 0x2ca4265438f8d9a 0x1a3a1c9c3e700fa 0x6a431743a78d36) (w 0xf9c32289528753 0xfde29387308777 0xa6a204c92d0811 0x106413f441185ae)))) (q (q (q (w 0x218c6688c0a88a7 0x23402f448985fa 0x2361748b8e80bf 0x2b22245cbc5130d) (w 0x161224bc3c7079a 0x161a277c5c30a06 0x1a8c26785f70dde 0x4cc1cb868f0da6)) (q (w 0x161c176845289ef 0x14fe50e85c70b0a 0x1d92277c4ef08a9 0x1c1448d89bf0f82) (w 0x162e4be85728a93 0x1e1422b80d109d1 0x28fc2a4868f07ea 0x22b42fa87051236))) (q (q (w 0x15265e4881289d3 0x13a22cbc3651169 0x43c63884e9924a 0xfd42af829b0026) (w 0x167c25f834513d6 0x2494251855d019e 0x18bc27488408c5f 0x2dc2c644e98946)) (q (w 0x21fa2c6c45715b2 0x115c2c680d1026e 0x1574067841107ea 0x22b448d85f5137a) (w 0x249417e84a30e0a 0x45c07b87de826f 0xdc19882bf0592 0x2c941f3871d02da)))))))) (q (q (q (q (q (q (q (w 0x186c4de86bf0cca 0x20ec4f188450946 0x249409b862f9012 0x33c2c6413789d2) (w 0xfd422b840901ee 0x246c3598ced0822 0x128c17e8705115a 0x13a449284bb097a)) (q (w 0x4de09b8841026e 0x1a3c1e98bab0f09 0x17d435984910996 0x28fc38288ad1236) (w 0x19845b989ce8813 0xb545554411821e 0x276c3c58c410662 0xfd422b80d112ca))) (q (q (w 0x186c48d8665091e 0x28fc17e84410e0a 0x13a61a28a948977 0x211440484110ef9) (w 0x12ec40d88390f46 0x4a208c9250946 0xbec3c344bb8ac6 0xb3c2f442fb8ab6)) (q (w 0x128c17d862e8b1b 0x4de09b8411124a 0x1d9a17dc0fb14d1 0x104645686a10f82) (w 0x159424b805f031d 0xf340bb82f90b56 0x63e170878680bf 0x1df4476810f11ad)))) (q (q (q (w 0x40c050838d031e 0x140c22c80d1020e 0x17c17485a7122e 0xa6419582150426) (w 0x10cc25f83c7079a 0x147c27783f50832 0x170c30e828f1356 0x4dc0a684a30b36)) (q (w 0xd5c3c2405f85fa 0x7c5098bb30efa 0xcac0bb8013042a 0xf1c1e682e90abe) (w 0x12fc12c85a70522 0x122c2cf85870832 0x128c02f80cf13d6 0x13a42cd89ab0c3a))) (q (q (w 0x1bea02fc2fd026e 0x33c5ab85870832 0x17c4f1852115e6 0x170c5e2861d05fa) (w 0x122a02fc1370b36 0x15842cd84e90ab6 0x41e2ef88128207 0x2bcc42080d1031d)) (q (w 0xfd408189e30a4a 0x128c02f856116ae 0x4dc2cd85c3178a 0x33142ed861280bf) (w 0x40e20482fd108a 0x176c49184f7197d 0x9fc11f85db108a 0x161420c8587063e))))) (q (q (q (q (w 0x157c009855d019e 0x4de251805f05fa 0x17dc5e681f1060d 0x28fc24786a31146) (w 0x128c081414d85fa 0x27ac2298b208207 0x8fc08180130aca 0x4dc18f82fd126a)) (q (w 0x114c2c2410380be 0x4de2b280cf1642 0x17c19284e90205 0x63e2ed8b888207) (w 0xbf4147c5db12a1 0xbe62ed884485c3 0x1042081c5d30205 0x27ac1fa8841126a))) (q (q (w 0x128c2ad84e90ac2 0x40e02f83250206 0x14fa085c5db0215 0x40c2cd89ab1992) (w 0x280a02fc2fd00be 0x40e251805f124a 0x302a1abca0500bd 0xb843b588670252)) (q (w 0x128c2af83570bb6 0x102649a89bc86af 0x17c22e84a306ae 0xd5c192810286af) (w 0x128c2ad84088207 0x40e081805f08ba 0x40c42285db1409 0x2840a6410380be)))) (q (q (q (w 0x4c15d802102ee 0x9fc2e082150abe 0x264420c858b0656 0x161412c829307ea) (w 0x128c2ae80cf122e 0x166c23b847b05fa 0x12fc1e683cb078e 0x8602f8103086e)) (q (w 0x13220a6c38f0d5d 0x534431427f820e 0x95c513848e829b 0x1a6435b85f7147e) (w 0x322c24642578d5e 0x33c2c283f50f82 0x1a640a680130aca 0x1174010827f0d5e))) (q (q (w 0x128c02f81030b36 0x53609489c88043 0xd5e3b381290911 0xb8c067851116fd) (w 0x137c18f81370aca 0x2d2c06741378b36 0xd5c09b8012871f 0xbf4251802109be)) (q (w 0x331400940218206 0x1adc45182fd0abe 0x128c22e88ed0992 0x8409bc84100be) (w 0x102626f884086af 0x86081802106ae 0x12344068bcf0d45 0xfd415f8397064a)))))) (q (q (q (q (q (w 0x20ec4968937109a 0x11dc251802113c6 0x9fa010c05f0206 0x166c22e855b04ae) (w 0x5360a6876684af 0x31448d896d05ad 0xf940aa80c30c16 0x213c3b3874519d2)) (q (w 0x1abc51f84c70f0e 0xbf42ba814d0c06 0x110412b84df0976 0x30e23d859b08ba) (w 0x10dc25f83af026e 0x17c08184a30042 0x12fc1d780c30812 0x17c08184370946))) (q (q (w 0x156c13940c38042 0x11dc01080c3097a 0x8602f84370206 0x1ddc02fcba50e09) (w 0x75a061c8110eae 0x15ca062c9950276 0xea2081c52f03c2 0x6a438a41378116)) (q (w 0xe5c1c9413b8e3e 0x59a0a6c8110e32 0x11a44b64155874e 0x11641fa869e83c3) (w 0x3ec4ca425788ae 0xe5c43141bf837e 0x23bc0a6427387be 0x35c5e1414d8996)))) (q (q (q (w 0xd5e164899285af 0xe4e219843713d5 0xe9e219843b14e1 0x102642e81a90fd1) (w 0x21743f481370f0d 0x2a344d58ba2826f 0x1dd2208c4330876 0x10ee45686a11376)) (q (w 0x132c26483e303c1 0x1a841c3868f015a 0x26fc2fc88ad0d5e 0x1fdc25184411006) (w 0x16120f0c8eb0ffa 0xe1e3fe80cf14e6 0x114e3ba8cd918b1 0x1cd435b82c7179d))) (q (q (w 0x128c22e847b0992 0x123e2b280128913 0x1f5c24489f90ffd 0xe1c2cd88eb0fde) (w 0x128c47581e10b36 0x78601087f50aea 0x1dd445686a1170d 0x176c3fe87f50eaa)) (q (w 0x78419280211006 0x122626f87fe870f 0x78601081e1070e 0x841c3c55b0ffd) (w 0x2f0a0f0c1e1092f 0x30c40444c791ea 0x1d5c5f688108187 0x219c02f878a89df))))) (q (q (q (q (w 0x26ec3b3405f8ed6 0x218c382891b0f0e 0x157427bc841124a 0x15743f445038946) (w 0x14fe33e83568a5f 0x26fc4de83f513d9 0x29c23486688b17 0x145c26480890106)) (q (w 0x1acc11488c10552 0x198c314814f06ae 0x6a419a865d0cbe 0x162c3f3414f8592) (w 0x14fc30645178fbe 0x6a40a78acb045e 0x1d943c2885b0116 0x17c2c587ad1096))) (q (q (w 0x197c198405f98be 0x15cc28a83570a7f 0xb240d4814f045e 0x20e43d18845107a) (w 0x317c28b80c300be 0x13a4492855f0026 0xf2c1e383af0946 0x140c067859f097e)) (q (w 0x26ba02fc4a309ee 0x11641b58023004a 0x17c415480d11406 0x53c117896f0a7e) (w 0x208c42e82c90352 0x128c435884f0f62 0x1fa42748925075e 0x158c25f80130ab6)))) (q (q (q (w 0x13a402f85610726 0x8c2ad88128047 0xc540f0831b00be 0x15bc3c2402383c2) (w 0x17e0ed81dc804b 0xeea061c4ef1011 0x8b4039870f18a2 0x30a0a7c10716fa)) (q (w 0xafc58f833100e6 0xa6c35b8665029e 0x17c083838d04fe 0x2b240ef8b7a8187) (w 0x5dc02f80c30142 0xf3422e847b0dfa 0xc64184834d078e 0x16141fa84bf0916))) (q (q (w 0x33c590859f04ea 0x784251855f0aca 0x30e01184e90b36 0x20220a7c4370821) (w 0x41c1c689a5029a 0x2d445bd41dd92de 0x33c48b86fd0a4e 0x2840ee429b8aba)) (q (w 0x2dec22e8bc703be 0x4c2cd85231356 0xc5c006435782ee 0xd5c2b343bb8632) (w 0xf1c1e6829b0776 0x12fc2ea83170632 0x784251826d029e 0x33ca061c0c30046))))))) (q (q (q (q (q (q (w 0xbbc18c814f9726 0x11ec5e2861d1356 0x8c2cd81e10186 0x25bc4d288128187) (w 0x1dda136cac908ba 0x1adc404875718c6 0x25bc509827f134a 0x9b45bd81df0142)) (q (w 0x11ec0bb855b00be 0xf345c989ab08ba 0x12fc18b8319078e 0x158c00984e90726) (w 0x15842cd81e10946 0xc5401180c30a7a 0x8e0f0831b03c2 0x1ff440185dd0875))) (q (q (w 0x1fd425187ef0eaa 0x157400740c38042 0x11e444f41e185f6 0x200c3f785dd03c2) (w 0x1fe406189e30ffe 0x30e01180210946 0x298c0f0c5d31399 0x7740a68b2484db)) (q (w 0x5dc050838d12de 0x76c0ef82e5124a 0xc645c2800b14be 0x86400985d3062e) (w 0x128c2208565037e 0xf341e3834d04f2 0x30c13683a7097e 0x33c0f0414d8046)))) (q (q (q (w 0x53601180c3029a 0x5440e1850d15b5 0x241be841901de 0xc6c011814d000a) (w 0x841c380c38186 0x31407d8094829b 0x75a062c549090a 0x32545c782e5000e)) (q (w 0xd342b180c501ee 0x9e42748561097e 0x30c2ad8319074e 0x53418d8023029a) (w 0x3162ed823e8187 0x8401180c31006 0x4a061c0c3062a 0x1d543fa856508a6))) (q (q (w 0x299c30e414d8042 0x238c351845d0cca 0x33c2c283f5091a 0x1fbc2cd84a3029a) (w 0x23ac3fa87fd072e 0x245a0a6c0210186 0x148457980cf055a 0x278c537861d0b86)) (q (w 0x166c011814d097a 0x125c01087f90186 0x18744c882b6829b 0x9e45388319173e) (w 0x33a0a8c59b15fa 0x12240a641c38ac6 0x8401180c302a2 0x30e26f88688047))))) (q (q (q (q (w 0x29820a6c5df1029 0x80c3b9415191ee 0x233c0a841dd8c8e 0x1a041ef41df8b36) (w 0x4a42a141e186b2 0x86603d81688407 0xf72136ca430c15 0x11bc339427f9352)) (q (w 0xa5c2e3429b88d6 0x155c034429785ba 0xd361048b0c80d3 0xd5e1f184a70995) (w 0x7fc0a38ad50459 0xdf606985ec83ff 0x19a21c3cc0902d1 0x18421d3c429015a))) (q (q (w 0x18cc63a43c7800a 0x281c15d43cd8cca 0xba422c85cb06fe 0xbac586437f88f6) (w 0x43405042eb85e2 0xbc6036816182c2 0x1322208c1f113d1 0x30c436443b88e2)) (q (w 0x2d418740c38bb6 0x1a74249445384ee 0x3c40b44858afe 0x2bfc48089dc892f) (w 0x1444544861c897f 0xfbc1f68a5089d3 0x13de34a8aae89df 0x1e2a281c3ff0925)))) (q (q (q (w 0x314c2a5450d850e 0x1ec49082188a23 0x14fe2ef8b128a2f 0x204440a86430fb1) (w 0x177c4058805101e 0x65c0cd853e8a87 0xc6429f4549833a 0x162e293856f862e)) (q (w 0x2e9a2cfc5df101d 0x80c3ab45ab8532 0x177c40842038bbe 0x177614c853e8b83) (w 0x1f621adc5df06b5 0x9943ff46038bbe 0x171c58c85dc8c23 0xbbc2e645dd9356))) (q (q (w 0x59c46e42ef9782 0xb9c16e853e8c53 0x1a8434745438a86 0x1d5c02d81290daa) (w 0x29bc01084bd0bbe 0x128c4768549124a 0x1212010c5c103e2 0x152a02dc40504d2)) (q (w 0x7b428844858db2 0x177c40541f583ea 0x16e09a805a8a23 0x290209ac5df0ead) (w 0x5c0bc833d0806 0x8942238a0d0106 0x18cc34889751176 0x7c41ad86d70da2)))))) (q (q (q (q (q (w 0xbf428889250b52 0xd642e0814d09a2 0x166c67b40178b3e 0x11744768693029a) (w 0x292a1adcbf5124a 0x169a2e7c59b0b9e 0xa4405f853f05ce 0xa4649289170b0a)) (q (w 0x16a42e282bf0a86 0x298c2ad855d124a 0x23ac083855f0026 0x156c2ea8a4a8a87) (w 0x1d4430145a7820e 0xfd422386970c96 0x245c2c289cd04b2 0x17142a182bf0b4e))) (q (q (w 0x249422e85550b9e 0xd642af8a630ab6 0x41c2ae859f17ea 0x2494582856e8b0b) (w 0x166c2e98a4a8adf 0x41c2ad89250ade 0x173e10a85428b4f 0x169c47580170b36)) (q (w 0xd6c2c28573045e 0xdb41c4847717ea 0x249422e8345068e 0x17042ae859f14c6) (w 0x41c2af80130ab6 0x2c642b48542802f 0x152408389070bae 0x29bc0108a6a8a87)))) (q (q (q (w 0x1524492854306b6 0x17042ae859f14c6 0x41c2af80130ab6 0x27bc301402191d6) (w 0x2eb4373857304b2 0x16fc1a8814d0aa6 0x163c2d1859b0b76 0x152449288eb0042)) (q (w 0x156c2e0855d0b3e 0x5c083855f0026 0x2241aa86688043 0x89411484ff03e6) (w 0x1b441fd863312ea 0xe5c29a89670dae 0x444a1435589a2 0x2c243cd81c502ea))) (q (q (w 0x46c0a2853f11ba 0x241c0c8870d042a 0x152440283551012 0x17042ae859f0a22) (w 0xebc2af80130ab6 0x9742ef822f020e 0x167c0d4817d04ce 0x41c2af80130aba)) (q (w 0x13fc1eb853482fb 0x18cc44a895b0452 0x5f42bd86eb0dd2 0x4c4f786030352) (w 0x15742cf84d10abe 0x8bc083855b0b82 0x23b44838b0282fb 0x256c29a8391072e))))) (q (q (q (q (w 0x5f412c857b0dd2 0x5342a984d10ae6 0x166c2dd85bf06a2 0x24942c785a50b46) (w 0x17042ae859f0a92 0x8400b81070ab6 0x41c2b6856e82fb 0x24942c5857286ab)) (q (w 0x10dc55b4543820e 0x154c537835106b6 0x840be83550a86 0x298c2a48925002e) (w 0x156c2e0855d0b3e 0xe5c1014017820e 0x12d447588ed03e2 0x150c1a884a3097a))) (q (q (w 0x15cc2dd83890bae 0x156c2e08549124a 0x2674083855f0026 0x173a010c0170a8e) (w 0x5f6083856d06aa 0x80e0d482650bc5 0x7c410189b30c05 0x1344117801311d6)) (q (w 0x3132101c59f029a 0x18cc11383558bbe 0x96461d857b0dd6 0x89e1178549020e) (w 0xfd45fa847712b1 0x15e4458839111da 0x25244ba8539171a 0x894315862d0d9e)))) (q (q (q (w 0x89c4f786030352 0x8bc2af80130a92 0x13442df85a50b1e 0x840be859b029a) (w 0x17042ae859f124a 0x2fd2112c1070ab6 0xee40448a6f11c2 0x9742628943075e)) (q (w 0x15e42bd833d015e 0x134411785110a92 0x7ac0bd859f029a 0x14fc0e286030026) (w 0x16fc10182250632 0x156c2e0858f0b36 0x1694083855d0abe 0x249400b802102fa))) (q (q (w 0x18cc1aa8228802f 0x14fc12780170dd6 0x167c30183190352 0x16fc101822f0026) (w 0x163c49285a50b36 0x156c2e0802102fa 0x5e083855d0abe 0xaec0688bc311b9)) (q (w 0x228c1aa82290342 0x30ec2bd86eb0c66 0x134400b89ef04b2 0x16942cd85bf029a) (w 0x84117817d0b1e 0x157c2cf85c10026 0x41c492855d0ab6 0x12fc47640178a92))))))))) (q (q (q (q (q (q (q (q (w 0x27fc277859f029a 0x152408389250aba 0x11cc5fa856b07c2 0x152443989250ede) (w 0x8600b810708ba 0x15e437588a30c51 0xfd408d858f09a2 0x126454585d70b82)) (q (w 0xf2456885490ab6 0x18640a8814d07e6 0x14e20bec925020e 0xe5c0f883db157a) (w 0x23ac2ad85c109a2 0x46c3144203820e 0x15ec0f38259061e 0x228c36789490a72))) (q (q (w 0xe5c1ed86870cfe 0x163c2ad85c109a2 0x5f447682030bae 0xf240a6855d0b3e) (w 0x8430c83f302a2 0x21cc1f08107124a 0x8600b83830a92 0x2674083856b002d)) (q (w 0x41c2a480170ede 0x41c1ce802106aa 0x861068304802f 0x33a101c20f0519) (w 0x994155420f8a02 0x89e06c8516844b 0x27e4146cb570b85 0x154c2a689c086b7)))) (q (q (q (w 0x249400b85c28793 0x4c1aa817c87e7 0x8542cf85730abe 0xd1425a8a790aba) (w 0xd563b8841c82fb 0x187220ec5d70b46 0xa4649280170522 0x1c6221bc7b307b5)) (q (w 0x22c1ce44bf8bbe 0x15ca277c10711ba 0x14943e7450194ca 0x152425a84b106a2) (w 0x12c600b8107124a 0x34407388c317e9 0xafc46e81a9098e 0x89a288c925070a))) (q (q (w 0x9b410c422786b2 0x116422a80d107ea 0xba446f822717ea 0x4c26885110c06) (w 0x15742e0855f0b3e 0x24740a688dd0ab6 0x170c2c7838506f6 0x14941f083ef097e)) (q (w 0x89e00b8925020e 0xd1c0ef855b1495 0x5c49284b1068a 0x5f41a841df820e) (w 0x170c29f85a30aaa 0xfdc25888f7093e 0x5f60838017124a 0x1a0c2268a5307bd))))) (q (q (q (q (w 0x39c306860f0d22 0x46c3db426d952e 0xdee24c8acd0722 0x228c1c2c11b02cd) (w 0x13e41c886c3093a 0x156c2e084d103c2 0x14541bd8a7d029a 0x9b430181df02fa)) (q (w 0x11042ae859f06b2 0x23dc2778925020e 0x19d20efc8dd0962 0x25742de853f0632) (w 0x29f41a8855314d6 0x5f428f8b57081a 0x5c1fb84b111ee 0x5f649281070abe))) (q (q (w 0x155410a82270ae5 0x5f4292849f0a7e 0x2494083801707ee 0xf7a0bec1df17ea) (w 0x116424e83530722 0x5a40b380d10236 0x1bac37488a30d06 0x9b600b85dc844f)) (q (w 0x167c2ad84d10b81 0x15f225fc1070aba 0x2cd2288c8fb145e 0x15e417b83f512aa) (w 0x23ac18c84bf0a7e 0x180c15f851104ca 0x13bc46e822702fa 0x5342d2858f002e)))) (q (q (q (w 0x77c5fa826d0b36 0x17020bec9250962 0x167c2ad83f515ce 0x41c2e58c7b16ae) (w 0x5c27788dd044e 0x9b42cd814d0b1e 0x249425881df17ea 0xc9c29f417d82fa)) (q (w 0x13bc54b860283bf 0x64c143801707ee 0x1702113c925020e 0xf7c2ad88ed072e) (w 0xd64113860f0d06 0x167c083817d09de 0x89e083855d17ea 0xe5c0b4891f07bd))) (q (q (w 0x23b430185c101ae 0xbdc53d88df06a6 0x156c4d585cb0b46 0xfdc0be84ef044e) (w 0x149c48e8193050e 0x89e4928017020e 0x77e113832903bd 0x14e41de887103e9)) (q (w 0x25d41ae805b0a6a 0x5543db84d10d9e 0x534305860d192e 0xe5c1488bab0266) (w 0xc5c2e080cf11d6 0x13bc0cc8bc11686 0x77c0be88ed11ba 0x41c28f859f0a2a)))))) (q (q (q (q (q (w 0x10744f5405b924a 0xe5c26881e117ea 0x27fc0a6855b0b82 0x167c02d853f0aaa) (w 0x5c28a85250a3e 0x89c2778925020e 0x4d202dc17d11da 0x2fd209ac8ed0246)) (q (w 0xd4c24983ff14f6 0x24740a688ed0f6e 0x246c492801700b6 0x77c09a81670c16) (w 0x66646e84ef02fa 0xe5c0efc55b0b81 0x15542eb85a30332 0x5f44768925020e))) (q (q (w 0xafc1328aba8333 0x173446f860311d6 0x2f04177849f062e 0x24740a681990a7e) (w 0x13bc492801700b6 0x77a00bc8dd044e 0x14944f1813502aa 0x13bc492810707e6)) (q (w 0x5f447688dd0a92 0x5c2e980170946 0x16e2b885cc802f 0x1132083c0171265) (w 0x128c265413587fe 0x5f65758704829b 0x124c0b583d70899 0x66600b870082d7)))) (q (q (q (w 0xce01980f311a5 0x17d40efc0171159 0x1b41f680a083c3 0x9b64818330844f) (w 0x1872148c31501d5 0x2fc14142ef94fe 0xfce18a88068507 0x291220ec4a90921)) (q (w 0x176c51944b1839e 0xa7e14f825a897f 0x9b42d18a6700b5 0x128c419882d0ede) (w 0x17e432e832d08ba 0xfcc1f0888f0d7e 0x1b0465b405b81d6 0x303a136c8351062))) (q (q (w 0x23fc03e871b062e 0x13be2ae882f045e 0x223424e83850ef5 0xf5c1cb83d11052) (w 0x15cc2a385350722 0x225c26880eb09de 0x145441a81a91062 0x1f142ae882f04da)) (q (w 0x256c30d88a30fba 0x2fa4419855b0bb2 0x8a411a83f284db 0x9b402d871b00fa) (w 0x20bc0d4861b0c66 0x20cc3ee80eb0aba 0x20da02dcbe90f8a 0x5c41984df0bb6))))) (q (q (q (q (w 0x5c519405b80b6 0xe161488bee84db 0xe1415f8cab1205 0xa4402d88330f42) (w 0x15ca02dc0eb062e 0xc6402d42918ede 0xffc5c5405b81d6 0x19a2075c7df0fce)) (q (w 0x282405484270092 0x543508c7f0f82 0x273c45685f502ce 0x1afc4de83750242) (w 0x540f68940870b 0x273c0b38305008e 0x1c1447388ad0bea 0x117c2308672808f))) (q (q (w 0xfce094841c87af 0xfa61f483eb121d 0x126a1f5c999002d 0xeea20ec499168e) (w 0x144615d84ef836a 0x27ec28bc935047d 0x9b440944ef89de 0x144415f84ef0a3f)) (q (w 0xb6c172800c89df 0xb7c15f851e8a23 0x14fe18c8299001a 0x5c4e74543856a) (w 0xc4c00645498f0e 0x150c0da85490622 0x13bc068830f0236 0x8bc03981fe8627)))) (q (q (q (w 0x31443808933127a 0x15fc1fa831b0a92 0x3443c387070e06 0x218c42e84d109de) (w 0x204c00b88690ac6 0xc2c12c8565062a 0x31520ffc31304f2 0x14fc42882b5036a)) (q (w 0x7fe0ff830d0612 0x25d422e898509f1 0xd64268870713b2 0x3e407d86b88627) (w 0x14fe00b870489df 0x150e40182c90fdd 0x15263f58a970f11 0x153642081330ffd))) (q (q (w 0x2c322b4c323002d 0x4522b5c247049a 0x232c21080b90166 0xd1401d8a7f05ee) (w 0x26da01dc52b068e 0xc6400342f789a2 0x1e0c18987848843 0x2c0400b87890ef6)) (q (w 0x8742b34313802e 0x26f45b584488adb 0x2d922b7c7070d22 0xc4e00b83130ab6) (w 0xab449b82710841 0xb41898b1d0a46 0xab415889a101f6 0x7fa189c27901a2))))))) (q (q (q (q (q (q (w 0xc5418980130abe 0x4d61ac81348627 0x28a2210c319050d 0x1c7a2b8c9370326) (w 0x1e4390872505ee 0x137c00b824f020e 0x154c1f6857280f3 0xe2c08488c9007a)) (q (w 0x1e4009403d83ca 0x17142c7803d0486 0x15c437e852707ee 0x344138827904b2) (w 0x24dc18980030562 0x156c2ae8421055a 0x29bc53f80fe807b 0x3fe092883e80f3))) (q (q (w 0x41e2be83ff1086 0x426009803d03fd 0xabc2b385231451 0x171403c83c10796) (w 0x24dc00185d30b8e 0x1e44c18a28824b 0xc0c881a70ace 0xe941574191926e)) (q (w 0x14ac2b38351034f 0x28a42d185d11306 0x24dc01e831304f2 0x171c1848109043a) (w 0x2102121c2ad0b96 0x1e1c00b87671362 0x344121845d062a 0x87418481250322)))) (q (q (q (w 0xab4189803d0212 0xf618d827904ee 0x4265e1891f1535 0x1e0c48a89790a7d) (w 0x19402041258f12 0x42c5ba40658006 0x42e16f82d91712 0x2d720c8c5db0d61)) (q (w 0xada02fc1d300be 0x16aa0e9c0d118ca 0x176c393424383aa 0xc8c18f818e84e3) (w 0xabe26f88db055b 0xaea0e9c1d3139d 0xb44ca403d807a 0x84c229402d805e))) (q (q (w 0x90c5c98890805f 0x75413c89970426 0x81c4dc41d58532 0x2422980b9005e) (w 0xadc0ea82bc805f 0x143c0eb41d584f2 0xaf40ea814b09ba 0xbe13c8005005e)) (q (w 0x204440782f71029 0x12d455241d7802e 0x84e0bb80a0840f 0x111a121c4630991) (w 0x20404383d5027e 0xad2158cc5d151e 0xa44390403d807a 0x2b32148c23510c6))))) (q (q (q (q (w 0xaca16cc347081a 0xace07981b705ca 0xb7e1a88a6f05f5 0x27404d803102ed) (w 0x30e06180168137 0x63217bc0051225 0xb8c085418d800a 0xabe15780168217)) (q (w 0x165a007c5db001d 0x243944309868a 0x1960c980648627 0x151216cc34f05b1) (w 0xd1c1c9434f8742 0xe9600b84968727 0xea1e0c4e30961 0xd1c01c403b832e))) (q (q (w 0xe9e19e83a68073 0x4fa178c16d05e1 0x5ec0fa413f867a 0xa46117829083eb) (w 0xaec28983690e61 0x6e629181b905ce 0xc22007c5a9001d 0xb7429643098692)) (q (w 0xe61f7803885bb 0x30921a4c0f9078d 0x3dc1bf4369802e 0xa46426829086ff) (w 0xf1e18c83171725 0x2f7c3c543cb8a46 0x5521f6c6871146 0x130c0b8878b147e)))) (q (q (q (w 0x176c2c183db0e4e 0x22c3c54155872e 0x5562ed83ed02aa 0x30340d0825913ed) (w 0xfb631985f70456 0x22741fbc5d3172d 0xf6c3268391106e 0x21845c483ed0d0e)) (q (w 0x21142ae80cf05c2 0x200c2ad886702aa 0x1f5404b823f055e 0xc7c39383e70abe) (w 0x1dc0938a4087db 0x25d4342830504b6 0x18ac316863111ce 0x1dac328822b04d2))) (q (q (w 0x2d7419284d10342 0x2e241f681c510da 0x209c18f83230216 0xb842ae88610f72) (w 0x156c433823f1006 0xf9c2af87d5012e 0xe6465e40778e4e 0x1e2c3b581210116)) (q (w 0x156c170807702e2 0x1f5411f82af1006 0x31428b83150abe 0x1dc171805e80ef) (w 0x2dec462405f832a 0x31603b82e30a46 0x2ba46778b950569 0x42e03b82e30b52)))))) (q (q (q (q (q (w 0x42c02fc0c500bd 0xc5419b83eb063e 0x8fe27482ba824f 0x3140678cf91491) (w 0x1e1a157c07705c6 0x8fc15742b580f6 0x42c0678a49036a 0x4c2b1831f0aca)) (q (w 0xc8c0b987870116 0x2ba418a82b50e46 0x8fe03b82e30b52 0x4141c484e90905) (w 0x18745bd8a930576 0x31452481b5019e 0x2ba419185630216 0x41603b82e30b52))) (q (q (w 0x30aa157c4e919f1 0x14ec4ff89e50046 0x2dec1c48567055e 0xaec5ae859b0c3a) (w 0x1dc17185a915d2 0x22840d342af818a 0x2ba453784ef0f0e 0x34403b82e30b52)) (q (w 0xd6447c8786834f 0x69e22e81a71066 0x126c1a282050755 0x125424180090176) (w 0x69c15b863d15ca 0x17442e987310ace 0x2df40db81d90b46 0x1d1415781a1166e)))) (q (q (q (w 0x414009823f05c6 0x1dc08580c510ba 0x20cc63c8302834f 0x286c305835911ce) (w 0x25ac391838d197a 0x21740d381730f0e 0x1dc171810b018a 0xc8c3ff823f02a6)) (q (w 0xb8c0938315063e 0xc943b340c580ee 0xb72062c0c5024f 0x69e03b81950aca) (w 0xc5408280c514ad 0x1dc1718337063e 0xc8c0d3810a820b 0x31452b810500be))) (q (q (w 0x17e03b84df062a 0x5f44a481071251 0x248c21d878a80ef 0x41614986fc818b) (w 0x2e2a083c8f31785 0x15040b3410b8266 0x29bc39841a79756 0x8161f386be836f)) (q (w 0x1bf211fc28904dd 0xabe48b89ff0436 0x21aa15ac5430fad 0xade3f488130592) (w 0x5d2170c4a90709 0x27fa0baca1312de 0x35c580421b8436 0xe1615b8b4885c7))))) (q (q (q (q (w 0x1e1a1c4c2c71691 0x80c5a443998116 0xfae07880c08757 0xfb624e8af70941) (w 0x10863f280e70f05 0xcbe197805f00b5 0x11243f280db0e81 0xd64210443b941e)) (q (w 0x1e2a210c449088e 0x55a229c72b05aa 0x199c197415786ea 0x276224ac45d08c6) (w 0x1cac3bd81dd08ce 0x43e087854088cf 0x202224bc59b1355 0x1f7a258c73d058e))) (q (q (w 0x125c0a744c3990a 0x5c4b7879c89d3 0x55c264450f9026 0x1abc19983310996) (w 0x182c30486050cba 0x270c2308c5c82af 0x4a455f44cb8996 0x145e0028b2e8a27)) (q (w 0xb142798c010bd1 0x20c1d4452d8582 0x3845de408383de 0xec41dc853481c3) (w 0x7440e384fa83df 0x2f1414c814e83a3 0x115a14cc61d092e 0x171a1dcc40f08ea)))) (q (q (q (w 0x2bf41954475994e 0x1fea195c3610436 0x1f9a1b0c7fd09a2 0x1b2c28e453b9662) (w 0x7e631381f88a3b 0xa622a0c41514b1 0xd7433442998436 0x10141fd8b8d0096)) (q (w 0x1a3c1ef81ef06de 0xe5c59689bf09a2 0x1a842ec895b0d06 0x78c01f43fb915a) (w 0x78e1f3888e807f 0x20aa082c8f70209 0x138441c88531722 0x1dc382440589ce))) (q (q (w 0x150e0028b6680ef 0x32fa2a2c2db190d 0x11622b3c0170bb6 0xfdc24d45718b3a) (w 0x103c4f543f7882a 0x24fa207c34708e6 0x166c4fe85870832 0x11ce06b887c8833)) (q (w 0x5ec0bf8b8d0f59 0x59403a866a8b07 0x25fc115407582d2 0x183c47385f3060e) (w 0x2f62183c1670c16 0xb8c3c445858fa2 0xcde2b5833685c7 0x17c3f580d71265)))))))) (q (q (q (q (q (w 0xcda2b5c08b0186 0x21a4190831d05d6 0x17d465e876902de 0x22c2b58747115a) (w 0xc5440080c30f12 0xb5413640c38fa6 0xbae3a380c3102a 0x2acc2f785270699)) (q (w 0xafc16882cd0b96 0xa6c51988530f6a 0x26f435f845d07c6 0x1d1c00b8853104a) (w 0x21a443680c3102a 0x22c3c4431d85d6 0x13041d983db0643 0x1f4445f8700866f))) (q (q (w 0x11ac23783370ce2 0x1d1c42988250f6a 0x186c332831d102a 0x5c3e988ad0d0a) (w 0x9b440a43378186 0x9b41638a9884db 0x205442982310466 0x30c00b861b0bee)) (q (w 0xccc3e9886503e2 0x5c30d8665102a 0xb8c3f5426d8186 0xfd45078835036e) (w 0x149c2b983c90aa6 0x217c18b8319161a 0x21b442a822f0aba 0x9b440088ad0d2a)))) (q (q (q (w 0x30c00b888f07c2 0x8a20dbc4a30fa6 0xafc01e81a10642 0x6dc55883350fd6) (w 0xc7419b826d1002 0xbac4368747102a 0x5c30d86330cca 0x21a42ad87d30186)) (q (w 0x223c25281c8836f 0x22fc2f7829b137a 0x8c41198331059a 0x197442988250f6a) (w 0x22b435983570bf2 0x210c40a87470fa6 0x7260618017036e 0x1294136c3e50ce5))) (q (q (w 0xd5c14d89bd111e 0x1c02171c8ad0d66 0x5c40a87d30462 0x72419a42eb8186) (w 0x19743da85ef059a 0x209442982e30bf2 0x6dc421801705d6 0x6de06188150e8e)) (q (w 0x72611982d11441 0x1d1c00b87d3036e 0x6620dbc0c3102a 0x30c40a8725046a) (w 0x273c05484928333 0xb4645686a1025a 0xb940f280cd0901 0x15140358b0d0066))))) (q (q (q (q (w 0x5b401880270142 0x5b40b04027836e 0x1ad4013809e8067 0x6dc0b680c9021a) (w 0x19c42128350804f 0xb3c08888bf006e 0x18c0138b49057e 0x20d443685490066)) (q (w 0x2154178888714fe 0x1e741178b0101a2 0x214c3da861b104a 0x1f4c04581670236) (w 0xf840db816d0bea 0x128c44783e507c6 0x5c45686b30992 0x44a013c0c3102a))) (q (q (w 0xe4586403397ce 0x2841a8802900d6 0x21540188227013e 0x155c1e7402982da) (w 0xdc01a8351161a 0x18c04e80a100ae 0x33406580290d6a 0x128c01380330192)) (q (w 0x215444784c907c2 0x2c0406886b310d2 0x1f4c30d879d045e 0x30c00b88ad102a) (w 0x1a2013c1b702da 0xd41a88b0d02be 0x2740508057006e 0x1dbc01486b500c6)))) (q (q (q (w 0x215406480cd0196 0x9c22e803302da 0x34443481b702da 0x186c3ce822f1602) (w 0x30c00b88150fa6 0x17ec0638060804f 0x17843398c5d117e 0x741f18b990bd6)) (q (w 0x22c54d83db06de 0xa608f80a50462 0xce115853309fd 0x2d2415f8cd71431) (w 0x217c01981a90fd6 0x156c2ae803710ca 0x26f435f83d1120e 0x127425084a30866))) (q (q (w 0x210c40080290722 0x9c3b48123197a 0x2c043ce81670236 0x1a144ba85f30116) (w 0x176430d86070bea 0x20943da88ad0e0e 0x5c3e9885510a6 0x24c0db80c3102a)) (w 0x2790d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,131953476337832),(7,126456119214201),(9,1425454),(11,1572993),(15,515043509127709532471063355532),(16,1414190210337841178),(17,133605495619799),(18,128657490796574),(19,1089966777066995743),(21,1094477526137757831),(22,1094484123408851079),(23,133603213631635),(29,9187568535829147361433),(30,1121499123901980838),(31,128102769434758),(32,435805674616520401644369838214),(33,9150620989089882620032),(35,174242352316368502826975080877633380237330),(41,12766200791903456444442),(44,1094495120404078731),(45,14362787926),(47,1581239),(50,53199119357152700186869899),(55,7564029863616033464461),(58,963203791195364248658964037649),(59,4908922549543367785345734207529010),(60,75264044963701557141061766),(65,4722830386070548766731),(70,1121514516997619865),(71,1094492921246490777),(74,9150666050926625734784),(75,1116971880478531599),(77,515041091276016251770177159303),(88,1117014218320576540),(98,1585403414450520089),(103,15705358563),(112,11437373171306787553299),(117,856725237389530740534217719834),(127,916146359274931756155043266610),(129,614091105973980459235259318432),(130,120958292951208),(131,2029367053930492846102),(132,333304858486759446),(133,12765628834200420835359),(135,981886983817388059),(142,55616380669045303061651592),(146,73148646198845036336398366),(147,16107708444),(154,12618090917005437362198),(155,8855473083359028437034),(156,1825580289944514897476308764278790),(157,8486322008206566809616),(159,2332724718724998253256490438705158),(165,133605830647955),(166,193528878596176),(167,9187573048773214306472),(168,9187573055922724569288),(170,614076596096777637124031078447),(171,5821368499124626457571839036334106),(172,8412710711340798935190),(173,73450656243292862095245459),(174,1053963273782313099),(181,7018560560291902968519430714376214),(186,72542633375146242633621530),(190,576524531696025650),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(197,16616688715104353277841031299877453839),(198,1035948325248360595),(199,1116991675178483841),(200,544999332760977464),(204,1089966776999886895),(207,194620672491619),(210,2089335797133173826439968242941962),(211,10552519497145680912398),(215,131955757875289),(216,10847144907794660253702),(217,10847144912192706764806),(220,1121523315976364201),(223,8966158069546815512711),(224,616564265785070719723181252782),(225,15436898479),(228,576496489585778713),(229,1058470171944526011),(232,1612345298024603689),(233,6789226048229627650074),(234,1094477526070411414),(235,73148646198845036336513074),(238,117659959230487),(239,3506368),(240,2351296),(241,8590655505),(247,1630361895557537869),(250,269903270134089960476169617414),(251,10994520702001000833034),(252,14905446625006609326090),(255,131953946189999),(256,1058448728716075162),(257,1116998272919207993),(258,8590688273),(259,1117025764669874381),(263,15705383139),(265,515041091276016255618669183112),(268,157232243326993),(269,136905506914477),(274,11437499272096353927190),(283,247603725700719154157431570448),(287,282270278373169389826809610246),(289,1585337445699518551),(290,93696215596106098189680687),(293,1094502817254269082),(296,1819518574713471015),(297,1094503367077224661),(299,65289927034732198289293326),(301,108816532174561988472799270),(305,6288294709540321106910483858055195),(309,11289668611578937106450),(310,15052993570294655975490),(311,282270278373146871828672757766),(312,136349106577424),(313,12323506033797517328398),(314,1121529913046163637),(319,12323397936960361390094),(320,1089973376620331187),(321,1089987120515678387),(322,1089973376486105234),(323,136905372303390),(326,9187577553474769576146),(327,9150639005139001679915),(328,584378429263391017159820189743),(330,66196252509633430609363084),(331,1121515066753458342),(332,136905506914520),(333,15052993573043099418649),(335,7302553858654304744000000899833896),(339,11437499272096421175318),(342,136352395231361),(343,75264598415575463587381416),(344,255940908327386691795140644308844733189885425973714973),(345,824256599686324359),(346,9150449853955188408377),(347,1117024661869609017),(360,576510785048797203),(363,1288059733152096281),(364,120410953392282),(366,9187559539074045223080),(367,75264044954698759489904775),(368,316942876560152407531963277341),(369,15053119679880986378265),(375,9187573048774825017497),(379,8486470650642897944723),(380,136354072633434),(381,972895730502393991),(387,453131391273612222179169222670),(388,118210990121095),(393,8633918500243380584595),(405,75264598406564963918733468),(407,14362820694),(417,14794739153262386675778),(420,1035946124077547667),(423,8670987648569556959387),(426,73148498570862451714842824),(427,193522637168717),(429,9187577559522083528914),(431,4722659247084074647577),(432,8634112156672665083962),(436,105564793733142),(444,183624683593798),(445,564567156914831980121001549838),(446,1012654900665982928595003195398),(447,9187559539076192723097),(448,599232500034174211926862971030),(450,1117024661869609025),(451,1771099123350428106766),(452,4362526745),(454,16107307089),(455,75264635336085756714516649),(457,126458670014677),(460,16106512399),(462,1974318),(463,12175328519691929477130),(466,9150620994039631102016),(467,2028471242300489109506482273075206),(468,4722830383870988599310),(469,1116998272919208001),(476,1094492921246458006),(477,16107659432),(478,1630361895557636173),(480,31738066224962816346259490),(483,15235244200),(485,1121524415823896763),(486,1072111387911986405949902807054),(491,15052993573043837698114),(492,67797402372312751034125638329052971018),(500,14315123807346273828881),(501,64987511238522682488291475),(502,8929210537655118545042),(505,1558295503815794717),(507,1094498968963571866),(509,21269980674613375845249318367881609230),(514,1666464917665529957),(515,12470404365078758055954),(516,1080990366620311591),(517,12470512453668838203410),(519,1121529913314828501),(520,4722848400468722704410),(524,9187573047676051603638),(526,8117553796211801292946),(528,12618608874393092939858),(529,73148498570861897797746822),(534,123615100291544634567647238),(536,132504036917312),(539,360328654200455182),(541,103371643899063401802555474),(542,576524531696156754),(543,8929066404873044705419),(545,4722780864068981317663),(552,12282405014),(553,1116976274834137118),(563,64684246648843011349078046),(569,10551947470167238500377),(570,75264635376617605148655798),(578,213312571277356),(580,136902151192634),(581,9187577558973267247304),(583,1892398),(586,8966104010404878295129),(587,136905506881705),(591,136904768413877),(600,8043645190834743615543),(601,1026942225773822109),(605,1925166),(607,8120705080),(609,8043618185727237677083),(610,4021732510230617849890),(611,2066283060076048801814),(613,8276094666766854409024035485130781),(617,194621209395299),(618,16242262243),(619,1121529913650503862),(620,1117025764334338260),(621,16242229475),(622,1859759),(623,16712081601),(626,23623311433),(628,9187573048775630291116),(631,1080982120351064202),(633,117269494144196338226946082),(635,15827824379233628250182),(640,75264524646610818211381424),(641,12765664862997775466522),(643,66524816007216),(645,9187518998431128805529),(646,132502694854686),(647,1950190592932839471),(648,1080965627676819609),(649,576510784042254365),(651,1094501167717859475),(653,1621353597059530792),(654,1837534625711849512),(655,16107700280),(662,64473683330876377718920003313610309666),(663,15503638582),(669,8634112154473641828406),(670,1121529913650462902),(671,3408064),(672,1094495120403849351),(673,8929061901823173116039),(674,55315034689386229911437448),(677,200118431744044),(678,1080983769818849307),(684,1099010266179010764),(691,15704531050),(692,1417345),(694,131957100691503),(695,8080367529002049134614),(696,69521204589650608743833750),(704,5050884557557899726109563908374667),(705,199027308847139),(706,29231460130434678541798080343250570124468320149510),(710,960678044181140015910979174434),(716,112443752355270242096021554),(720,931039717589282765552942252104),(740,1121523865061097589),(748,3473536),(752,14351864145614343323654),(754,14499438098204019736582),(755,14647012050793696149510),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,3481903),(762,3514655),(763,3547451),(764,3383424),(766,120410617389210),(768,1734183115005848895502),(772,3383583),(776,1080966172868272179),(777,2351232),(778,14499591230488700059682),(779,14794739135668052885538),(781,3539072),(784,247616118703174372530829410332),(786,3186987),(793,3547439),(795,1121528264047395029),(796,3186995),(798,599232500181689616621871988886),(805,3547447),(806,1504258906229432337),(808,3947868971642804027406),(812,1693419988129865753),(818,3547457),(819,1094495120471548039),(821,117570471193471488694116358),(822,14647165200672710262850),(823,3318109),(824,14942313105852063088706),(825,15052993570294320398402),(833,3481935),(834,3514703),(840,3449175),(842,3514711),(848,3514715),(851,916177787583101432530488442964),(857,3514721),(860,131951194357894),(862,3383655),(863,8590688336),(871,3416427),(879,59485386955573298366970991795922845730),(880,73148646149317537614151818),(881,576509132895633425),(889,1116972981198831736),(891,2892063),(895,2454431560583041301546289728946210),(896,8590467120),(897,3449203),(898,3408000),(899,3440768),(902,8633918497494601515146),(905,12618090908207934595091),(919,104580717454782197068726298),(920,1121523865061089449),(925,8633913996085943459883),(951,1085492868750647441),(969,601707171482019217629267410998),(974,238052857880624),(979,8120926288),(983,133605831123122),(987,333304857412976654),(989,1040449725516931207),(991,126449676247070),(996,13097638680886774136866),(997,203417369329699),(998,200118431785004),(1000,1441222253865246745),(1017,963872582959571002),(1038,8120926233),(1079,1094495120471548102),(1084,1053905541636317214),(1085,136355549216857),(1086,1288079525166702614),(1087,10552654622728702066710),(1088,2941215),(1090,3088705),(1091,1026940026482163865),(1093,576527280542253112),(1095,8590655568),(1098,3481959),(1099,4722884455657577693222),(1100,576527279736946744),(1102,1094495670428688586),(1105,3547423),(1106,576510784042164238),(1107,11142297321521979711530),(1108,828762948495417479),(1109,131956026343517),(1110,3506304),(1111,576491542320398358),(1113,108205613165563492789141574),(1116,1080956830509482038),(1118,1094477525801844870),(1119,122105197422654854925770786),(1120,11437526296992653131814),(1125,1121523864993988761),(1126,136905506832562),(1130,13355929156955920621615),(1132,2744448),(1136,31133049948863736691679246),(1139,3416379),(1140,8486484144393913065499),(1144,94909679945352030904270907),(1147,1876188),(1148,3247018808625449869326),(1149,2066283061724846407694),(1150,1085497268138287153),(1151,4722830383871055749134),(1154,1040432131183337622),(1155,125359158419656),(1156,1117010367546597430),(1157,1121530462063755417),(1158,1121496924475826326),(1159,14315123807345938333762),(1160,16309330098),(1163,136905506963634),(1164,2892111),(1165,3416411),(1166,136905507012824),(1169,16644055070),(1171,136351656714294),(1173,136354877939814),(1175,216198623187427350),(1176,1035930179346415643),(1177,70370824732686),(1178,16644964481),(1179,16711983288),(1181,8929215044004330766538),(1182,1053962723422060682),(1183,102266796662930),(1185,2170465435547780508135207559380998),(1186,113643749955256794804297784),(1187,13208332681418425950255),(1188,3416435),(1189,11142315338119445266446),(1190,9150639008432972570679),(1191,1116976274834137143),(1192,9150639005139001606187),(1193,157232243359761),(1194,990912328639144083),(1195,134156593750236),(1196,1026941125658230984),(1197,3481963),(1200,1414193508872806426),(1204,576519580135342127),(1205,131953878859803),(1207,1080969473349263407),(1209,1094495120404332698),(1210,3449191),(1211,118211594215559),(1213,1012721393541574235948121702410),(1214,864793395117564060),(1216,8634112159971199967296),(1222,8486326530506415587462),(1224,119861331779735),(1227,1094477526070542490),(1229,1085497268139327537),(1231,102816485294234),(1233,1121530462131003561),(1234,50583440990256),(1235,129207314784410),(1237,136905573990569),(1238,118211594494102),(1242,120410617782426),(1246,8590688344),(1247,576519582350270546),(1248,1053963273782313164),(1249,193519952724033),(1250,7505387856700126030729720984199195),(1251,1288061931101593622),(1253,70371898548250),(1255,70370824765462),(1257,8929061902373466005673),(1259,576509136654090262),(1260,576517383058546710),(1261,576510784042164246),(1262,12618090917005437370455),(1263,1094498968963309715),(1264,100616656593031),(1266,9187573053174482428104),(1267,70372704010266),(1269,1035946675981140168),(1273,8892393620597372199057),(1274,1288077325875011610),(1278,136905506963666),(1279,136905507045596),(1280,8120885328),(1285,53199119357155448965939336),(1287,1540287703315832914),(1288,576511335207616526),(1291,11437373169657520209951),(1297,12507189738243388162054),(1298,1414162721943052317),(1300,125356876300427),(1304,819754099772031030),(1305,8590467128),(1306,8120893520),(1307,1666466566462398514),(1309,1540278906819895321),(1310,1666466560019808338),(1311,85768014356507),(1315,120960977158219),(1318,75264487762133718606119112),(1319,120960976511003),(1320,9187541523578440220872),(1322,1288114711418036255),(1325,14462706768234112671750),(1326,110025605509579661912916011),(1327,1094477526137757862),(1329,1974499),(1333,134156593627341),(1334,8929061901822569136274),(1335,1121521666105204940),(1338,136355549724761),(1339,1117025764334338265),(1342,75264598474123358187970760),(1343,1121521666105114777),(1344,123615100178952993743429642),(1345,1117010367815032890),(1346,1094495670428213395),(1347,10551803352778528759833),(1348,9187573048775831920855),(1352,8412701696994047139994),(1353,133605831155925),(1355,1288077325875011598),(1356,6368958896100904042723409526079528),(1357,1504242962169978911),(1358,8966176086144348250251),(1360,13355924648406880313355),(1361,1089990971155439762),(1362,1117025764669882573),(1364,1121530463137489065),(1366,12618090910408166268950),(1367,12618090910408166268998),(1368,35737819283481),(1370,981904030141407378),(1372,9187577556774378307793),(1375,70372703944730),(1376,15772074038),(1377,120960977551507),(1378,869291496448458905),(1379,3506241),(1380,70427603630808318149271692),(1382,1026941125658214554),(1383,69823878784448976383066262),(1385,8966144560948835467414),(1387,98416425255046),(1388,8966135548799832473746),(1389,1035946125889290374),(1391,1094498968963571890),(1392,1094498968963571893),(1393,73450582456316567458594962),(1398,576487143736950822),(1399,11437499272096421175334),(1400,29922832695026112912244742),(1401,128107534688406),(1402,599232499111764944048062873743),(1405,8634058074443668545626),(1407,1504258906229702670),(1408,70371898548246),(1411,12323506031598225670158),(1412,105557411618831),(1413,163425616307353245215308726278),(1415,837768498281513018),(1416,98967590600734),(1417,864790096045736000),(1418,1035945574924869696),(1419,995415378779332754),(1420,16376365229),(1422,1089998668676251814),(1429,1504261105521393734),(1430,1504261105521393678),(1433,963872585039691799),(1434,7969961829223346929810),(1436,1058466873409249419),(1437,4362534960),(1439,891425031574011810672575963208),(1440,1085466478122246174),(1442,576519582283071502),(1444,532536),(1445,75264635322574957832405161),(1446,16107659292),(1447,6174736449),(1449,100953939833753197487767566),(1450,8120705049),(1451,1049465171511795922),(1452,83571004612638),(1456,1121514518809747640),(1457,75263159357832243644145800),(1460,21475369016),(1462,13208386729564038815782),(1464,13208337187767973240879),(1469,136905507012792),(1470,9187573055373639614631),(1473,106114416181278),(1478,1630361895557619754),(1481,124806650757288),(1483,1099011914909573335),(1484,123615100178952994481725446),(1485,1012654900665982928595003260938),(1486,1932092074401251350),(1488,70373710807054),(1491,1026919682631098536),(1492,1035926881885814886),(1495,9150620988537844391975),(1497,579421830598376856809151651854),(1498,1094495120404390089),(1499,12322888959833321889823),(1500,11437373169657520111647),(1505,157233317142550),(1511,29058670648),(1513,6863017558368784269427),(1514,1914089222441812010),(1520,13208337187768711651403),(1522,117570471175457090184601610),(1525,532528),(1529,97315369525304),(1531,576523978181894170),(1532,122406174417886809864421391),(1533,70374851739677),(1534,1292596318933803034),(1535,1288059732078215175),(1537,950361788171845811),(1542,1414189110826254383),(1544,1515585),(1546,65289410679054060817121425),(1549,1121523314298642585),(1550,576519582752784426),(1551,4722884455657577725994),(1552,1825580289944514910987658006249487),(1553,616566683599825468032627966121),(1555,70373106638865),(1558,100059182391311),(1560,1288077325338140697),(1561,136903694655641),(1562,9187573047676253159636),(1563,10552618574133829296142),(1564,1121496924475826199),(1570,15369650290),(1573,828762946549137542),(1576,1080983767805583387),(1582,15052993575241854238749),(1584,79169199661086),(1588,837748699890663471),(1591,576519580135317530),(1593,1693423836756484184),(1595,21475369008),(1597,1121528813870317752),(1598,8043744286519219970071),(1606,9187564034427402395801),(1607,1121528812796190873),(1608,8120705079),(1609,118477903405421912725274630),(1612,824242854582894622),(1613,1612345298024849446),(1615,136351656189982),(1616,1121530463137374361),(1622,105564726624314),(1625,12765628834200420605963),(1627,108203104088588605979025455),(1630,1288061931101593614),(1640,1080992565912002603),(1644,102258474082319),(1649,131956831084615),(1665,1117012018358452376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c1c884a31421 0x53424c40298942 0x10dc30483910d5e 0xa6014811b02ce) (w 0x1e243e980270331 0x100406f816a804f 0xd61be829a8067 0x9e434855f004d)) (q (w 0xe60dd81bd001d 0xcb400b85ad1465 0x186094875680af 0x1274031c3911389) (w 0x46c2fe84b907ea 0x9841fe857e80d3 0x1b6436d85e10cda 0x8440e7854b098a))) (q (q (w 0x2bb41b980490032 0x186c3198b6d0456 0x1c144a485d9112a 0x662688c1d076a) (w 0x24e013841511e1 0x8a04ec8d91655 0x862061c4dd172e 0x243a063c07b04fe)) (q (w 0x9a065c4a5094e 0x2b7c01340cd8a7a 0x1d2426f8744821b 0x1ec39341118bb6) (w 0x1d1406d87e880f7 0xa3c26f8cd081b7 0x73411441238026 0x18342f881a31772)))) (q (q (q (w 0x5a0a6c60f0be6 0x5a091c21d0246 0xc54091415f89be 0x44400b4123802e) (w 0x58604589228223 0x137c0b0416b8456 0x176c4014199802e 0x2b4c54b805a8347)) (q (w 0x17d400b805f1766 0x96409183010cae 0x2dc05d81970346 0xa040c789271246) (w 0xc9419184df127e 0xa4c00b805f062a 0x2d2c5c9418f8332 0x2fc2cd89fd019e))) (q (q (w 0xc54191893f0502 0xa4c00b805f126a 0x5a0c7c18f0333 0x25cc17c41b7855a) (w 0x2cb408d805b0722 0x1a141828aff07b6 0x8ac315863111ce 0xf843b7827100fa)) (q (w 0x5c02f89270352 0x92c0aa82f88377 0xc145b8811b00b6 0x18ac31688e712ea) (w 0x145400b805f124e 0x15cc294810302d6 0x65c0c787af0376 0x24ac0d480cf049a))))) (q (q (q (q (w 0x68c02f89270aba 0x137c0918567062a 0x5843284103802e 0x17c49381a904ca) (w 0x40c0134155802e 0x68c2ae892b02aa 0x5c26f8567062a 0x63c2e885868207)) (q (w 0x55627880cf0206 0x5540b0c55d1255 0x5820aac01709be 0x19544ad853709a2) (w 0xc540d182650602 0x5c02f84df124e 0x40c2a38155004e 0x137c0db85670246))) (q (q (w 0x28fc0294103802e 0x32f43c340538efa 0x55608186570bea 0x2dea0b0c1031269) (w 0x9c0b5c917041e 0x5541808265036f 0xbd43f487ff0ece 0x63c091805f02c2)) (q (w 0x5c19283150206 0x17d4543878682ab 0x9c13283010cae 0x44400682f302d6) (w 0x17c3f487ff0ece 0xc54081818f0246 0x5c18f8323064a 0xe64081893502aa)))) (q (q (q (w 0x4843c341038206 0x4cc5fe84728247 0x166c1c7814e82ab 0x97c1814161922e) (w 0x63e295800c82d7 0x9a0ddc2ed0019 0xbcc0dd41bd919a 0x5543c341bb802e)) (q (w 0x1fa442083150ffe 0x55600b805f02be 0xd520f2c02313fd 0x2d5c31b8323031e) (w 0xbd4465847b1866 0x79401381550222 0x40c0af8561002e 0x29bc2e885c682ab))) (q (q (w 0x13b42a8854f0376 0x5560af810302aa 0x308a0c7c34f134d 0x136a0f2c93714de) (w 0xd142a7818f13ca 0x6ec006893703ca 0x57c00b8323063e 0x5560aa81030ac2)) (q (w 0x228c09189f50f0d 0x13ec19286c30ece 0x217426785150352 0x40c26b853d16f6) (w 0x1ffc02f805b0fd2 0x6ec00b8155062a 0x49a0f2c15f0ad2 0x39c18a87ff138e)))))) (q (q (q (q (q (w 0x16c0af87e90f0e 0x17d400b805f02aa 0x1e1c07382ab0c92 0x794013826500b6) (w 0x1fa40aa83150ffe 0x6a400b805f02be 0x57c02f87e910ba 0x49e0818561002e)) (q (w 0x49c49a855b0205 0x24d2093c4bb0207 0x55608180130abe 0x2a1c02d890b0221) (w 0x1e1c00b805f13ea 0x17d4381857b0b1e 0x6ec4b086570ca6 0x134413283250ece))) (q (q (w 0x40c009856510ba 0x65c0b080270ace 0x137c0cc8323001a 0x5c093831f02aa) (w 0x55426f87670246 0x1fa2081c017064a 0x17c493811189be 0x1224081c103002e)) (q (w 0x40c0d18017062a 0x184c00bc017062a 0x5c30d410393ea 0x219c5a288448247) (w 0x157c4354127802e 0x57e28b802682ab 0x58600b87011025 0xca0ccc0171395)))) (q (q (q (w 0x2d643c54033825a 0x6ee20a80268347 0x9a0f2c5750509 0x22f4013420f8b12) (w 0x92e2ba84d4844f 0x1322130c0170999 0x166c0134271802e 0xa0600b85b684ff)) (q (w 0x16ca142c0170b71 0x5c2da428f802e 0xab620d80268537 0x9a13cc279004d) (w 0x9ec013427d84fa 0xb9600b893284f7 0x2512175c57509b5 0x5c4de42ed802e))) (q (q (w 0xbce00b86e285e3 0x9a17cc017115d 0x15d426c430393fe 0xc7600b85f8860b) (w 0x168218fc0171115 0x23c0134321802e 0xcc600b8706811f 0x22b2199c0170e09)) (q (w 0x5c2ec4335802e 0xd3600b89be866f 0x9a1a7c017139d 0x2a24013435590de) (w 0xe3e2ba893a86fb 0x29da1e4ca7d004d 0x15d455243cf8aea 0x1006549802687fb))))) (q (q (q (q (w 0x9a20ac0170fa1 0x2b8c013441b950a 0x10de57080268867 0x223a235c57514d9) (w 0x9d4013446f802e 0x10fe2ba843e84eb 0x9a239c57515e9 0x5c44b44818f26)) (q (w 0x10f600b843c8913 0x9a249c917004d 0x2e5c01344998cce 0x132600b86be894f) (w 0x9a015c02b004d 0x2dec01344cd94be 0x135e56c802689ab 0x9a02cc059004d))) (q (q (w 0x5c4f344d993ca 0x145e5da802689b7 0x2e82293cad3004d 0x5c4b44529802e) (w 0x14ce00b8bfa8a57 0x110a29ec017183d 0x5c6394443802e 0x154600b88fe8a93)) (q (w 0x2afa2abc0171601 0x5c5fb4567802e 0x15ae2ba863c8ad3 0x9a1c0c5750701) (w 0x5c44c458796fa 0x162e2ba89d28b13 0x9a04ac0170129 0x5c4ed459793be)))) (q (q (q (w 0x81e2ba82068b37 0x10a211c5750845 0x56c0134043802e 0x52e0a5802682b7) (w 0x9a1afc01706bd 0x6fc01340238046 0xea600b83a8837f 0x9a129c253004d)) (q (w 0x5c09b459d913a 0xd5e00b8356826f 0x2c722cfc0170f39 0x265c01345a18aea) (w 0x169e2ba86e08b4b 0x9a1e6c0170799 0x27f401345ab986a 0x16ce48e80268b5b))) (q (q (w 0x9a0a8c151004d 0x5c02342ef85de 0x16d600b89d8808f 0xb822dbc0171839) (w 0x15d401d42e1802e 0x90e00b82428077 0x275a2b7c0170add 0x5c0e945b9802e)) (q (w 0x75e2ba81d683a7 0x2a8a0eac1d5004d 0x15d409245bf8aea 0xbe0178026824b) (w 0x9a0bec01702f9 0xb401345c19222 0xfb62ba83ec805b 0x9a10dc21b004d))))))) (q (q (q (q (q (q (w 0x13a4013414f829e 0xabe157802689d3 0x119a289c0170a25 0x5c2084467802e) (w 0x170e00b88a48823 0x9a24bc497004d 0x5c2654495892a 0x55e00b81568997)) (q (w 0x2fca041c0170105 0x106401345cf802e 0x72600b81c88833 0x31ba2e8c017184d) (w 0x5c1fd45d5802e 0x81600b820487f7 0x1de2ba801700ed 0xb8a202c5750809))) (q (q (w 0x15d42a142e3802e 0xa6614c80268a87 0x9a2ecca9d004d 0x5c2c243b98772) (w 0xa0e2ba82828b0b 0x9a23ac475004d 0x5c0f1432b8656 0x103e207802683c7)) (q (w 0x9a1fbc3f7004d 0x5c01445418a82 0xb4600b82d08053 0x27200cc0170031) (w 0x30c0134017802e 0x27623f8c14804f 0xdfa061c16d0529 0x9a14ac2e90a16)))) (q (q (q (w 0x8ec00540278ba6 0x13445ea450b8482 0x118c4224575866e 0x42e1fa810a8bb7) (w 0x17763fe84890ff5 0x1e0c3c2887911a9 0x17dc12f8c0c8bbf 0x65416e45e38246)) (q (w 0x1fec65b87d6832b 0x9940eb42dd8ffa 0x32dc3ec45f98fb2 0x10422fdc80f1022) (w 0x1174178441184ca 0x1fa2302c4a30c07 0x154c3f446078abe 0xf844cd87e88c17))) (q (q (w 0x175c2dd846f17d6 0x117418a87d90c16 0xbc22ddc7e314de 0x18142dd460b8952) (w 0x221c10184be8b77 0x18363ec87ed0fc6 0xc5430683fd0fd1 0x1f7a2ddc6050b76)) (q (w 0x144c306c7e9040e 0x8c426245138fae 0x2fac0e48575059a 0x1e442ae87e51692) (w 0x4c39d87e7075e 0x144c23d87330fd2 0x4c2dd873b0ea6 0x12a430641c99582))))) (q (q (q (q (w 0x181c0e442cd85e2 0x29bc44383aa8393 0x7260e4832d0fc6 0x2f82289c3451a05) (w 0x14d40f685930dfe 0x1f9429d85750d4e 0xcc438189750f22 0xd0c345833712b6)) (q (w 0x14bc29887db0fc2 0xdb422e846f0882 0xd0c56087e68687 0x14d42ae853a8687) (w 0xe4456087e70ab2 0xd4421c840d12b2 0xf3c2a385130686 0x12a425684ab0fbe))) (q (q (w 0xcdc178895b0946 0x1f5c22e87e30fda 0x4063a981010b76 0x4040e481110fb1) (w 0x221c23d82cc8203 0x11743f181010e66 0x139415841018ea6 0x1f6c3c887e10ee6)) (q (w 0x228c34a8261095a 0x16c3f68123066a 0x44622e87530202 0x15743f2853b167d) (w 0x16c3f0833112ea 0x1b242d487e90202 0x1f6c3f083e50ce2 0x4442ad84ab095a)))) (q (q (q (w 0x1d4c22e82610fd2 0x40418e86ae8203 0x12d41c741018c06 0xcc2088c34b0742) (w 0xac655681c98d22 0x140a166c31b0201 0x178409881670092 0x28d4178836f0196)) (q (w 0x17d415880df01ca 0x1f62024c3350d42 0x1f7a158c101064a 0xc04099857700d2) (w 0x9b2034c1ed0ace 0x255c3f380690bde 0xb4c2c785910fd2 0x1f84142828f059e))) (q (q (w 0x1f5c08087db0f22 0xcc438186f50fda 0xcdc4ad81230bee 0x11744e182f1076e) (w 0x1a63b9831d0d5e 0x13c421e855b0a75 0x1b1c33983210852 0x1e443f086150bde)) (q (w 0xc7437a845d0fb6 0x31dc118839c84db 0xb3c16987e904da 0x1a41bb8057063e) (w 0xac44e182f1076e 0x1fb418e865d0d5e 0x15e30282cd08ba 0x13e439d83d10a71)))))) (q (q (q (q (q (w 0x1f9c29d85150026 0x156c2b987e50abe 0xcc44ba87e90aba 0x11bc1f0833712b6) (w 0x156c1f8406988ba 0x145c0dd83bf1382 0x118c178426d8b3a 0x1c9c2e88816851f)) (q (w 0x91c11e8013051e 0x238211ec4a30492 0x1c9c04b83e7046a 0x8d644a8336812f) (w 0xfbc2b9851516e2 0x21841918817012e 0x157c14e805b0faa 0x8f414785550aba))) (q (q (w 0x241c251829d00b6 0x174c25340978336 0x126a04bca63012e 0x111a11ec4d70296) (w 0x16c18f82c9162a 0x118c1988691053a 0x1782123c29d00b6 0x3845b4852d0112)) (q (w 0x205c401894b0106 0x1ee44338861175e 0x199414e882710ae 0x91c091864b0c66) (w 0xa742af801300b6 0x298c11e83f50376 0x2c642c783230ab6 0x157404b829d0632)))) (q (q (q (w 0x149455c85728113 0x12d410a8a51012f 0x66c044821b04fe 0x25c48340898aaa) (w 0x174c10a85550336 0x8f61f789f2812f 0x2b32123c11b0ad1 0x15a42be811b07ea)) (q (w 0x157c00982dd04ca 0x66c14e85150a4a 0xcc438189750b1e 0xc6458c855d0ab6) (w 0xa42147c089012e 0x9942fc8c770a56 0x31a43f74291853a 0x1dbc2af80130522))) (q (q (w 0x48c332828f0ae6 0x8542c785a30ab6 0x25c18c8b190aba 0x22419185550336) (w 0x1fbc15a8b48812f 0x2044122885a851f 0x994180852b12a2 0x48c32585f7051e)) (q (w 0xa742af855b0026 0x22404b83190646 0x25e09085688113 0x8f2044c55d0111) (w 0xa7c2cc423d8a4a 0x185c2f786ed0d96 0x2d24122c2c1058a 0x8243fb87950523))))) (q (q (q (q (w 0xa7e198870312ea 0xac60d482330dbd 0xd8214fc319053d 0x156c2d4829f0632) (w 0xa3a14fc323195a 0xc643fd428f8632 0xc8c14e828f053e 0xb164748568853f)) (q (w 0x20e42ad8afb0489 0xc04164812902f6 0x9941048b6912c2 0x25d409185f70cca) (w 0xa7c16283310e06 0x15a2166c0890652 0xc8c16688090252 0x1d92166c29f0112))) (q (q (w 0x156c164824509a2 0x1d343ab875f1692 0x25d438182c5059a 0xca4104829f0662) (w 0x202214fc0890646 0x4a4422406180c2 0xa6c4428b688253 0xa7e2ae829e858b)) (q (w 0x1daa162c2c90589 0x117423a41298252 0x9fc166ca6305e2 0x4a2180c21b0946) (w 0xa7403083011922 0xa7c19183290112 0x25345a4406185fa 0x4c2ad85d50862)))) (q (q (q (w 0x18603083230abe 0x128c13f82fd0599 0xa7c14e80610436 0xc8c14e828e80c3) (w 0xc64180406180c2 0x18614f829d00c2 0x1ae124806b0141 0x149a050c683066d)) (q (w 0x10cc086814b016e 0x126c185810c8253 0x52e0dd87e30252 0x56445180d102c9) (w 0x117413884b50d6e 0x51c24087730932 0x128c3f181290376 0x52e0a583f70236))) (q (q (w 0x52c560852f019d 0x926156893e8297 0x10ec4ee83f90c41 0x15743ed87e10fca) (w 0x54c22e83e50fd2 0x16c53f83b70202 0xcc434887e314de 0x15c22e82f108de)) (q (w 0xa3e297853a80af 0x133c1478329031d 0x188421784290af2 0xebc0a987db0fc2) (w 0xbc424380570202 0xf94198870308ba 0x2d4a0c7c45d08de 0xf9c03e82611232)))))))) (q (q (q (q (q (q (q (w 0x1a203ecac10f7a 0x154c1938a31049e 0x15c08087e90652 0x1f7c22e807d0e2a) (w 0x181c080831b031e 0x1a6381833080af 0x2da203ec0d10799 0xafc0e941018592)) (q (w 0x17046018c44831f 0x23f426441d3833a 0x128c27684eb17d6 0x6740cb8b1311ee) (w 0x3ec2a141978336 0x65e0cb88508337 0x136c3b081210f01 0x1f8c0e98265064a))) (q (q (w 0x65c02f83150ff2 0x6765ce8334832f 0x122a0e9c3250e95 0x10d4245424f84fe) (w 0x2e44c8841f068e 0xa3e64f877684c3 0xa7e0cb8a6f1669 0x221a166c19706a1)) (q (w 0x65c4834301832e 0x2e0cb800a8643 0x29ba003c197000d 0x65c5264323832e) (w 0xd1e0cb837c8687 0x12ca1a5c1970791 0x65c53f4351832e 0xdde0cb895886db)))) (q (q (q (w 0x5621bec197159d 0x65c26c4159832e 0xebe0cb8526871f 0x16021dfc197174d) (w 0x65c54843c9832e 0xf460cb8a28879f 0x1dba0adc19702b5 0x65c1bd43ef832e)) (q (w 0xbbe0cb82ee86f7 0xb7a03cc19700f1 0x65c0a742df832e 0xfc60cb84e8829f) (w 0x142a157c197055d 0x65c09443f7832e 0x65e132852a8253 0x109c0568a230815))) (q (q (w 0x21c1ac85b5033a 0x2b6172834f008a 0x16da1e5c3cb019d 0xcfc19d801303e2) (w 0x174c10743f98fe2 0x107e2ad88208817 0xcec19c80a11535 0x6a411a84fe8143)) (q (w 0x157440f855f0f86 0x109e411833f0672 0x111a034c0690afd 0x72619e83390392) (w 0x67439c8c39104d 0xce40e4846508c6 0x109c3ed8279067a 0x10c606785ac8393))))) (q (q (q (q (w 0x22c219c55f0f85 0xcec19c811b0f6e 0x10ca21ac7791046 0x10d41d780d10212) (w 0x208c19d83390ef2 0x20840e483f88867 0x10cc40c855b0abe 0xfe420f41c99046)) (q (w 0x12a43ac831b0abe 0xcec0ef86a1091a 0x72440d805f067a 0xc8a0e4c4270fb6) (w 0xfe613f829914d6 0x1a20e4c1c91045 0x1a60e4833d067e 0xcc412c89751165))) (q (q (w 0x2fac402406980d2 0x72621387db00be 0x158c0f385b71041 0x8bc11187c3045a) (w 0x1cc27f81a10392 0xce419882e512ea 0x207c3bc833f0676 0xce440f806901a2)) (q (w 0x1a621387db067e 0x1f0a050c0a10ef1 0x1a603480a10aca 0x286040813102cd) (w 0x72603480d31735 0x594172812d1501 0x1cdc17180a10392 0x228c3bb87991016)))) (q (q (q (w 0x16da0e4c0690246 0xfe219cc5311302 0x85412a433b8046 0x164c1e0401f803e) (w 0xdf210ac2850502 0xa061a4841701f2 0xa1620683930935 0x52219ec40d0599)) (q (w 0x1caa0a4c49d1586 0x11411f40c5818a 0x27d454b82ab1772 0x8fe03488a30c96) (w 0x16aa19fc2e709a9 0x8cc26243498802 0x12a442043938422 0x12c5f243c185e2))) (q (q (w 0x8fa1fcc0690332 0x48c59d80850446 0x1ea211fc0e705ca 0x10060bc817f1936) (w 0x10364b582f30e45 0x32a0c7c18f1691 0x17d41f280a117ca 0x1a419a846f05e2)) (q (w 0x32c1b88016883f 0x296a00bc0690982 0xf6c1ef85e507ca 0xcd4172868501c6) (w 0x128c121437180d2 0x204c628835e884f 0x6fc3f483150636 0x6fe3c380f50e8a)))))) (q (q (q (q (q (w 0xd361a6831b1155 0xd9c0df845b07ea 0x6fe2b088631082 0x10ce0a281470d71) (w 0x159c2fa82211979 0x1ffc3c3833502c2 0x8744c644358ece 0x4c05d80b5000a)) (q (w 0x32f205dc59709ba 0x97c10581cd0316 0x159c28f81610bea 0x1ec419a834f09b6) (w 0x1d9c3ff8787109e 0x17c05d818b80d2 0x4f40a2811b0146 0x51412387fe8177))) (q (q (w 0x57a123c0bb0fd2 0x40c41940b5816a 0x1fa43c3811b016a 0x123a05ac2470176) (w 0xcd42fa8cbd0732 0x1d9c0a287ff0f0e 0x2a6205ac0b5027a 0x17dc63b8b69039a)) (q (w 0x7fc38640bb8cca 0x21ac43d8190827b 0x1d1443582cb0946 0x2dc107858f037a) (w 0x2d424d83af01e2 0x6bc2b740b7855a 0x2dc41980b501b6 0x1d41f440db8fd2)))) (q (q (q (w 0x85c006407580d2 0x2645b1811903b6 0x1c8c0b68037013e 0x25ac1a880c900ea) (w 0x17d41f0845f00e6 0x132417882e5069e 0x128c42787b1066a 0x39c3c3836d0ffe)) (q (w 0x126c4da80db0f0e 0x2dc41982ad016a 0x2d42fe40758fd2 0x1bdc1214099855a) (w 0x128c04c8767138e 0x1ffc15680b50936 0x20cc3c380e710d6 0x1d63f48075016e))) (q (q (w 0x128c0de8a7505e1 0x9ec05a815b0936 0x102a03ac2ad00ea 0x1424d8075044e) (w 0x1d615680b50012 0x11ba04cc5570025 0x6bc04fc5b907aa 0x20cc3a280d905ca)) (q (w 0x36e4b584da816f 0x96405a85fd0ffe 0x56424d40f1817e 0x140048ad7136a) (w 0x17aa08cc0bf016a 0x285c1558251035a 0x2da20acc06901ce 0x39c172415b8cba))))) (q (q (q (q (w 0x4c0c8c7870732 0x158c41982770fd2 0x2d405f8009127a 0xfa05fc11901e2) (w 0xafc08a85cd013a 0x9c45a4845d035e 0x1d1201fc31d0d5e 0x1fa40068a3b0076)) (q (w 0xfc409805f0622 0xfd419a86951066 0xfe213886a8077 0x27600482770279) (w 0x17f4078c96b0315 0xc3c0f38136822b 0x87405a837d0502 0x243401f89548233))) (q (q (w 0x39c61887e90e8a 0x155c06881191066 0x17d418e86af0f0e 0x80449e403f866a) (w 0x2d4004803f0026 0x15841c88b06807f 0xcd43428833093a 0x46610080130732)) (q (w 0xc84213803b10d5 0x64c08c84a30ba6 0x2cc05c8075000a 0x105c419831d0d5e) (w 0x30da01dc0b5007e 0x105c41980b908a2 0x1e1c19a85f5007e 0xc3a059c0130732)))) (q (q (q (w 0xec059800d03fa 0x123a01dc0b50402 0x39c2268ce30322 0x1e1c01d809d0fd2) (w 0xfc20b883307ea 0x2fc05a83350d2a 0xfe26888628077 0x132204ec0b70f0d)) (q (w 0x6c41f1835906f2 0x17ac2f6862307ae 0xb940978087013e 0xcd43428557069e) (w 0xaac0e380b380d2 0x28c19882f90be2 0x1ffc132884f0f62 0x20cc07380750076))) (q (q (w 0x282c28840b78f0e 0x5b401b811d045e 0x4c048850f0b3e 0x204c0778009000a) (w 0x243404a400980be 0x1b40614037920a 0x4c00482cd0a1e 0x32406080370826)) (q (w 0x17c077812301e2 0x1404e80b70fd2 0x1d401d80b50146 0x17c08a4009817e) (w 0x2420b80b50146 0x126a01bc03b00ea 0xb2c4358b6106a2 0x2a1c17c8767057e))))))) (q (q (q (q (q (q (w 0x17d43c3874501ae 0x1b63f48265066a 0x1b41f580c901b5 0x2d401b87e904ca) (w 0x2fc03a803b0ffe 0x2e32004c009082e 0x135201bc39714ba 0x161c036c4930a0a)) (q (w 0x246034894280eb 0x2051c0690bcd 0x1a42f5400180d2 0x2de03485ec816b) (w 0x188205cc06912f5 0x1a433840bf80d2 0x30e034890e8183 0x178206dc0690ce5))) (q (q (w 0x1a42f240ef80d2 0x466034842c822b 0x69208ec0691615 0x1a45cc413780d2) (w 0x62e03483d8827b 0x2f920c8c06917f1 0x1a4335419380d2 0x6b60348c5c834b)) (q (w 0x9ba09cc0690271 0x1a461041af80d2 0x76e03481f48363 0xf5a023c069008d) (w 0x1a417041f580d2 0x80603484ca83fb 0xfea0abc06902ad 0x1a4171420f80d2)))) (q (q (q (w 0x89e0348584842f 0x32a00cc0690031 0x1a401a40cb80d2 0x1260348048806b) (w 0xac2034c0690159 0x133c2b180130462 0x11ec23e85ab0796 0x1fa416382c10e8a)) (q (w 0x76429184cd10ba 0x1af45b482bf0b8a 0x9c435b86af0cca 0x22ac4d58813134a) (w 0x213c18d83bb062a 0x121c13f85a90f62 0x133403a886a815b 0x204c13c82bf05aa))) (q (q (w 0x18240ad407580be 0x59a0ecc0d11786 0x75432e811b0c12 0xeba0ecc1d916d2) (w 0x2f3c35b42478866 0xa7c3f48271129e 0x26d407d80f50946 0x240dd83af0936)) (q (w 0xaf2128c49908ba 0x32137c27901f6 0x4c11d8241086e 0xe841cc809b019e) (w 0xddc391837b078a 0xd9c17984b504da 0x3d4180845b06a6 0x50c1af87450612))))) (q (q (q (q (w 0xc5440982510236 0x1fa424c845d0a82 0x1e1c0dd897704de 0x42401380128137) (w 0x3f4180845506a6 0x1641c885a50f0e 0x128424d89b501a2 0x26c21982470d72)) (q (w 0xa62013c0090376 0xd3443140598046 0x9c420836b0ac2 0x26e22b845907ea) (w 0x48c3f486650201 0x204c435809501eb 0xc5404d83630532 0x26e01384590046))) (q (q (w 0xb41b2824f0709 0x204c22c809b037e 0x2d32016c315004e 0xb422e80270782) (w 0x26e1c28812805b 0x9c02c40fd862a 0x1174056405981fa 0x9c42080fd00b2)) (q (w 0xe6403a81d8804f 0x3dc00987450f0e 0x204c016802703fe 0x17c1954027862a) (w 0x1660908566805b 0x1d63f785690fb1 0xde4230845f017d 0xcdc34184c91386)))) (q (q (q (w 0x126a056c31d0d5e 0x3bc06140f78376 0x14d4106811c81fb 0x2db208ec397171a) (w 0x1c4c0d84143846a 0x10d20d8c13506b2 0xe6c55041bf92d6 0x13d42a588d483b3)) (q (w 0x30c16785950536 0x2ac07781370db2 0xcdc4ad852b0baa 0x32401886b88157) (w 0x3260b68113022e 0x44e26d82a1069d 0x15d208bc24d1589 0x119447c41378032))) (q (q (w 0x4c405b423586b2 0x3b610b80ec8477 0x1fa2120c3590a51 0x114c25f42478c22) (w 0xecc264424d8f16 0xcd434283e307b6 0x94620a826a849f 0x1fba136c2731081)) (q (w 0x32a137c8090266 0x13405b427381de 0x9ee080884484ef 0x204a140c1151925) (w 0x11a4061429b8202 0x17d40508193083e 0x4cc0c7429f866a 0xab60cc80128543)))))) (q (q (q (q (q (w 0x30ca158c0d70aad 0xe8c1e742cb88f6 0xb864d682cc85ab 0xb8e19483270015) (w 0x1d12179c47b0531 0xc0a17cc2bf1196 0xc943b243038a9e 0x1f9c3fe80970623)) (q (w 0x25e18a878500be 0x28e0518679073d 0x4a441f81fd0621 0x17c42587ad0ffa) (w 0x33c18a80970f0a 0x166c1ab829e812f 0x25a0fec31d0d5e 0x20c204bc8630aba))) (q (q (w 0x1f9c3c280970206 0x484188409780be 0xc543fe8785012e 0x40e08d856e812f) (w 0x16da188c0870231 0x4a195c04b009a 0x148419041fb83f6 0x20f21a6c2990b66)) (q (w 0xb921a8c7a300d2 0x1a4430409f813e 0xd9615f84be86bf 0x126563804909ed) (w 0x1f7c18e84b102b5 0x1efc2dc415b9012 0x32cc0774367813e 0x59c026824086d7)))) (q (q (q (w 0xf94507813f0102 0x228c348868306f2 0xcdc178846f01ca 0xd642da81230662) (w 0x896073822486ef 0x1fcc3fb879506ed 0x2435c43799006 0x2174427837686f7)) (q (w 0xcc44ba840114ea 0xcbc1bc877486fb 0xe1607280b686f3 0x1f84073879106ed) (w 0x10041bb439b81ce 0xdaa1d9c33112ea 0x110c06580df01ca 0x1e2c43387b907fe))) (q (q (w 0x118c54185db10fe 0xd9a065c32f08c2 0x3bc362436b8736 0x48c28780128737) (w 0x5ec0bc822a8783 0x3ae4fa80ea878b 0x17d43c582190e4d 0xf7210cc3351402)) (q (w 0x1a14222878b00f6 0xcd410c846f1402 0x8660738ac080f7 0x11fc1b6854f071d) (w 0xd7e3dc835e8797 0x215a1e7c45d0699 0xf4c24843d58a92 0x139414f43d38992))))) (q (q (q (q (w 0x1fdc40187d7053f 0xf5e19a86b306ae 0x219c20f8193002d 0x17d405088570fda) (w 0x42c22b4017866a 0x212a085c0570fce 0xf6636c84e1006e 0x36a063c45d018d)) (q (w 0xb140d943db88d2 0x36c30f851b0b22 0x6c05b81150d96 0xb44077401b8466) (w 0x1f843f380c3072e 0xb1619a85f50142 0xb140fe819307b1 0xf4c00b84a509ca))) (q (q (w 0x2842c186b306ae 0x17d40b38087069e 0x6642474017866a 0x7f4236841e858b) (w 0x15742a682c483fb 0x228c34280c687b3 0x31e091833508de 0x16321eec1990975)) (q (w 0xf541e28b49034a 0x8cc11886f50c66 0x2fac18e812301ca 0x118c045809f0332) (w 0x126c16a833c813f 0x99451242d58282 0xcf640187ed0ed6 0x8da063c3e7018d)))) (q (q (q (w 0x6c4a5423785a6 0x4bc095884f10c6 0x13945f583c5049e 0x13c404582c50aae) (w 0xc7435781230c66 0x1594009886b0ffe 0x1fa200dc55d0ac2 0x157440943e98202)) (q (w 0x21aa00dc01b07d7 0x44c5b443fb8aba 0x44e18e865d0242 0x55a205c55d0ffd) (w 0x25ac20e8cbd0946 0x1ec442780090ece 0x61c08644138116 0x12e420d815d030a))) (q (q (w 0x6ec3dd84130376 0x61404f832e830b 0x15841ec85650026 0x157420583fb0036) (w 0x27e1d7832e8037 0x157400d80f507f5 0x3d6081834e8037 0xd3a00dc01b07d5)) (q (w 0x13ca081c2e50622 0x59c63b83c5034a 0x4407786d8830b 0x284007803705a2) (w 0x1f5c1b08357072e 0x1fd43ca88030ffa 0xcd42fa831d0d5e 0xc460cd800e830f))))))))) (q (q (q (q (q (q (q (q (w 0x21f45e188450026 0x10c05e842287d7 0x10c2a183808087 0x2b6a05ec45908ae) (w 0x25dc23540438086 0x2f402180050b7e 0xcd42fa83eb01a2 0xd9c43e85da8087)) (q (w 0x9ca05ec3350bea 0xffc03f836f0f96 0xcd434a85c3155e 0x11bc17883310e06) (w 0x1e8c1bb883c86cf 0x32c2af801306ce 0x101419a86a10bea 0x37c07283310e06))) (q (q (w 0x6c2ad832f017a 0x5a021c01b0086 0x61c02187df0986 0xcd429f86a10d9e) (w 0x2072021c01b0ab6 0x29424e82810946 0x155c0cc811b0656 0x11041d6855f0026)) (q (w 0x3c1bc80030022 0x1ff43eb87fb06c2 0x2aa05ec7951006 0x8c44a584e50356) (w 0x2fac3b2876b0ebe 0x484097824f078a 0x6c0cc808b1262 0x18cc18e86f50d5e)))) (q (q (q (w 0x2f41ce80ab8246 0x6c02182070ab6 0x219c2f184f28197 0x7400780ef10ae) (w 0xe441d68a9b0006 0x4bc0958beb093a 0x1a142ab81990236 0xcc438187cb066a)) (q (w 0x157c00989c107ea 0x156c05e80cb0972 0x32e00d8043040e 0x1641058953046d) (w 0x2fac0908b6902d6 0xc7432e87530156 0x48c2fb83350bea 0x1663c887ed0fc2))) (q (q (w 0x15d416982ff008d 0x163c2eb85471692 0x15fc2bc826904be 0x16425c89c107ea) (w 0x1fb43c887e70a76 0x2f406587e50fc2 0x81c2ad83310e06 0x200a021c01b0086)) (q (w 0x4cc00b40479922 0x9ec00bc3350d42 0x11c18e865d053a 0xcf202cc53f0d9e) (w 0xc7432e829d0202 0x2182055c1230bee 0x2d24080894d09a2 0x19744e083f50afe))))) (q (q (q (q (w 0x2f61988703063a 0x99405e84b90155 0x156c02c8207008e 0x1272021c01b0086) (w 0x11e08d81210162 0x1ffa02cc3f500c5 0x15340cc40638086 0x2c61be832e8157)) (q (w 0x4bc09584150501 0x155c1cc8199030a 0x3c00883110026 0x17d418e865d053a) (w 0x1ec40918633066a 0x2c41f48441109e 0x2c600d831d0cba 0xc7432e81010fc9))) (q (q (w 0x10c058886a817b 0xecc197404380c6 0x1b64118854a80c7 0x2c60cc81a517d6) (w 0x32e0f682110a6d 0x203c405831100c5 0x46c523826e80c7 0x7c42ea816b8672)) (q (w 0x207425180630026 0x6c39b820308e2 0x10c40888170fde 0xcbc18885f880c7) (w 0x1fbc17882430b5e 0x9ba0c3c31d0d5e 0x3a0f6c11b093a 0x128c0f680751152)))) (q (q (q (w 0x14d40098391030e 0x14fc36787ef11aa 0x80e4088981057e 0x50c2ea81ab0231) (w 0x11a42d8801301b6 0xbc40c381ef06ea 0x1fbc40587990992 0x260429f86cf101e)) (q (w 0x5ac01041879022 0x75a0b5c7ef041a 0x5ac262859304be 0x80c0c384a3077a) (w 0x260440881d100c6 0x205c3f787990ab6 0x17dc1988975101e 0x10c29f86cf0246))) (q (q (w 0x30436e40638036 0x7bc1ba87cd08d2 0xa9a0c3c4c905e2 0x30c18887d90326) (w 0x7bc1ba8469065e 0x1e6426482f10486 0x17c418e86af1016 0x1fbc46a80130662)) (q (w 0x14fc3678535009e 0x150a027c80f0aea 0x1d41a7800f01a2 0xe4402784a303da) (w 0x1fbc46a85350026 0x20444c0853f0d9e 0x48425c8756809f 0x1fbc010816b04de)))))) (q (q (q (q (q (w 0x12bc21283048043 0x128c3f781330242 0x5413481da80eb 0xd3c2b384db02ce) (w 0x152c36e866f00ea 0x151c0108187077a 0x205c3f7880b009e 0x48c2fb83350bea)) (q (w 0x2604031853f0d9e 0x10c2ad88110036 0x7b2010c0431026 0x1d5c25c85fd00b2) (w 0x1fbc08d826f0242 0x14fc36783310e06 0x13e2ad854c8087 0x2f0c5db85ff01d9))) (q (q (w 0x440098115016e 0x17d414e800f0abe 0xe7202cc3350d0a 0xe5c02c83d71786) (w 0x1fec40187950fee 0x17d43fa812d0262 0x15343fe801b066a 0x62405d404f809e)) (q (w 0x4c0f8808b030a 0xa74007855f0022 0x324426140598c66 0x1974091883900b2) (w 0x20fc19a85f5063a 0x4cc42281330ab6 0x6c02781331082 0x2edc197404f8042)))) (q (q (q (w 0x128c24e80f70722 0x157c24a801304e2 0xc7435787fb001e 0x12fa02cc3350d0a) (w 0x200c0108059056a 0x218202cc7ff0036 0xe7419a8685176e 0x12e407b832f10d6)) (q (w 0x46c023876b0722 0x112419740478242 0x126c07b816307ea 0xf5416784a3030a) (w 0x4424a84bf04e2 0x46c2af800f0026 0xc7437a86af0cba 0x18cc19a86950bea))) (q (q (w 0x4040a540638246 0x126c1fa8a0e80eb 0xcbc23182430946 0x46c03180bd00ea) (w 0x1a5418e86af0cba 0x11c010801b066a 0x84027811b00b2 0x17f43b340638036)) (q (w 0xe415d40bb8376 0x61400982b70073 0x10bc18f82bf059e 0xfd4223836f017e) (w 0x3440b180e50936 0xf542b784a3076e 0xcbc2318a010486 0x197409084870176))))) (q (q (q (q (w 0x17d418e86f50d5e 0x48c31983350d2a 0x13c08d8059008e 0x11e031801b0042) (w 0x27a027c0fb001d 0x59a02cc0d101ce 0xcd42fa806399b2 0x27e02387ff073a)) (q (w 0x21ac05dc55f0559 0xd9401c40bd808e 0xd3c06881990026 0x1fa201cc047017a) (w 0x1ec4427884103fa 0x2f405d8039069e 0xcba04fc047013e 0x200c3eb80e700ea))) (q (q (w 0xe8406740bb8042 0x6ec094859d05c2 0xcbc3a484b9011e 0x44c07380d70ed6) (w 0x3f2047c0d10fda 0x108404084e50852 0x280412183b70486 0x37c3f087911212)) (q (w 0x1abc03a832f13ea 0x17d40b380150d2a 0x197405d808f066a 0xe4023834f063a) (w 0xe600d8021013e 0xf7c1d8804d0145 0x55c0b3404795fe 0xe413783dc80eb)))) (q (q (q (w 0xcd435083d2811f 0x2a4139409f8b86 0x1cbc04f808109ca 0x170c00a880b0f32) (w 0xc7435788090b36 0x9bc40b83350d42 0x23e01c808f0fde 0xfd41978463141d)) (q (w 0x1d5c25c85fd01ee 0x203c3f7811b0242 0x204a04fc3350d2a 0x27c0cc80130abe) (w 0xe4010808f102e 0x15a43f4401b8036 0x172a010c54d0ffe 0x8c17940399822))) (q (q (w 0x27e0438bfe811f 0x7dc051c35d1535 0x83436c862501de 0xd5c0508535006e) (w 0x17d434285b70d9e 0xe5c29f82d10d5e 0xd843fe831d066a 0xa8401bc7950ff6)) (q (w 0x156c3fe40bb8ab6 0x1fec66c8241072e 0x255c0678348817b 0x2f422184a30532) (w 0x157c009833b065e 0x6c1ec80bb04fe 0x97c12784c48177 0x17dc0458c0d11aa))))))) (q (q (q (q (q (q (w 0x2fac065839d0246 0x20fc2688b4903a2 0x25d43d187f50ab6 0x14fc367883d0662) (w 0x29aa05ec0bb07b2 0x69c17482ef097a 0xcd4045873d0bea 0xcbc1a8801301b2)) (q (w 0x2fe13f833b0abe 0x2fa06cc0f902bd 0x6c1ec80bb017a 0x2ec15087fe8177) (w 0xa6205dc0bb1082 0x8c05ec3030646 0x128c1a48298817f 0x8206fc32f0886))) (q (q (w 0xd42010c0bb0ab6 0x39c3f440ed98fa 0x1ffc05f832f0b36 0x6c010855b1082) (w 0xdc3fa40218176 0xcbc4b0810a806f 0x4cc2cd80eb01a2 0x17dc19a86a10bea)) (q (w 0x3ae01b80bf8246 0xfd41ad847b02b5 0xcbc201815881ef 0x3fc2bf858f01ee) (w 0x99426881d90196 0x1e8c3ef883f17d6 0x17c401b80eb107a 0x14fc36783310e06)))) (q (q (q (w 0x2fc42040378036 0x2ec1ec80370ffe 0x7d422540378042 0xcec197835901ce) (w 0xd5c050809f016e 0x1abc2fa869505a2 0x1ff418e8335072e 0x1fdc3ca87fb0fae)) (q (w 0x37c0678418817f 0x3ae06780bf01bf 0x3ac19d80ed065d 0x1ffc06780de81d7) (w 0xdc075884101d6 0x2ec1ec801b0042 0x8bc0bb8ac88043 0x13bc1c382d500ce))) (q (q (w 0x3344284846b01a2 0xa541f0838d0012 0xd0c2b280130116 0xde00d85210642) (w 0x154028804102e9 0xb5424e896b02ee 0x10666886b90746 0x2f4c2de8b190019)) (q (w 0x1424235844f052e 0xc8401b8029082e 0x1594009808b0a42 0x158412581b90042) (w 0x1d9a01bc01b0aba 0x128c25c896b00ea 0x7a028c84f0f62 0xd0c037832902ee))))) (q (q (q (q (w 0x19e23b81c0803f 0xf841c6801f0019 0x10407d8306803f 0x34194897d12d6) (w 0x127c0dc801319a2 0x159403383210686 0x7c01484170036 0xdc24f80670642)) (q (w 0x22c2b0824b0372 0x842b28013052a 0x7e2ae840b0036 0xba41b68b390191) (w 0x25bc3a281bf00a2 0x155c63b8c3101a2 0x4442b180130116 0xcd42fa831d0cba))) (q (q (w 0x1574010801b065e 0xe8c1a14029803e 0xfb42d38c1b0972 0x46c004809d12d6) (w 0xde2b280988013 0x7c01480090589 0x262ae80210036 0x6c00fc3470699)) (q (w 0xae402a83c88053 0x1b424e8149081a 0x4141e182e9064e 0xd0c241814f04aa) (w 0xe3c19082530436 0x117413f8aa90ac2 0x10600d8565069a 0x1041a280510ab1)))) (q (q (q (w 0x9fc2b280130116 0xa42ae801b0ac2 0x1402004c0210012 0xa619084770a4a) (w 0x15fc29a828b0989 0x12741fa83910af2 0x1ff41b080290936 0x1e5414283ef0ab6)) (q (w 0x7d2020c3310e06 0xddc5db80e504ee 0x8cc1188041065e 0x46c0528717045e) (w 0x155c2e8859f049e 0x157c0098cd90332 0x1a1409187950fee 0x14fc36787fb066a))) (q (q (w 0x24c403a40558036 0x19e42387a90ec6 0xc8423b85250071 0xd0425740398036) (w 0x11743558227169e 0x7422c80b70502 0x12741c88a9b06a6 0x3441198231078a)) (q (w 0x46c090812f0256 0x93c32e86850c66 0x48c0cc855717d6 0x110401c831d066a) (w 0x22c02a829d090e 0x7d201cc55f0026 0x128c25c82f10ebe 0x216c0d9894a80db)))))) (q (q (q (q (q (w 0x1b424e83910482 0x100405c81150c3e 0x4bc09580e50466 0x25d4319811b0242) (w 0x155c5f5824f0bea 0xcd419881230332 0x22c2ad8039065e 0x15414e855f0026)) (q (w 0x1560fa83768073 0x82037ca470481 0x19a01cc0090072 0x8b2033c4a30972) (w 0x127402e82e3036a 0xb9c2c540758282 0x1d603a81768133 0xb940688c110ad5))) (q (q (w 0x341178064813b 0x5840bb872306f6 0x1d4032400d8972 0x10f4268872107ee) (w 0x57458c83f50b1e 0x8b2005c5630016 0x60c0c082bf0b9e 0x1cc006800b1896)) (q (w 0x6540f2808d013a 0xe442e80c7031a 0x2640cd80210012 0x354113400b8036) (w 0x8cc118884f0e8a 0x6642ab83c517d6 0x2c009837f0116 0xc74091865d0c66)))) (q (q (q (w 0x2401c87ff0036 0x46442780548017 0x93c172816701ca 0x2b2006c3350bea) (w 0x3c402a815307c6 0x1a541ac8713109e 0x21c04080b7066a 0x1a541ac8713001a)) (q (w 0x100442e800d866a 0x2c197833112ea 0x8424380390ffe 0x70c2d6400b8012) (w 0x24005801b0376 0x14424e40398042 0x59c583811b0722 0x19619a86850bea))) (q (q (w 0x21740348163031d 0x19419889750802 0x121c01c832f0ffe 0x84005855f0012) (w 0x1ffc2ad84308073 0x12d417740738376 0x2ccc08d82e9093a 0x90403481990722)) (q (w 0x1e543fd8073065e 0xd6a039c08b090e 0x1d60dd827f068e 0x1e4084835306a9) (w 0x26d41c880d101f6 0x1e60dd84a1075e 0xd4c2ce83911535 0x13bc16f845b096e))))) (q (q (q (q (w 0x1d4209814106f6 0x46c0b3860f0d06 0x6ec06c840f00f2 0xaba03cc0730116) (w 0x5441938525067e 0x19c0678253005a 0x1b4037402d8ab6 0x464032824f005a)) (q (w 0x46c09080e50802 0xcc40cc855712ea 0x22c0398079065e 0x2400d80390026) (w 0xa32004c0210016 0x2e0dd827f068e 0xafc1658c8d161d 0xb65588b3b0e6a))) (q (q (w 0x8c4127811b0081 0x4c66c81990466 0x1c5c016855f045e 0xb63eb80c70112) (w 0x13445a480cb0489 0x4ec4a587208073 0xb5c60687428083 0x116402b847b04ca)) (q (w 0x12741c88a9b06a6 0xa1402083ef0052 0x22c117811b01a2 0x31c5f581990aae) (w 0x18cc19a86850bea 0x4c2ad81230bee 0x802014c02d0abe 0x6c405b813f07c6)))) (q (q (q (w 0x1184389819d0102 0x39c54b89f5013e 0x1fec3eb836b06b2 0xc7435787f70f2a) (w 0xb619a86950bea 0x1bc405984e10b31 0x40c09581c70582 0x39c4fa8225142e)) (q (w 0x17c419a85f504ca 0x2c2020c3310e06 0x155c12788d501ca 0x156c61687e70a76) (w 0x10042af80410026 0x16a4014832f005a 0x14fc367833112ea 0x6c01080090aba))) (q (q (w 0xdc202bc7ff0053 0x4ac02883c5148e 0x664045811b025e 0x110427885650026) (w 0x15c3f481230c66 0x14601080290012 0x10611281790081 0xcc42f887e90ffe)) (q (w 0x6c2d48051065e 0x28f2028c0290012 0x1964f5848b07ea 0x13ec163851505f1) (w 0x5e40bf87a915de 0x19e19889750be2 0x213c204852d15dd 0xcc42f88199034a)))))))) (q (q (q (q (q (q (w 0x17d404f81230c66 0xe45f5406d866a 0x158c42e884f10c6 0x25d42d4806d0026) (w 0x14fc36783310e06 0x1fa402b80670036 0x6c02880090052 0x1f943c8800c8073)) (q (w 0xe4197802d0082 0x16a402883310be2 0x2401084870036 0x7c010400d8052) (w 0x3d2014c01b001a 0x15743f480e7079e 0x240108029065e 0x124a014c01b001a))) (q (q (w 0x86406785ad0492 0x1e440a5832f00d2 0x69a016c4870fca 0x1594009808b064a) (w 0x14ba01cc3350bea 0x14ac1cf404180be 0x464097867b06e2 0x22c1e28199049e)) (q (w 0x9940918633091e 0x39c028c48709e2 0x291a02bc0e301ba 0xd4c1b18a9b0642) (w 0x1ffc19083fc80cf 0x19c22c84790602 0x159400981990236 0x1cd406883350d0a)))) (q (q (q (w 0xe4073832f00ae 0xb1202bc03701ae 0x15c01c83af0236 0xdc06880e7065e) (w 0x1a623180f480af 0xcd42fa809f00a1 0x11ec63d87fe80a3 0xcbc028873505ea)) (q (w 0xe407380dd01ae 0xcba01bc03700ae 0x15c01c80e7003e 0x4c04582e5006e) (w 0xc943a9401f8aca 0x7e00f8040806f 0x25aa01cc05f0fd1 0x48401b4041864a))) (q (q (w 0x10ac203403780be 0x24c2028c57f0af6 0xc940874057864a 0x17c2b4812880db) (w 0x5c420406f865e 0xcbc03785690832 0x17d4367804113ea 0x17c01c83350666)) (q (w 0x14f200bc01f019e 0x158c00b40418722 0x1d1423d845880df 0x19ec1cf8a9b06a6) (w 0x35c1e2824f0232 0x1a14068816301c6 0x4bc0918633066a 0x2bc4161886a80e7))))) (q (q (q (q (w 0x154457781e9039a 0x1440cf81a90752 0x46403986bb0d1a 0x4bc0958163078a) (w 0x48c31987030a62 0x39c19780e3090e 0x17c413280170aae 0x15a403780130662)) (q (w 0x5c0368568802f 0x46c02c8556802f 0x4c00b80ab0332 0x157c00bc03900de) (w 0x98c0d480568073 0x17c40f8841104ca 0x7c09186330662 0x1641d4883c80af))) (q (q (w 0x4cc2ab811b02c6 0x175400f81f100ae 0x4c2ea80370026 0x5c2ad80970072) (w 0xde21482f0802f 0x24201cc0b900a9 0xaac042826704ba 0x15e19885f105ca)) (q (w 0x1fc02cc289035d 0xb9415582a9010a 0x5c3ff406d869e 0x1e5405f83d680df) (w 0x39c19781290fea 0x7c02f80cf0fae 0x6a4036801700de 0xcc42f887d70ff6)))) (q (q (q (w 0x1b600f805f002e 0xe7202cc0590551 0x2cb2036c06f00da 0x336420f820f0982) (w 0x1a143fe87950fee 0x17c3fd87d7066a 0x1ce00b801f00da 0x18d411c81ad0409)) (q (w 0xfe40e78139016e 0xea42a8832b03d6 0xdcc0398cd90332 0xcb40d482dd0bba) (w 0x1ff43fd87950fee 0x1b41b0833112ea 0x1f5c06e80e3003e 0x1bc1ce805f002e))) (q (q (w 0xb9466c839c80db 0x1b6037801700da 0x6a404280590555 0x2d40fc4045808a) (w 0xea42a8804b0416 0x12e06e80e302c6 0x14c43fd879500c6 0x7c19a85f500da)) (q (w 0x12ec00b805f0fae 0x336425d401f80da 0x5c036801f05ca 0x5940228168802f) (w 0x251a00fc8a30c96 0x13440d480198032 0xcc44ba87830bbe 0x1db43bf83330d9e)))))) (q (q (q (q (q (w 0x5c3b9404583e2 0x18e00b878680b3 0x6446a406d8ab6 0x1dd4022839c8033) (w 0x1b42ae8097002e 0x45c5c1404580c6 0x17c3c5878308ce 0x17c09484df002e)) (q (w 0x1be2ae80cf00c2 0x1df401283f303a5 0xcd435080170eea 0x114036806300de) (w 0x16b2022c05f00b2 0xe7202cc4931806 0xcbc3be8129032e 0x1d2c1f3807b0a66))) (q (q (w 0x17c0b9816f0e22 0x1dd40678097008a 0x18c00b84df00da 0x1df40cb809280df) (w 0x1d2c2af84a90026 0x128c2c7871102e2 0x314233865903c6 0x1434037872b0346)) (q (w 0x11402f806109be 0x1e0c3ba809700c6 0x48c2fb83350d66 0x1b400b831d0dea) (w 0x251a022c0630aba 0x10fc009406399c6 0x1be10e870c80db 0xda2039c21d08e5)))) (q (q (q (w 0x87417b4079843a 0x1fe10e831280f7 0x15c2040c1ff0025 0x5540094085843a) (w 0x21e10e83c08027 0x5c02f80450ee5 0x5c6488776802f 0x11600b801b0f16)) (q (w 0x172c2e38a3716ad 0x25e00687748127 0x2e05e800b0045 0x15ea011c0171025) (w 0x24a04cc4e709c2 0x3a4077409388f6 0x1d14049805b01c2 0x14b404182bf058e))) (q (q (w 0x10241238aef0556 0x1ec4427885d0ffe 0x192c319829d0046 0x20e19887030246) (w 0x2c02d806310b9 0xa7404180cd099e 0x11425d833112ea 0x5f428a85c88017)) (q (w 0x115c1a983f509fa 0x192c15580d108b2 0x11ec19889750246 0x156c005406380b6) (w 0x25c3f7400b8ac2 0x10c2b44083802e 0x2c00b88111302 0x20c00b8787001a))))) (q (q (q (w 0xfe01f885c8087 0x2042021c48f0085 0x10c00b87ef032e 0x343c340438016) (w 0x162021c043002e 0xa7402cc4930526 0x5c01440438086 0x2c06780171026)) (q (w 0x10e3c380450086 0x8c44534083873a 0xd84148409383d6 0x25d43fb87950b52) (w 0x18cc04983310e06 0x1fbc3fd80450246 0x16400587fd002e 0x114005829d019e))) (q (w 0x1d603a833a812f 0x10c041855d012d 0x7c40d48018812f 0x1e64408880f1302) (w 0x26419986cf12ea 0x66198870304ca 0x2c04b80831692 0x9d802e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,864793395317973023),(5,15772106807),(6,864793390754570271),(7,126456119214201),(9,16643981358),(11,1581242),(12,579425458704253483280283131951),(13,136352328269855),(15,1072090532207288853196399960086),(16,981890284365815839),(17,16107651136),(18,128657490796574),(19,131955825270898),(20,1040437079521632287),(21,842274297670066290),(22,616563660879258891955992969247),(23,102816619323506),(25,104584702257691367991140371),(26,2028461336663004930983957629059078),(27,5906276435),(28,47522233581461036846764319788427755530),(29,131956093706387),(30,1121499123901980838),(31,1080992568865349731),(32,914293953456300074),(33,16107651127),(34,16644522039),(35,454634856566628982002297147014175602622470),(36,2454456318477390952912589036994591),(37,2150190451166623591223145204506647),(39,1035946124077359225),(40,916177787546131378791088799762),(41,104580717454762406530474014),(42,1010193832474663911887219212319),(43,19109822904840388723010964683852341270),(44,1121520564512931954),(45,14362787926),(47,1581239),(48,16174653495),(49,41375953782828998407182735672183504934),(50,7505108120034717828284770050531426),(51,827013769789359056083864641567),(52,986354844686344214),(53,72845455256526777952116872),(54,6899902023371278147630),(55,8633918497493259206703),(57,569508639874070957905968783407),(58,136905372655730),(59,70730646931578211273465906),(60,105557411618838),(61,8486470650642897723439),(62,130872971774374953070288910),(63,8633918500242038349871),(64,131953946189870),(65,12482699310),(66,69521204589647310141702191),(67,131954281414703),(68,132505849405495),(70,1121514516997619865),(71,1121516168412340338),(72,264949393471234821048244518918),(73,91277847448042775972798509),(74,1117024664419754118),(75,12482723895),(76,203417369485362),(77,136355549544630),(78,1035930176594575415),(79,157233854013447),(80,157236269932555),(81,12322888952684684238855),(90,1823976541990764550),(91,1841990940500246534),(92,123623216985037856336625674),(96,1824012830304206920),(97,1747451636638908488),(98,1585403418477559838),(102,1121525514999611506),(103,15705358563),(109,1837523629186318408),(119,1751918947952836614),(127,916146359274931756155043266610),(128,175929981149239),(131,2029367053930492846102),(134,1017933926738837618),(142,7342497225312351914061631659786246),(145,432),(146,70730646814484620961529886),(147,9150639022727563444238),(154,12618090917005437362198),(155,2332742054721878693805620354924578),(158,15089589791726120427526),(161,517972787999858726),(165,986406528108871734),(166,86743637538542289527496718),(167,1121495274805854322),(190,63779392602162),(197,8276050094276458866470414835089418),(200,14942074387581001416719),(201,14351814606019314769930),(203,517972784979566639),(204,3154370586),(210,14351832620417824284678),(214,1837523629790265373),(219,1121524962425192562),(220,1121523315976364201),(222,136903291977842),(228,105563317559360),(229,1058470171944526011),(232,1612345298024603689),(234,842273745968218226),(235,70730646814484620961644594),(238,117659959230487),(239,3506368),(240,2351296),(242,837768498751094899),(250,1837523629521952844),(253,102815948431406),(259,1117025213437550707),(265,515041091276016255618669183112),(266,62476170258210127769589112657001414690),(267,224307083698201),(269,136903963025522),(274,93695994163116321102151711),(282,463918592455548942),(285,123616022516156679825014790),(286,9187564045973415370897),(287,282276625491981290012196331551),(288,56630687907854),(293,15705333875),(294,136349642924062),(295,630798),(296,792374110366181863118170431506),(299,65289927034732198289293326),(301,108816532174561988472799270),(304,75264487744113822135902359),(309,11289668611578937106450),(310,12323506033806040154126),(311,8043645209524696244251),(314,1121520564580032626),(316,102816619585650),(318,102816350888050),(319,16712114290),(320,212942008510136900825406062598),(321,950359589014364275),(323,136905372303390),(327,136352328237086),(328,503677388429974210691872597981805911834658),(332,136903963377778),(333,1441283835039785015),(335,7139707792201398191346913078665239),(343,9187496483181502464114),(344,30239724134425),(345,824256599686324359),(358,14228750536),(364,120410953392282),(367,9187446939189165613191),(370,2080555022),(373,15436898419),(374,13872496542212319518776),(376,753752),(381,972895730502393991),(388,118210990121095),(398,413),(400,14832853192),(401,136903762043084),(405,58830448975883),(407,14362820694),(408,420),(410,428),(411,424),(421,9187564036628237844594),(422,1121523315506872434),(423,2080587798),(431,614087777147908495059185819670),(438,136903761952921),(445,131956093304966),(447,9187559539076192723097),(450,123615874942204089880166410),(452,4362526745),(457,32946032782360415232712738),(460,16106512399),(461,1625818158386462726),(462,1974318),(466,9150620994039631102016),(467,2028471242300489109506482273075206),(468,463901001343385614),(469,1116998272919208001),(471,986406526230118514),(476,968391028141899890),(477,16107659432),(479,98967590625448),(482,166029410197518),(483,15235244200),(485,9187537015030875889778),(486,130872972157190267312922638),(488,12550733963),(493,15053088154683460649032),(502,8080637785666051260531),(503,132505379938449),(504,1121515066552057970),(516,1080990366620311591),(527,30226503194134150566371351),(528,12618608874393092939858),(542,63779392733266),(567,720976),(578,213312571277356),(580,517972787932479526),(583,1892398),(585,136904365719666),(587,136903694557298),(605,1925166),(607,8120705080),(610,4021732510230617849890),(611,2066283060076048801814),(617,194621209395299),(626,23623311433),(633,117269494144196338226946082),(643,66524816007216),(646,132502694854686),(648,1080965627676819609),(654,1837534625711849512),(660,4966629390),(661,58827831918639),(669,8634112154473641828406),(671,3408064),(674,55315034689386229911437448),(680,463901001410535438),(683,3154370582),(694,131957100691503),(698,517973337956999210),(708,66527433523256),(719,29058670640),(720,1044962120431878259),(723,70730241085215083955568755),(726,136904365981810),(729,136904768684146),(731,58830449360938),(735,981904029939548275),(748,8670956105778502656114),(751,896339319089083022074815307806),(756,14315123789751604543522),(759,15089887040847405711394),(760,3449143),(761,3481903),(762,3514655),(765,7261682063566002567025611843829807),(768,1734183115005848895502),(773,6107627549),(793,3547439),(796,3186995),(805,3547447),(806,1504258906229432337),(818,3547457),(833,3481935),(834,3514703),(842,3514711),(848,3514715),(857,3514721),(860,131951194357894),(871,3416427),(889,1116972981198831736),(897,3449203),(920,1121523865061089449),(979,8120926288),(996,13097638680886774136866),(1084,1053905541636317214),(1088,2941215),(1098,3481959),(1105,3547423),(1116,1080956830509482038),(1119,122105197422654854925770786),(1120,11437526296992653131814),(1149,2066283061724846407694),(1156,1117010367546597430),(1158,1121496924475826326),(1165,3416411),(1175,216198623187427350),(1182,1053962723422060682),(1187,13208332681418425950255),(1188,3416435),(1197,3481963),(1216,8634112159971199967296),(1231,102816485294234),(1233,1121530462131003561),(1235,129207314784410),(1248,1053963273782313164),(1264,100616656593031),(1274,1288077325875011610),(1280,8120885328),(1285,53199119357155448965939336),(1287,1540287703315832914),(1319,120960976511003),(1322,1288114711418036255),(1355,1288077325875011598),(1370,981904030141407378),(1401,128107534688406),(1407,1504258906229702670),(1411,12323506031598225670158),(1412,105557411618831),(1416,98967590600734),(1417,864790096045736000),(1419,995415378779332754),(1440,1085466478122246174),(1444,532536),(1450,8120705049),(1460,21475369016),(1492,1035926881885814886),(1495,9150620988537844391975),(1505,157233317142550),(1525,532528),(1558,100059182391311),(1560,1288077325338140697),(1573,828762946549137542),(1584,79169199661086),(1606,9187564034427402395801),(1607,1121528812796190873),(1612,824242854582894622),(1616,1121530463137374361),(1649,131956831084615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568089 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x65c11280630e85 0x48c325829d0352 0x14ac42d406384ca 0xb1c143826500c6) (w 0x5c00c809d057e 0x10c04b80610016 0x33c02c8083008a 0x1574022800b053a)) (q (w 0x2c5c14c400b8086 0x343b94019956a 0x10e00580170fb2 0x6c01080290059) (w 0x2c00b87d90ee6 0x8c00487868053 0x10e02180170047 0x5c02180230051))) (q (q (w 0x1c0398a0a8047 0x7940118b410566 0xc40798545000a 0x3c1ce800b0ee6) (w 0x1e2c011800b0ee6 0xcba002c0170036 0xf841f78a010772 0x278458840298046)) (q (w 0x1514002802900d6 0x8c007803101e6 0x5c00d87730f16 0x157401140058016) (w 0x1ddc12680050053 0x1dda002c0170036 0x5b400b801b049a 0xe740114005800a)))) (q (q (q (w 0x6c63087768063 0x160028031002e 0x1e9c17883e307b5 0x8c42f784e5035a) (w 0x2fac35982cf05a6 0x1db43c581df1692 0x5c00d87770efe 0x6c01880050e96)) (q (w 0x17bc0d64005802e 0x84006802c8037 0x2600580170012 0x11ec64680850575) (w 0xdc507400d85d2 0x2e41f281f501b6 0x4bc006832f15fe 0x34445186830d2a))) (q (q (w 0xcdc19a8199049e 0x203c01185570246 0x1e6440587d91612 0x2c00b80090fde) (w 0x15e2005c0050062 0xe9c217855b1302 0x11bc17884af07ca 0x252401a83af0d4a)) (q (w 0x4bc090826f034a 0x93c06880d50236 0x1e40cc81c90a7e 0x202c3cc87ef0046) (w 0x2c00b87371612 0x8600280310012 0x203c0108235065d 0x5c0048b090e6e))))) (q (q (q (q (w 0x26018800b000a 0xe5429582890989 0x7c45a481d10a72 0x8243c288790bbe) (w 0x1dd401182870ab6 0x1b3c3c187770eda 0xcdc44a80170a7e 0x2401880750017)) (q (w 0xc2010c023000a 0x2e00480050016 0x8f42ad832100a5 0x86c2aa83290946) (w 0x1dd40028023050e 0xc432687110016 0x14fc48d832f0f06 0x8419b8683002e))) (q (q (w 0xe4a002c0290012 0x30445f4009859e 0x5e00c85ac8017 0x12010c2fd0009) (w 0xc6c0024023862a 0xb6011809a8053 0xc3c03682831279 0xfb2018c005133e)) (q (w 0x1401d885d0082 0xee18b8004806f 0x12020c1470009 0xc2c0024043828a) (w 0x14e1878004808b 0x1202cc02104d5 0x7ec002406384f2 0x1b613e800480d7)))) (q (q (q (w 0x12039c3190009 0x72c0024083861a 0x25e13a8004810b 0x12037c06f0009) (w 0xf44002407b80f6 0x1fe03f8004813b 0x12040c0810009 0xf400240ab878e)) (q (w 0x2b60ea8004807b 0x12058c5d90009 0x8411f402b8056 0x2ee1dd80048167) (w 0x12017c02f0009 0x8408e4005804e 0x2f60108250804f 0x7a025c0210095))) (q (q (w 0x12ec431401f8042 0x174c19189a28043 0x20c24e84b50642 0x16c52a80368107) (w 0xe4401d83bf0106 0x1fa43c3803f0b6e 0x12ec0f381231146 0x86010806b005a)) (q (w 0x29c054853b0afd 0xc24032403781ba 0x35c02d874508f6 0x1fa401f86b913ea) (w 0x1c0c09188a3069e 0x10c020811b0662 0xb401087870062 0x1a41af40218976)))))) (q (q (q (q (q (w 0x121c3f4878701ce 0x1cc1f8403180b6 0x1a541fa842108ba 0xc419a80970b5a) (w 0x12ec067800500b6 0x861ce80810042 0x1fa2018c00f0de5 0x4c09186650536)) (q (w 0x27c3f440138046 0x4c401f8863004e 0x228c25d8841025a 0x10e19b895b0246) (w 0x28401f802710c5 0x59c01b80151082 0x228c25d804302ca 0x1c0c19b895b0246))) (q (q (w 0x1400c40158662 0x5424985ad00da 0x4c3c384bb019e 0x182a009c39d0042) (w 0x563a987df1212 0x13c22c85bf08b5 0x8623180488033 0x4e009839d0101)) (q (w 0x4d4019838500a9 0x9e050885b1062 0x59a009c48f0025 0xe64019c2e50096) (w 0x1e1c3d881df0bea 0x8c009885d0fd2 0x24c14840438a62 0xcdc4a485f3112a)))) (q (q (q (w 0x10c01f88630a7e 0x213c3f4885d1026 0x16a401180130f62 0xb04152402d805a) (w 0x156c016404384ba 0x9742c981d68093 0x15c01b80e30122 0x6a428c8489026e)) (q (w 0x1e6440588110bf6 0x1ddc40788170fb2 0xcc43818337112a 0x19740808bae8097) (w 0xea2027c013063a 0x138c04840658116 0xdc07182330286 0x17d417285510066))) (q (q (w 0x17c40218703066a 0x2faa019c17b0662 0xce03280330442 0x38c04881910455) (w 0x7141548267117e 0x2ea416488c10a0e 0x1ea4423886110b6 0x18402780430066)) (q (w 0xcc42f883370be6 0x245b4404f8026 0x15d42db83b517d6 0x167a004c31d0cba) (w 0x2f42bd4065843e 0x414085930c76 0xdc00e83590122 0xc7432e822105ca))))) (q (q (q (q (w 0x7cc3c883310e06 0x13ec28c84ff0fce 0x14ec09187e100ca 0x167c3f28337112a) (w 0x14ec3f687e70012 0x48c02787910fca 0x124025828f0026 0x26009802d0046)) (q (w 0x7cc12d81930d89 0x2c4c09b81c500ae 0x26040d48061128e 0x1f643cc880b1022) (w 0xcdc44a8777101e 0xce0d48032806f 0x39c3a08c8f00b5 0xcc5d485570562))) (q (q (w 0x3bc242403380c2 0x15d42db81ab076a 0x12619b85f30456 0x122412d835d0735) (w 0x8cc1188049043e 0x22c5f580a50656 0x14ec3f381990aae 0x16a401987910fca)) (q (w 0x1432019c337112a 0xdc019877300c2 0x8c00485a90ab6 0x1472004c02d0026) (w 0x741b981cf016e 0x7624481430452 0x1222004c03b0011 0x22c009402d826e)))) (q (q (q (w 0x10c42788be8067 0x8a40f980b51026 0x38c06e864b0456 0x48c31983c505ca) (w 0x19c13640378026 0x21aa021c01306a6 0x145422e847b0b12 0x1d1402185a108b2)) (q (w 0x1a1401b81a10546 0x46c06b80d1066a 0x16c09188a302ce 0x8c43182e501ce) (w 0x1e1c00480330aba 0xde2ae80088067 0xdc3f440338066 0x2600485610066))) (q (q (w 0x155a019c45d04ad 0xde045812300fa 0x2bcc1bd87310139 0xb6419182cd05be) (w 0x8ec10b404b810a 0x35408d804b1082 0xb940cc80d101a6 0x213c3d883990e8a)) (q (w 0x242b0837f05d6 0xc24109404b8026 0x1c417d83830716 0xa416c89a7059a) (w 0xa02027c00300be 0x29409880b7042e 0x2104039804e80af 0x8bc08d801100ae))))))) (q (q (q (q (q (q (w 0x2fac0cc8087012a 0x1ec41cc881305ca 0x2402f829d109e 0x158402584410026) (w 0x59c02680388097 0x20cc42e8b07049e 0x1a143d8884f0732 0x158400983350bea)) (q (w 0xb3c5b440398096 0xe601c87868097 0x4c2b681b90175 0x13601c80090496) (w 0xa4167801b0ecd 0x116422e82f1042a 0xc7437a86850086 0x213c5f582330462))) (q (q (w 0x46c17280d10f62 0xcd435984e50332 0x27200dc4f10026 0xafc2d382bb1172) (w 0x20cc0108b491082 0x213c14e84f10036 0x21ac02f88130f62 0x46c03f82e501a2)) (q (w 0xbb200dc0130332 0x17a406182cf08d2 0x254195801101de 0x294272801b007e) (w 0x1acc37a82310466 0x2fac12782e50332 0x1344358335063a 0x1ec41cc881310c6)))) (q (q (q (w 0x4c004805f109e 0x157400dc7870072 0x1540e480508043 0x2dc17482590d16) (w 0x6ac01e82bd0002 0x294195801d0342 0x93c319870301a2 0x48c19885570332)) (q (w 0x202c408880f1302 0x16a402f8b090f32 0x62c25582f08003 0x1d9408f813d006a) (w 0x93c06a80570052 0x1a14425874310b6 0xf940d64039866a 0xd401fc46f05e2))) (q (q (w 0xa43b1811f027a 0xd63a0824f01aa 0xcac024821f0039 0x18cc1e280a509a2) (w 0x211c01a401d8246 0x11040068039003a 0x3440cc85a9053a 0x48c31983c50aae)) (q (w 0x11a006c08b0ab6 0x93c1ac80e5004e 0x1a142fa883110b6 0x29419a86a10d2a) (w 0x7d401f8762804f 0x8ac0f980b90052 0x1d04174803d0342 0x74417824f1862))))) (q (q (q (q (w 0x17d42ab85a9004e 0x18cc1e28199066a 0x212a013c08b0246 0x340138847003a) (w 0xdc2ab81990462 0x4045855b0b52 0x2400d855b0042 0x16440eb40018026)) (q (w 0x1bc07782590186 0x93c27280030022 0x205c4058799074a 0x29402f83350d66) (w 0x155c0cc832b0236 0x4c2ad88111302 0x2402f8b0900be 0x401080130036))) (q (q (w 0x164c2c8800a801b 0x9e2ad801a8017 0x21842cf82310039 0x22c0cc855710ce) (w 0x2c01b401d8246 0x9641fa809902fa 0x1394001806f127a 0xcd4359800f049e)) (q (w 0x22c1e283310e06 0x66408d81230c66 0x3fc41e4035803a 0x167c005807700ae) (w 0x4403782590132 0x3c12784e50006 0x1c0c19a86b3053a 0x22c1e285570662)))) (q (q (q (w 0x66408d81230c66 0xe009801d006a 0x2fac11082230059 0x2401380028023) (w 0x600680010042 0x14a001c073050d 0x3649e84a100ba 0xe00080030035)) (q (w 0x3142798c990799 0x16402084a30c72 0xfd4057800d1382 0xa74092843d04b2) (w 0x1acc43c877f0eda 0x19940258783066a 0x17c3bb878b0246 0x1394127800a801b))) (q (q (w 0x17c3bb877f0eda 0x3419a86b30f16 0xc013801b040e 0x4c00480010042) (w 0x2402f877717d6 0x1ec00c400b8002 0x14a412083530ef6 0x1e2c004800b004a)) (q (w 0x1e0c00980270006 0x1db400880010042 0x2402f87770efe 0x1e0c00980270f0a) (w 0x2aa000c0010042 0xafc0154003892e 0x34408d80ac8013 0x40098bc302ce)))))) (q (q (q (q (q (w 0x4a005c0130116 0x1ddc06b800d8aae 0x12008c7370fb2 0xaba00cc00100ea) (w 0x774006401b8156 0x4400c83aa803b 0x8600f81228033 0x1dca00cc0190039)) (q (w 0x6439580110712 0x1cc5aa850c8023 0x2c3bb872b0f0e 0x8c00883350bea) (w 0x66127829e8023 0x7600080210025 0x3341e580010005 0x251a001c0110002))) (q (q (w 0x338c42e8a971102 0x1f22010c7870732 0x131c269820b0582 0x2a5c0a68601125e) (w 0x1024427802101ce 0x1e1c40983990f62 0x312a010c0130002 0xba4058802f01e6)) (q (w 0x40088063121a 0x400240038006 0x14010805a800b 0x163f485610a62) (w 0x1cc00340218ab6 0xc401589e105b6 0xc01080b1005e 0xe00880010ac2)))) (q (q (q (w 0x2342b082610379 0x40318011121a 0x1444015800e800f 0x1584008800110d6) (w 0x140018073000e 0xb245d740038ab6 0x328425a801a800b 0xec1a6827f06da)) (q (w 0xd2a003c0110002 0x2242d683f108fe 0x6e00080970022 0x34407383af00b5) (w 0x1c2b680128043 0xc00380cf0036 0x11fc29285b28037 0x4400085ad0696))) (q (q (w 0x6c00380cf0fd2 0x1cc0a740078006 0x4401d827f1942 0x23c00b401b8002) (w 0x44000849300da 0xc003801b019e 0x1e200bc09b000f 0x202c3cc8b090032)) (q (w 0x5a00cc31d0d5e 0x11401040178aba 0x400981070037 0x4c40781a904b2) (w 0x41c00288fa8043 0x43412c80130116 0x6c00180cf0002 0xc0678001021a))))) (q (q (q (q (w 0x33c000810d0042 0x1600b8003000e 0x39c034801d10c1 0x1c00b800500b6) (w 0x6642518a4e800b 0x4c61682f10482 0x242402d80170fca 0x1c00280010296)) (q (w 0x6e1648860800b 0x4c40b80191011 0xca00cc005000e 0x49c1cb841f0982) (w 0x1ee443388450116 0x4c08080d110ae 0x36006831d0cba 0x39c059801f0035))) (q (q (w 0x64091800d00b6 0x5c00180130002 0x15a006c005000e 0x59c17283970146) (w 0x1a0c3f08791185a 0x1f7c3f38441066e 0x52009c0130fca 0x77c2fa80130052)) (q (w 0x1c00b8003001a 0x16003828f000a 0x18c00882e9036d 0x78400540078002) (w 0xc003400b800a 0x12fc004800e8007 0x1e2c00087870aba 0x1400587770006)))) (w 0x46 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  intro h16 h31 h39 h48 h55 h56 h59 h61 h79 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,Z2077,Z3445⟩,⟨(R u39 Z315 39),Z1283,(R Z2270 u112 112),Z3683⟩,⟨Z565,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u119 Z2621 119),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z2947,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1132,(R Z2114 u97 97),Z3503⟩,⟨Z405,Z1344,(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z621,(R u94 Z1540 94),Z2681,Z3913⟩,⟨Z917,Z1886,(R u126 Z2998 126),Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4129 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,Z2170,Z3572⟩,⟨Z455,Z1395,(R u48 Z2446 48),Z3789⟩,⟨Z653,(R u34 Z1726 34),(R u119 Z2738 119),Z3934⟩,⟨Z964,(R u98 Z1936 98),Z3117,Z4019⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4156,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1245,(R u48 Z2228 48),Z3617⟩,⟨Z528,Z1426,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z719,Z1770,(R u127 (R u119 Z2843 119) 127),Z3954⟩,⟨(R u82 Z1011 82),Z2011,Z3317,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4069,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2088,Z3460⟩,⟨(R u39 Z319 39),(R u18 Z1290 18),Z2281,Z3697⟩,⟨Z600,(R u94 Z1478 94),(R u119 Z2627 119),Z3884⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3536⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R u48 Z2333 48),Z3747⟩,⟨Z628,(R u126 (R u94 Z1546 94) 126),Z2692,Z3918⟩,⟨Z935,(R (R Z1899 u97 97) u103 103),Z3071,Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨Z486,Z1401,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3799⟩,⟨(R Z665 u79 79),(R u98 Z1737 98),Z2763,Z3938⟩,⟨(R u18 Z973 18),(R u98 Z1943 98),(R Z3121 u123 123),Z4026⟩⟩,⟨⟨⟨Z283,(R Z4162 u56 56),Z283,Z283⟩,Z1254,(R u48 Z2235 48),Z3632⟩,⟨Z532,Z1430,(R u98 (R u82 Z2577 82) 98),Z3839⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R u119 Z2886 119),Z3958⟩,⟨Z1025,(R u48 Z2026 48),Z3323,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u18 Z1089 18),Z2096,Z3465⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨Z612,(R u94 Z1527 94),(R u119 Z2639 119),(R Z3897 u79 79)⟩,⟨(R u82 Z903 82),Z1852,Z2968,Z3983⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,Z1184,(R u98 Z2145 98),Z3542⟩,⟨(R u65 Z440 65),Z1381,(R u126 Z2361 126),Z3760⟩,⟨Z633,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2700,Z3922⟩,⟨Z940,(R u34 Z1906 34),Z3091,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4146 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1228,Z2205,Z3591⟩,⟨Z512,Z1411,Z2499,Z3805⟩,⟨(R Z670 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2788 126),Z3943⟩,⟨(R u18 Z985 18),(R u39 Z1959 39),(R u126 (R u94 Z3221 94) 126),(R Z4030 u56 56)⟩⟩,⟨⟨(R Z298 u66 66),Z1262,(R u48 Z2242 48),Z3639⟩,⟨Z542,Z1437,Z2594,Z3849⟩,⟨Z817,(R u34 Z1801 34),Z2897,(R Z3963 u79 79)⟩,⟨Z1038,(R (R Z2058 u103 103) u112 112),Z3333,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4081,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2106,Z3493⟩,⟨Z401,(R u94 (R u82 Z1325 82) 94),(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z617,(R u126 (R u94 Z1535 94) 126),Z2656,Z3903⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),(R Z2991 u62 62),Z3987⟩⟩,⟨⟨⟨Z186,Z4125,Z186,Z186⟩,(R Z1208 u56 56),(R u98 Z2157 98),Z3553⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R u126 Z2365 126),Z3765⟩,⟨Z643,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z952,(R u34 Z1917 34),(R Z3096 u59 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨Z519,Z1421,(R Z2537 u97 97),Z3810⟩,⟨(R (R Z697 u16 16) u30 30),(R u39 Z1763 39),Z2802,Z3947⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4035⟩⟩,⟨⟨Z308,Z1274,Z2258,Z3665⟩,⟨Z554,Z1441,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1824,(R (R Z2933 u59 59) u61 61),(R Z3967 u79 79)⟩,⟨Z1048,Z2067,Z3341,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2080,Z3451⟩,⟨(R u39 Z316 39),Z1285,(R Z2271 u112 112),Z3684⟩,⟨Z597,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2623,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z2948,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4095 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1135,(R Z2115 u97 97),Z3505⟩,⟨Z406,Z1349,Z2329,Z3741⟩,⟨Z622,(R u126 (R u94 Z1541 94) 126),Z2682,(R Z3914 u56 56)⟩,⟨Z922,Z1887,(R u126 Z3003 126),Z3997⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,Z1215,Z2174,Z3574⟩,⟨Z460,Z1398,(R u48 Z2449 48),Z3792⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),(R u119 Z2739 119),Z3935⟩,⟨Z966,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z275,(R Z4158 u56 56),Z275,Z275⟩,Z1247,(R u48 Z2229 48),Z3618⟩,⟨Z529,Z1427,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z735,Z1780,(R u127 (R u119 Z2847 119) 127),Z3955⟩,⟨(R u82 Z1012 82),(R u48 (R u39 Z2013 39) 48),Z3318,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4071,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z2089,Z3462⟩,⟨(R u39 Z320 39),(R u18 Z1297 18),Z2283,Z3703⟩,⟨Z604,(R u94 Z1479 94),Z2630,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R Z2962 u123 123),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3538⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R u48 Z2342 48),Z3749⟩,⟨Z630,(R u94 Z1547 94),Z2693,(R Z3919 u79 79)⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),Z3085,Z4006⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1225,(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨Z497,Z1404,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3800⟩,⟨(R Z666 u79 79),(R u98 Z1739 98),(R (R Z2779 u56 56) u62 62),(R Z3940 u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨Z287,(R Z4163 u56 56),Z287,Z287⟩,Z1256,(R u48 Z2236 48),Z3633⟩,⟨Z534,Z1432,(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1795 u97 97) u103 103),(R u119 Z2888 119),Z3959⟩,⟨Z1027,(R u48 Z2029 48),Z3325,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4075 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 (R u82 Z1107 82) 94),Z2097,Z3467⟩,⟨Z353,(R u94 (R u82 Z1319 82) 94),(R (R Z2302 u47 47) u61 61),Z3721⟩,⟨Z614,(R u94 Z1528 94),(R Z2644 u123 123),Z3900⟩,⟨(R u82 Z906 82),(R u39 Z1854 39),Z2969,Z3984⟩⟩,⟨⟨⟨Z175,(R Z4120 u56 56),Z175,Z175⟩,Z1187,(R u98 Z2148 98),Z3543⟩,⟨(R u65 Z441 65),(R Z1388 u95 95),Z2362,Z3762⟩,⟨Z634,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2719,Z3923⟩,⟨Z941,(R u34 Z1910 34),(R Z3092 u59 59),(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1229,Z2211,Z3593⟩,⟨Z513,Z1412,Z2511,Z3806⟩,⟨Z671,Z1746,(R u126 Z2793 126),Z3944⟩,⟨(R u82 Z997 82),(R u39 Z1962 39),(R u126 (R u94 Z3222 94) 126),Z4031⟩⟩,⟨⟨Z300,Z1265,Z2252,Z3641⟩,⟨Z546,Z1438,Z2597,Z3854⟩,⟨Z820,(R u34 Z1802 34),(R Z2911 u128 128),(R Z3964 u79 79)⟩,⟨Z1039,(R (R Z2059 u103 103) u112 112),Z3335,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2109,Z3495⟩,⟨Z402,(R u94 (R u82 Z1332 82) 94),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z618,(R u126 (R u94 Z1536 94) 126),(R Z2670 u56 56),Z3907⟩,⟨(R u82 Z912 82),(R u39 Z1868 39),(R u126 Z2992 126),Z3988⟩⟩,⟨⟨⟨Z187,Z4126,Z187,Z187⟩,Z1211,(R u98 Z2160 98),Z3559⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R u126 Z2374 126),Z3774⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),(R u119 Z2727 119),Z3929⟩,⟨Z960,(R u34 Z1918 34),Z3111,Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4153,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z522,Z1423,(R Z2538 u97 97),Z3813⟩,⟨(R u94 Z700 94),(R u39 Z1764 39),(R u127 (R u119 Z2834 119) 127),Z3950⟩,⟨(R u82 Z1007 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u48 Z3270 48) 63),Z4036⟩⟩,⟨⟨(R u39 Z309 39),Z1277,Z2259,Z3670⟩,⟨Z558,Z1446,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),(R Z3970 u79 79)⟩,⟨Z1051,Z2070,Z3372,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,Z2083,Z3452⟩,⟨Z317,Z1286,(R Z2275 u112 112),Z3686⟩,⟨Z598,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2624,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3517⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2330 48),Z3742⟩,⟨Z625,(R u126 (R u94 Z1542 94) 126),Z2690,Z3915⟩,⟨Z924,Z1888,(R u126 Z3004 126),Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,Z2179,Z3575⟩,⟨Z472,Z1399,(R u48 (R Z2456 u47 47) 48),Z3793⟩,⟨Z663,(R u98 Z1735 98),(R Z2751 u125 125),(R Z3936 u56 56)⟩,⟨Z970,(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z4023⟩⟩,⟨⟨⟨Z276,Z4159,Z276,Z276⟩,Z1248,(R u48 Z2230 48),Z3619⟩,⟨Z530,Z1428,(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1781,(R u127 (R u119 Z2850 119) 127),Z3956⟩,⟨Z1021,(R u48 (R u39 Z2016 39) 48),Z3319,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),Z2091,Z3463⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3706⟩,⟨Z606,(R u94 Z1481 94),(R u119 Z2632 119),Z3886⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),(R u34 Z2132 34),Z3539⟩,⟨(R u1 Z424 1),Z1370,(R u48 Z2344 48),Z3756⟩,⟨Z631,Z1606,Z2696,Z3920⟩,⟨Z937,(R (R Z1901 u97 97) u103 103),Z3086,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1226,(R (R Z2196 u47 47) u59 59),Z3582⟩,⟨Z498,Z1406,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3801⟩,⟨(R Z667 u79 79),(R u98 Z1740 98),(R u126 Z2781 126),Z3941⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R Z3123 u128 128),Z4028⟩⟩,⟨⟨⟨Z288,Z4165,Z288,Z288⟩,Z1259,(R u48 Z2240 48),Z3635⟩,⟨Z536,Z1433,(R u98 (R u82 Z2586 82) 98),Z3847⟩,⟨Z814,Z1799,(R u119 Z2892 119),(R Z3961 u79 79)⟩,⟨Z1032,Z2053,Z3327,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4076,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2102,Z3488⟩,⟨Z363,(R u82 Z1322 82),Z2307,Z3722⟩,⟨Z615,(R u126 (R u94 Z1530 94) 126),Z2647,Z3901⟩,⟨(R u82 Z907 82),(R u39 Z1855 39),Z2981,Z3985⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,Z1190,(R u98 Z2151 98),Z3545⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R u126 Z2363 126),Z3763⟩,⟨Z637,(R (R Z1631 u16 16) u31 31),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨Z948,(R u34 Z1911 34),(R Z3093 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4148,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1230,(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨Z517,Z1413,Z2513,Z3808⟩,⟨(R (R Z694 u16 16) u30 30),(R u39 Z1752 39),(R u126 Z2794 126),Z3945⟩,⟨(R u82 Z998 82),(R u39 Z1965 39),(R u126 (R u94 Z3223 94) 126),Z4032⟩⟩,⟨⟨Z305,Z1268,Z2253,Z3644⟩,⟨Z547,Z1439,Z2598,Z3858⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1810 34),Z2912,(R Z3965 u79 79)⟩,⟨Z1043,Z2064,Z3337,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R Z2111 u97 97),Z3496⟩,⟨Z403,Z1341,(R (R Z2326 u111 111) u125 125),Z3737⟩,⟨Z619,(R u94 Z1538 94),(R Z2673 u56 56),Z3908⟩,⟨(R u82 Z914 82),Z1872,Z2995,Z3991⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4127,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1212,(R u98 Z2163 98),Z3560⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R u126 Z2375 126),Z3784⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),(R u119 Z2729 119),Z3930⟩,⟨Z961,(R u34 Z1922 34),Z3112,Z4017⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4154 u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,Z2223,Z3614⟩,⟨Z524,Z1424,(R Z2539 u97 97),Z3816⟩,⟨(R u94 Z703 94),(R u39 Z1765 39),(R u127 (R u119 Z2837 119) 127),Z3951⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 Z3271 63),Z4039⟩⟩,⟨⟨(R u39 Z310 39),Z1280,Z2265,Z3680⟩,⟨(R Z559 u79 79),Z1447,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),(R Z3971 u79 79)⟩,⟨Z1058,Z2074,Z3422,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,Z2086,Z3456⟩,⟨(R u39 Z318 39),Z1288,Z2276,Z3688⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),(R u119 Z2626 119),Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),(R (R Z3977 u56 56) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3524⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R u48 Z2331 48),Z3745⟩,⟨Z626,(R u126 (R u94 Z1545 94) 126),Z2691,Z3916⟩,⟨Z926,Z1898,Z3015,Z4003⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1223,(R (R Z2191 u47 47) u59 59),Z3577⟩,⟨Z478,Z1400,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3794⟩,⟨Z664,(R u98 Z1736 98),Z2753,Z3937⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨Z277,Z4160,Z277,Z277⟩,Z1251,Z2233,Z3620⟩,⟨Z531,Z1429,(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1792,(R u119 (R Z2855 u103 103) 119),(R Z3957 u56 56)⟩,⟨Z1023,(R u48 (R u39 Z2020 39) 48),Z3321,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4073,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1088 18),Z2093,Z3464⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3716⟩,⟨Z609,(R (R Z1499 u95 95) u125 125),(R u119 Z2633 119),Z3896⟩,⟨(R u82 Z902 82),Z1850,Z2965,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u34 Z2134 34),Z3540⟩,⟨(R u1 Z426 1),Z1375,(R Z2354 u62 62),Z3758⟩,⟨Z632,(R (R Z1628 u30 30) u31 31),Z2697,Z3921⟩,⟨Z938,Z1905,Z3087,Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4145 u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2200,Z3589⟩,⟨(R Z510 u66 66),Z1407,Z2488,Z3803⟩,⟨(R Z668 u79 79),(R u98 Z1742 98),(R u126 Z2787 126),Z3942⟩,⟨(R u18 Z983 18),Z1955,(R u126 Z3220 126),Z4029⟩⟩,⟨⟨Z289,Z1260,(R u48 Z2241 48),Z3637⟩,⟨Z541,Z1436,(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨Z815,(R u34 Z1800 34),(R u119 Z2895 119),(R Z3962 u79 79)⟩,⟨Z1037,Z2056,Z3328,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2103,Z3489⟩,⟨Z400,(R u82 Z1323 82),Z2309,Z3724⟩,⟨Z616,(R u126 (R u94 Z1533 94) 126),Z2655,Z3902⟩,⟨(R u82 Z909 82),(R u39 Z1866 39),(R Z2990 u62 62),Z3986⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,(R Z1205 u56 56),(R u98 Z2154 98),Z3546⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),Z2364,Z3764⟩,⟨Z638,(R (R Z1657 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3925⟩,⟨Z951,(R u34 Z1916 34),(R Z3094 u59 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4149,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1231,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z518,Z1418,Z2525,Z3809⟩,⟨(R (R Z695 u16 16) u30 30),Z1754,Z2795,Z3946⟩,⟨(R u82 Z999 82),(R u39 Z1971 39),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4034⟩⟩,⟨⟨(R u39 Z307 39),Z1273,Z2257,Z3654⟩,⟨Z548,Z1440,Z2610,Z3860⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1811 34),Z2921,(R Z3966 u79 79)⟩,⟨Z1044,Z2065,Z3339,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1130,(R Z2112 u97 97),Z3500⟩,⟨Z404,Z1343,(R Z2327 u125 125),Z3738⟩,⟨Z620,(R u126 (R u94 Z1539 94) 126),Z2678,Z3912⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,(R u126 Z2997 126),Z3995⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4128,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1213,Z2166,Z3561⟩,⟨(R u65 Z452 65),Z1394,(R Z2377 u112 112),Z3787⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),Z2736,Z3932⟩,⟨Z963,(R u98 Z1932 98),Z3113,Z4018⟩⟩,⟨⟨⟨Z244,Z4155,Z244,Z244⟩,Z1242,(R u48 Z2224 48),Z3616⟩,⟨Z525,Z1425,Z2541,Z3817⟩,⟨(R u94 Z716 94),Z1766,(R u127 (R u119 Z2841 119) 127),Z3953⟩,⟨(R u82 Z1010 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u48 Z3274 48) 63),Z4040⟩⟩,⟨⟨Z314,Z1282,Z2269,Z3682⟩,⟨(R Z560 u79 79),Z1464,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨Z1063,Z2076,Z3424,(R Z4061 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
