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
private def s2568089 : Store4 := (node (node (node (node (node (lf 90119) (lf 101717107957911) (lf 3162391) (lf 90119)) (node (lf 12013707411) (lf 680003) (lf 85772107743256) (lf 12013707411)) (node (lf 352291) (lf 1089988771796639890) (lf 119858445107246) (lf 352291)) (node (lf 26941189349415) (lf 66527500754985) (lf 136355683172466) (lf 26941189349415))) (node (node (lf 10134560903) (lf 66524816023605) (lf 3277107) (lf 10134560903)) (node (lf 47832447049751) (lf 126457260597382) (lf 95667980976156) (lf 47832447049751)) (node (lf 56628540153895) (lf 712729) (lf 105565599039546) (lf 56628540153895)) (node (lf 4362477609) (lf 1941613) (lf 4362477609) (lf 4362477609))) (node (node (lf 2885902347) (lf 136901614182553) (lf 3162451) (lf 2885902347)) (node (lf 828750302635278472) (lf 120410282221707) (lf 14362001438) (lf 828750302635278472)) (node (lf 3825541159) (lf 191321063653404) (lf 133053792796736) (lf 3825541159)) (node (lf 63225878437907) (lf 63779392602162) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 25840603750407) (lf 12953493661) (lf 3277173) (lf 25840603750407)) (node (lf 120407060603019) (lf 1728595) (lf 14362001443) (lf 120407060603019)) (node (lf 58827026554891) (lf 1941733) (lf 126458467762266) (lf 58827026554891)) (node (lf 7852204085) (lf 8121131113) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 1335431) (lf 101167352135846) (lf 3227941) (lf 1335431)) (node (lf 14161240211) (lf 1745097) (lf 102264782405656) (lf 14161240211)) (node (lf 1400995) (lf 16443416725) (lf 128654538260526) (lf 1400995)) (node (lf 25841342136334) (lf 136904835915945) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 13355901063) (lf 136901614297269) (lf 3178821) (lf 13355901063)) (node (lf 118207768879251) (lf 14027399367) (lf 117658213859356) (lf 118207768879251)) (node (lf 88859811084653856798556166) (lf 1549304248285069336) (lf 15369453626) (lf 88859811084653856798556166)) (node (lf 97318524526737) (lf 1067481769849749676) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13624369291) (lf 3959832602) (lf 3244381) (lf 13624369291)) (node (lf 32437673631771) (lf 1679437) (lf 15435874334) (lf 32437673631771)) (node (lf 11342766217) (lf 106994141352965631956762658) (lf 15435874371) (lf 11342766217)) (node (lf 100617462112403) (lf 133605831098546) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 96216999387271) (lf 1581213) (lf 3187075) (lf 96216999387271)) (node (lf 981870491076804746) (lf 12470404365078690807826) (lf 15435874339) (lf 981870491076804746)) (node (lf 90068884532266470469812234) (lf 57181517660230) (lf 15435874405) (lf 90068884532266470469812234)) (node (lf 16443154611) (lf 136905574121656) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 3309863) (lf 89070240874630)) (node (lf 17044108140563) (lf 1630279) (lf 10201374744) (lf 17044108140563)) (node (lf 1417379) (lf 47834259308566) (lf 105565330604086) (lf 1417379)) (node (lf 1450033) (lf 59930565173323) (lf 1450033) (lf 1450033))) (node (node (lf 92918464454791) (lf 101717107875993) (lf 3293509) (lf 92918464454791)) (node (lf 118209782145171) (lf 1663051) (lf 128653330300956) (lf 118209782145171)) (node (lf 100616656707719) (lf 50033282596890) (lf 136351925076026) (lf 100616656707719)) (node (lf 106114751733905) (lf 15705358510) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 918828892453707914) (lf 12550824091) (lf 3309923) (lf 918828892453707914)) (node (lf 32437673615371) (lf 15906480331) (lf 11677319203) (lf 32437673615371)) (node (lf 15637881001) (lf 1089997568963535010) (lf 14362124374) (lf 15637881001)) (node (lf 133603213631667) (lf 1675405039932047412) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674638256168252850312) (lf 1581121) (lf 95667175669776) (lf 7674638256168252850312)) (node (lf 2080587790) (lf 118211795902611) (lf 16241680498) (lf 2080587790)) (node (lf 8633913990596238000266) (lf 15638257831) (lf 16242221170) (lf 8633913990596238000266)) (node (lf 31339772796967) (lf 1999084) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 4764852231) (lf 35737953558553) (lf 3309867) (lf 4764852231)) (node (lf 30238650327059) (lf 98531217821732469624815622) (lf 133051108442136) (lf 30238650327059)) (node (lf 1482925) (lf 118211594469526) (lf 126456051843126) (lf 1482925)) (node (lf 3288719401) (lf 59380809351210) (lf 3288719401) (lf 3288719401))) (node (node (lf 1138699) (lf 136901614280857) (lf 3293511) (lf 1138699)) (node (lf 1253401) (lf 6107521035) (lf 11677319198) (lf 1253401)) (node (lf 6715398561535624495238) (lf 120410617757850) (lf 12885729344) (lf 6715398561535624495238)) (node (lf 63225878454323) (lf 852016) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 2080514063) (lf 1581243) (lf 3244397) (lf 2080514063)) (node (lf 85232590957988797898440714) (lf 606278) (lf 12482723875) (lf 85232590957988797898440714)) (node (lf 58827026571307) (lf 893029) (lf 133055269191766) (lf 58827026571307)) (node (lf 8929061900174174208146) (lf 16712114389) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 5570224147) (lf 4362534960) (lf 126453501706256) (lf 5570224147)) (node (lf 106113677893777) (lf 133605092909203) (lf 102266258800686) (lf 106113677893777)) (node (lf 1417387) (lf 1908841) (lf 133056342933606) (lf 1417387)) (node (lf 30790016974886) (lf 3260675) (lf 30790016974886) (lf 30790016974886))))) (node (node (node (node (lf 9518817198302440800262) (lf 101717107859607) (lf 3244315) (lf 9518817198302440800262)) (node (lf 10403111059) (lf 811075) (lf 10200793112) (lf 10403111059)) (node (lf 417827) (lf 1089990970819895442) (lf 11677769774) (lf 417827)) (node (lf 26391433527334) (lf 8121032777) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 10134610055) (lf 66524816023593) (lf 3309875) (lf 10134610055)) (node (lf 84023517438318590189256710) (lf 1646665) (lf 100066027552796) (lf 84023517438318590189256710)) (node (lf 56628540203047) (lf 991305) (lf 117660227125306) (lf 56628540203047)) (node (lf 4362477585) (lf 7315742797) (lf 4362477585) (lf 4362477585))) (node (node (lf 5033385995) (lf 1531963) (lf 3277139) (lf 5033385995)) (node (lf 1269787) (lf 129206375243915) (lf 14630469662) (lf 1269787)) (node (lf 3825606697) (lf 1859683) (lf 136352327729216) (lf 3825606697)) (node (lf 92487031301390908245950482) (lf 63228495937586) (lf 92487031301390908245950482) (lf 92487031301390908245950482))) (node (node (lf 2080497671) (lf 1581237) (lf 3309941) (lf 2080497671)) (node (lf 120409073868947) (lf 63228026216531) (lf 14362632278) (lf 120409073868947)) (node (lf 58827831861259) (lf 2007269) (lf 128657491050586) (lf 58827831861259)) (node (lf 12416622771) (lf 8121032761) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 101167352135830) (lf 3309861) (lf 1204363)) (node (lf 14161436819) (lf 1745101) (lf 105563317338136) (lf 14161436819)) (node (lf 1466531) (lf 1761367) (lf 133052584837166) (lf 1466531)) (node (lf 11879702699) (lf 136904835670185) (lf 11879702699) (lf 11879702699))) (node (node (lf 13356032135) (lf 106115288719529) (lf 3195205) (lf 13356032135)) (node (lf 100615582834823) (lf 15638012103) (lf 119857237147676) (lf 100615582834823)) (node (lf 88859811120682653817520134) (lf 1794139) (lf 126456320278586) (lf 88859811120682653817520134)) (node (lf 106114751783081) (lf 1925351) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13624500363) (lf 3959767066) (lf 3342685) (lf 13624500363)) (node (lf 50029859676187) (lf 630859) (lf 15704342558) (lf 50029859676187)) (node (lf 15637749927) (lf 106994141370980030466244642) (lf 16241279043) (lf 15637749927)) (node (lf 133602945179827) (lf 2007157) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 6493974569610265067656) (lf 1482909) (lf 3219847) (lf 6493974569610265067656)) (node (lf 1286173) (lf 12470512453668770955282) (lf 15436374118) (lf 1286173)) (node (lf 102816082665643) (lf 57181517660198) (lf 15436914790) (lf 102816082665643)) (node (lf 1515701) (lf 16712106168) (lf 1515701) (lf 1515701)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 3162411) (lf 1105927)) (node (lf 17044108140551) (lf 6912811079) (lf 15369175064) (lf 17044108140551)) (node (lf 1482915) (lf 118211661586583) (lf 117659958689846) (lf 1482915)) (node (lf 35737416622125) (lf 59930565173291) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 92919001391241) (lf 136901614297257) (lf 3342661) (lf 92919001391241)) (node (lf 118209782145159) (lf 6107537483) (lf 136349911810076) (lf 118209782145159)) (node (lf 127005875314855) (lf 14698561738) (lf 12885450816) (lf 127005875314855)) (node (lf 1466419) (lf 7315726385) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 12550758555) (lf 3342691) (lf 1171471)) (node (lf 50029859659787) (lf 13758980237) (lf 11678277678) (lf 50029859659787)) (node (lf 8560118009301034123400) (lf 1089999767986790562) (lf 15369683030) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 16712114419) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1204243) (lf 4362534960) (lf 102264245534736) (lf 1204243)) (node (lf 2080555022) (lf 133605361361107) (lf 16643981347) (lf 2080555022)) (node (lf 3288703019) (lf 128108608413863) (lf 16643981413) (lf 3288703019)) (node (lf 31339772796951) (lf 3162371) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 3326251) (lf 2617434119)) (node (lf 47830836371475) (lf 127008023060679) (lf 136349643374616) (lf 47830836371475)) (node (lf 1026919682631073954) (lf 14430027926) (lf 128655075131446) (lf 1026919682631073954)) (node (lf 4362477615) (lf 59380809154602) (lf 4362477615) (lf 4362477615))) (node (node (lf 1812062219) (lf 106115288604825) (lf 3162443) (lf 1812062219)) (node (lf 6789122479188201341064) (lf 7181262859) (lf 12214255646) (lf 6789122479188201341064)) (node (lf 8486285992611741450374) (lf 745549) (lf 15369502784) (lf 8486285992611741450374)) (node (lf 32439284424723) (lf 1990771) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 3154255887) (lf 1532085) (lf 3342701) (lf 3154255887)) (node (lf 102814874558611) (lf 606222) (lf 12483584058) (lf 102814874558611)) (node (lf 58827831877675) (lf 958565) (lf 136353804124246) (lf 58827831877675)) (node (lf 1482805) (lf 16712114357) (lf 1482805) (lf 1482805))) (node (node (lf 3422773267) (lf 106115221553312) (lf 128652524994576) (lf 3422773267)) (node (lf 106113677861009) (lf 133605361344659) (lf 105564793733166) (lf 106113677861009)) (node (lf 1450157) (lf 8121032807) (lf 136354877866086) (lf 1450157)) (node (lf 30790016974870) (lf 3293443) (lf 30790016974870) (lf 30790016974870))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 3178789) (lf 1138823)) (node (lf 12013723795) (lf 1459221259950293058) (lf 10939990040) (lf 12013723795)) (node (lf 811043) (lf 16443416787) (lf 15369355310) (lf 811043)) (node (lf 26391433527310) (lf 8121032745) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 11208351879) (lf 66524816023577) (lf 3211577) (lf 11208351879)) (node (lf 84023517546404981246148614) (lf 598087) (lf 102265050841116) (lf 84023517546404981246148614)) (node (lf 56628540137479) (lf 598041) (lf 119859250413626) (lf 56628540137479)) (node (lf 91880723694654925561987088) (lf 7315742765) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 10403045515) (lf 32439015923739) (lf 3342675) (lf 10403045515)) (node (lf 17044376608787) (lf 129207314768011) (lf 827422) (lf 17044376608787)) (node (lf 11879653543) (lf 63229100089443) (lf 14362001475) (lf 11879653543)) (node (lf 92487031319405306755432466) (lf 134156727894226) (lf 92487031319405306755432466) (lf 92487031319405306755432466))) (node (node (lf 3154370575) (lf 12953428125) (lf 3342709) (lf 3154370575)) (node (lf 120409073868939) (lf 63227757748243) (lf 14630469667) (lf 120409073868939)) (node (lf 90067113590792198824411146) (lf 1892455) (lf 133055537627226) (lf 90067113590792198824411146)) (node (lf 1482931) (lf 66528238960696) (lf 1482931) (lf 1482931)))) (node (node (node (lf 1335435) (lf 101167352037526) (lf 3326245) (lf 1335435)) (node (lf 954862087519248530) (lf 1876181) (lf 117657945423896) (lf 954862087519248530)) (node (lf 1859747) (lf 5839151175) (lf 136351119769646) (lf 1859747)) (node (lf 11745452175) (lf 1049465172316979368) (lf 11745452175) (lf 11745452175))) (node (node (lf 7305658333200028598407) (lf 106115288719513) (lf 3227973) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 13490512009) (lf 10469810204) (lf 118207768879239)) (node (lf 100617059377319) (lf 6107586635) (lf 128655343566906) (lf 100617059377319)) (node (lf 97318524493969) (lf 1925295) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 86321394720907) (lf 32438948806682) (lf 3318163) (lf 86321394720907)) (node (lf 32437673615379) (lf 893005) (lf 16241279006) (lf 32437673615379)) (node (lf 12416589993) (lf 133606435250403) (lf 16643981379) (lf 12416589993)) (node (lf 133603213615283) (lf 66528306159669) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7674638247921714299016) (lf 1417373) (lf 83572547584016) (lf 7674638247921714299016)) (node (lf 17044242358287) (lf 120410953392339) (lf 15704342563) (lf 17044242358287)) (node (lf 102816082649227) (lf 57181517430822) (lf 15704342629) (lf 102816082649227)) (node (lf 2007221) (lf 16712007864) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1543626759) (lf 66524279136309) (lf 3195179) (lf 1543626759)) (node (lf 30238650343447) (lf 6912925767) (lf 126454038577176) (lf 30238650343447)) (node (lf 1417385) (lf 14430126278) (lf 119858981978166) (lf 1417385)) (node (lf 3288719405) (lf 58830516477995) (lf 3288719405) (lf 3288719405))) (node (node (lf 110511187435657) (lf 136901614297241) (lf 3162439) (lf 110511187435657)) (node (lf 819738705199775878) (lf 7181279307) (lf 286750) (lf 819738705199775878)) (node (lf 100617059360903) (lf 14698561690) (lf 117660629778496) (lf 100617059360903)) (node (lf 32439284441139) (lf 884840) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1140973575) (lf 102816351084699) (lf 3342697) (lf 1140973575)) (node (lf 50031738740763) (lf 14027432077) (lf 12214255651) (lf 50031738740763)) (node (lf 1400875) (lf 827491) (lf 126458199326806) (lf 1400875)) (node (lf 6863008549520194945170) (lf 136905641320629) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 1812127763) (lf 532536) (lf 105562780467216) (lf 1812127763)) (node (lf 88521223381137) (lf 133605361377491) (lf 16644333688) (lf 88521223381137)) (node (lf 7315234859) (lf 15503777959) (lf 16644874360) (lf 7315234859)) (node (lf 31339772698647) (lf 3187075) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 4764917767) (lf 66524279136297) (lf 3309873) (lf 4764917767)) (node (lf 47832446984211) (lf 118210990497927) (lf 10469228572) (lf 47832446984211)) (node (lf 1368103) (lf 712777) (lf 133053121708086) (lf 1368103)) (node (lf 3288719377) (lf 58830449360938) (lf 3288719377) (lf 3288719377))) (node (node (lf 2885804043) (lf 136902151184553) (lf 3244363) (lf 2885804043)) (node (lf 828750302635278484) (lf 99740291233316286277107722) (lf 12482723870) (lf 828750302635278484)) (node (lf 1384489) (lf 745501) (lf 126456722931776) (lf 1384489)) (node (lf 63225878470707) (lf 63779392733266) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 25840603750411) (lf 1532077) (lf 3285391) (lf 25840603750411)) (node (lf 120407060603027) (lf 573454) (lf 12885426211) (lf 120407060603027)) (node (lf 32438747488267) (lf 1876195) (lf 14630559834) (lf 32438747488267)) (node (lf 3825639475) (lf 9150688575524852891828) (lf 3825639475) (lf 3825639475))) (node (node (lf 5570256915) (lf 581699) (lf 133050571571216) (lf 5570256915)) (node (lf 105563922071704) (lf 1089990970954121427) (lf 11677491246) (lf 105563922071704)) (node (lf 1941677) (lf 7047274569) (lf 133056611369066) (lf 1941677)) (node (lf 30790016876566) (lf 3326211) (lf 30790016876566) (lf 30790016876566))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 3195173) (lf 1204359)) (node (lf 14161207443) (lf 1679561) (lf 95667712540696) (lf 14161207443)) (node (lf 1368227) (lf 14295916693) (lf 126455514972206) (lf 1368227)) (node (lf 26391433494542) (lf 108807751456828358694338600) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 11208417415) (lf 94300641405253634983526424) (lf 3350935) (lf 11208417415)) (node (lf 100615582834835) (lf 860233) (lf 105563585773596) (lf 100615582834835)) (node (lf 88858040197222780681601030) (lf 991257) (lf 12483076154) (lf 88858040197222780681601030)) (node (lf 106114751783085) (lf 13429720636300764741676) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 13624270987) (lf 3959832618) (lf 3211609) (lf 13624270987)) (node (lf 17044376608779) (lf 128656552321162) (lf 1875998) (lf 17044376608779)) (node (lf 12416524455) (lf 106993846205060452603936802) (lf 14630469699) (lf 12416524455)) (node (lf 102816619602099) (lf 134156727894194) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 96216999387275) (lf 1581229) (lf 3252619) (lf 96216999387275)) (node (lf 837755303000948874) (lf 63228026183699) (lf 14631067738) (lf 837755303000948874)) (node (lf 90068884478223274941366282) (lf 57731273482311) (lf 136354072559706) (lf 90068884478223274941366282)) (node (lf 12148170901) (lf 16712106216) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1335443) (lf 100617260679318) (lf 3211559) (lf 1335443)) (node (lf 1237015) (lf 125358554317000) (lf 119856968712216) (lf 1237015)) (node (lf 10773348927599370633250) (lf 5839052823) (lf 102266795671606) (lf 10773348927599370633250)) (node (lf 792729753094504590) (lf 1925227) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 84122371432583) (lf 136902151184567) (lf 3260741) (lf 84122371432583)) (node (lf 118209782161559) (lf 14027399305) (lf 126454307012636) (lf 118209782161559)) (node (lf 96218610196615) (lf 6107521051) (lf 133053390143546) (lf 96218610196615)) (node (lf 106114751783057) (lf 1892527) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 95117487743115) (lf 12550824107) (lf 3162467) (lf 95117487743115)) (node (lf 50029859659795) (lf 14027432139) (lf 16643981342) (lf 50029859659795)) (node (lf 15637815465) (lf 1053968771944571042) (lf 119861129461846) (lf 15637815465)) (node (lf 102816619585683) (lf 1675403390463279156) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 7674638256168252850316) (lf 864793395117523100) (lf 9663922192) (lf 7674638256168252850316)) (node (lf 2080587798) (lf 133605092925651) (lf 16241279011) (lf 2080587798)) (node (lf 129205167055019) (lf 56631426072614) (lf 16241279077) (lf 129205167055019)) (node (lf 1499191) (lf 2007277) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 35737953558569) (lf 3244331) (lf 2617368583)) (node (lf 47830836387863) (lf 6912794631) (lf 128653061865496) (lf 47830836387863)) (node (lf 1482921) (lf 14430126230) (lf 12214640694) (lf 1482921)) (node (lf 35737416622121) (lf 59380809351242) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 900812294652502150) (lf 136902151184565) (lf 3211591) (lf 900812294652502150)) (node (lf 963870385950048390) (lf 7181393995) (lf 1335326) (lf 963870385950048390)) (node (lf 127005875364007) (lf 14698496154) (lf 119859653066816) (lf 127005875364007)) (node (lf 63225610018867) (lf 884784) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 25840603766799) (lf 102816283967642) (lf 3178861) (lf 25840603766799)) (node (lf 50031738707987) (lf 5033746447) (lf 12215148598) (lf 50031738707987)) (node (lf 32438747504683) (lf 860261) (lf 128657222615126) (lf 32438747504683)) (node (lf 8929043885775664726162) (lf 16443662517) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 3422740499) (lf 532528) (lf 117657408552976) (lf 3422740499)) (node (lf 106113677893785) (lf 120410953375891) (lf 100067235512366) (lf 106113677893785)) (node (lf 7315267629) (lf 1044962122311188646) (lf 128658296356966) (lf 7315267629)) (node (lf 30239992635415) (lf 3227907) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 4765048839) (lf 35737953542169) (lf 3162419) (lf 4765048839)) (node (lf 30238650327047) (lf 127008023044231) (lf 10469269532) (lf 30238650327047)) (node (lf 30239724216359) (lf 991319) (lf 136351656640566) (lf 30239724216359)) (node (lf 4362477613) (lf 1062978719843958954) (lf 4362477613) (lf 4362477613))) (node (node (lf 5033287691) (lf 136902151184537) (lf 3342667) (lf 5033287691)) (node (lf 828746454143238280) (lf 129207314784459) (lf 12885426206) (lf 828746454143238280)) (node (lf 3288670247) (lf 630813) (lf 128655746220096) (lf 3288670247)) (node (lf 63225610002451) (lf 63779392733234) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 2080497675) (lf 1532061) (lf 3178869) (lf 2080497675)) (node (lf 102814874558603) (lf 4966629390) (lf 12886237248) (lf 102814874558603)) (node (lf 58827831894059) (lf 1908965) (lf 15369715802) (lf 58827831894059)) (node (lf 7852171315) (lf 2039929) (lf 7852171315) (lf 7852171315))) (node (node (lf 5570453523) (lf 614467) (lf 136349106503696) (lf 5570453523)) (node (lf 319523) (lf 981902380739747986) (lf 117659421818926) (lf 319523)) (node (lf 1433647) (lf 7047274537) (lf 136355146301546) (lf 1433647)) (node (lf 30239925518358) (lf 3350935) (lf 30239925518358) (lf 30239925518358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a2c1c2f50629 0x68c27d458586b2 0x66c23a4587833a 0xe9a238c58708e2) (w 0xd641da83b902ee 0x9f414183688b0f 0x3fc082836a8b13 0x16360d1847e8b17)) (q (w 0x3ba2c7c3270929 0x133c298859181aa 0x163c2bd45938ace 0x158406a852a8b1f) (w 0x165e108820a8b2b 0x3c22ccc2f50665 0x119c22c459b81aa 0xe9e14283a7085a))) (q (q (w 0x9e222cc1230305 0x2b418d459d8336 0x16860af81848b3f 0x14c22d1c4b9097a) (w 0xee22d2c523063e 0x421f1c27907c6 0x107a2d3c10b03a6 0x43c0e1840508d2)) (q (w 0xaa6154831a883f 0x3ca2d4c3750635 0x78c0ea45ab812a 0x16be27180108b5b) (w 0x42273c4e70021 0x136c00844df89be 0xd841b183f089b7 0x135e26b80108b63)))) (q (q (q (w 0x14d4289821b0ab5 0x16d609b820e8b67 0x16de289831f0a3d 0x43c212846b080d) (w 0x16e611a820a884b 0x138e2a984e30235 0x10322ddc4290509 0xfaa1ffc10f07fe)) (q (w 0xd8c1e3440d87a6 0x41c085820e8b7b 0x17061e983c68b7f 0x89a1b6c37b06d9) (w 0x42113c573084a 0x16fc008442589a6 0x16fe1a284ca89a7 0xf120f3c1e70119))) (q (q (w 0x4ea2e1c35d06c6 0x324257413b820e 0xfa22e2c52b0992 0x82a2e3c35f06c6) (w 0x14322e4c0a7039e 0x15822e5c4ff063e 0xfca2e6c5150246 0xc20285cf88d2)) (q (w 0x5640b085d1821e 0x174e0af818882b3 0xfce1fa83f30005 0xfd6298815f0a19) (w 0x175627b821b09f5 0xd46086835d06a1 0xfc22ebc19d0771 0x86c25f45d98796))))) (q (q (q (q (w 0xef41d085d88bb7 0x177607183348bb3 0x177e1f881ed07b9 0x11022f0c1bd0491) (w 0x11a421d444188d2 0x178e0d9820e8877 0x14fa137c1e504dd 0xe5a2f2c53d068a)) (q (w 0xf2c1f345d98bb2 0xde41f645e786f2 0xe322f5c2110bd3 0x17b61f383eb02a2) (w 0x422f7c1470275 0x173c2144485890a 0x752214c2850006 0xeb41a745cf83ca))) (q (q (w 0x6ec2e845f1875e 0x74410745f3836a 0x17de0e882568beb 0xd3a2fcc17b04f5) (w 0xbd418b434f86ba 0xbce17983348bf7 0x5461f3815107d5 0xf2204bc09701dd)) (q (w 0xae421445fd83a2 0x12416345ff8566 0xf0a300c3350666 0x3ba301c39d048a) (w 0x19407846058192 0xdf61be83b48c0f 0x1282304c05901e5 0xa12305c33d04be)))) (q (q (q (w 0x2f424344338866 0x183e1bd83688c1b 0xc5a308c0af090d 0xc52014c3150052) (w 0x4ea309c0290542 0x1856104820b004e 0x3ba30bc235090d 0x8ac10446198142)) (q (w 0x1876043820a8c37 0xa1230bc61709ed 0xf4c1e2442d885a 0x18861e983f08c3f) (w 0xc62311c0d50499 0x52c1c643198522 0x10c621882848c4b 0x7ea313c177074d))) (q (q (w 0x89430846298142 0xb622eac4fb0baa 0x1640784611852a 0xc6c14882dc8c57) (w 0x18be079862d811e 0xd3a040c08103cd 0x42c0ec41e7821a 0x4e6083813883b3)) (q (w 0xd4a1a7c36307b9 0x42c0eb4353821a 0x5c6084817083af 0xea20eac10b03a9) (w 0xd7c1c6436186c2 0xea608585ac871b 0x59a1eec10d0be1 0xd6c1e741678202)))))) (q (q (q (q (q (w 0xa6613e8298879f 0x5a215ec27f0579 0xd5c1c341698202 0xf461ad83d0870f) (w 0x70a0e2c1030389 0x3fc09341c38206 0xbae14082ea824f 0x592174c28105d1)) (q (w 0x3fc09541658202 0x4a607f81288257 0xd1a1a4c1050691 0x4141a54347820a) (w 0x16b608585ce8697 0x89a20fc103083d 0x4040ac422789e6 0x173e13f85fe82b3))) (q (q (w 0xa1fdc3fb0005 0xfdc00143fd87fa 0xe1fc800287ef 0x43a1fcc405021d) (w 0x10240874405880e 0x43e205810e880f 0xa12204c42b0509 0x11a42274285885e)) (q (w 0x10ae23484348817 0x104a200c4690801 0x11ac20a441388d2 0x10162358404882b) (w 0xfda204c46b0811 0x119c20343f788ce 0x10b6233842c880f 0xa12001c45d0005)))) (q (q (q (w 0x113421c428588ba 0xfee22683fa885f 0x106a218c44d0861 0x109c1fe441b884e) (w 0x41e083801087fb 0x42089c1130021 0x424008410d821a 0x42e08580108213)) (q (w 0x42088c1110021 0x13ac0084427896e 0x10e62788010886b 0x46a008c4f50021) (w 0x3408d40098012 0x3e007811a801b 0xd1a08dc2830691 0xa0c1a543478506))) (q (q (w 0x46e1aa811a8693 0xd221a3c355068d 0xd741a9434986aa 0xd4e1ae83dc8697) (w 0x42a1eec2b70c21 0x108a226c00d0012 0xb0419b442387f6 0xf1c18283c8889f)) (q (w 0xd860be8360860b 0x109222ec3fd0889 0x119e006800f0012 0xcd2234c1b30b2d) (w 0xa5c16e446b85c2 0x3bc25c405580aa 0x1754112860c896f 0xef2275c4fb0422))))) (q (q (q (q (w 0x26c2e744f18796 0xa4041842489eb 0x1242124597862e 0xa419983350106) (w 0x17c617685d5862e 0xf641b0c36107e1 0x183630c86168bff 0xd3a30bc2b10665)) (q (w 0x119a0f6c3f103da 0x6414c434f8a0a 0x18c616d82d908cf 0x43c27c81730495) (w 0x134428183cd0c16 0x18cc19683bc8c67 0x18c415b832f068e 0x1024218843708a2))) (q (q (w 0xedc1bd83850706 0xcec27e8503076a 0x18ce13a84fa8707 0x7b4184826909d6) (w 0xcf4250850d07e2 0xc241d083828613 0xc7c2e5850d0776 0xd9c1da43098a1a)) (q (w 0x13ae30183308707 0xb6c16c843708cd 0xf92233c3230812 0x18d61c283b90286) (w 0x3d427d847107c5 0xc9c250848701ee 0xc262868309067a 0xc0a238c13f021d)))) (q (q (q (w 0x18de18d8315010e 0x92c12380d70385 0x88410d810f02e6 0xd3c09e827504ee) (w 0x9a413584f909f6 0x1284268860b04da 0x10842188309067a 0x140c2868323050a)) (q (w 0xc6a06bc33b09fa 0xf5c1e341c3815e 0xb2c16c41cb8396 0xfc00a83fc8613) (w 0xd021ebc2dd05b2 0xba2210c42d0892 0x1fe1df83bd00fe 0xccc19a82c50b2d))) (q (q (w 0xbdc07084248893 0xaf22cbc333066e 0xfe16e82d9007e 0xa3c212829b0b3d) (w 0xafe28282bf058a 0xaf401f80010531 0x10b42338437087a 0x165a000c3230812)) (q (w 0xc2425082910b3e 0xbdc15f8001067e 0x13f4281838f0892 0x17c419384870616) (w 0x12da000c5010a0e 0xe541264299811e 0x3bc1eb81c10786 0x109407284b909f2))))))) (q (q (q (q (q (q (w 0xa6418d8291053e 0xcdc17082f70186 0x10cc23382b10666 0xc2c26884fd0a06) (w 0x5920e0c5070646 0xf0420a810f0372 0x10dc217803d02e6 0xe6c17083e1070a)) (q (w 0xed41db82db0c62 0xb2416682cb0c02 0x140c00085090382 0x1434191830b09a2) (w 0x606b85010b96 0xed41dc82cd0c4d 0xe3c14cc37b0383 0xaf628684fd0a06))) (q (q (w 0xafe1b482910635 0xe1616682cb072d 0xed41dc83a508e1 0x1fc1e683e106d6) (w 0xe1421885bb0882 0x415e8509068a 0xc2c26884fd0a06 0x143419180d70b96)) (q (w 0x1fe17a85d48003 0x172c03f80010a15 0x1152000c0d70a02 0x185c16c407f87fe) (w 0x2fa06bc3150522 0x7940eb42bd8102 0x10a220ac25707c3 0x10be078805f067e)))) (q (q (q (w 0x10de19b80890601 0xf02220c19f021d 0xac419b444985c2 0x119e163833688ab) (w 0x1804180800b0112 0x12de0e8820888e3 0x59a2e5c21104e9 0x16ea203c407082e)) (q (w 0xb2c20bc03f0876 0x1756308831d052a 0xcdc17082b10bb1 0x78c0ec45d9866a) (w 0xc4230bc20f041a 0x1752313c2e50136 0x8fc13d45d5871e 0x18ee064824a8c73))) (q (q (w 0xd3a21bc4370665 0x13c41f3463d83d6 0xb840e0837906ce 0xb641488293062a) (w 0xe3c27e85030562 0xa9c2c3837c86cf 0x10f421d842d08ae 0xc6c1488309007e)) (q (w 0xcdc06180ef011e 0x140c2ea84ff06ce 0x4280838f09fa 0x10b611f83ec86cf) (w 0x142c1d583670a0d 0xdcc10643678972 0x10ee05783ed0636 0xbdc06ec0dd0669))))) (q (q (q (q (w 0x10962cb82c1084a 0xce406180970c19 0xef417086110562 0xde41f683e70796) (w 0xda204bc29506d2 0xb8414883bd0bce 0x3bc04783170636 0x25c27f85d90186)) (q (w 0x25e28383450002 0xb6427c830f0c09 0x10dc1a782b104ba 0xfc421083d907b6) (w 0xe241da83a10746 0x140427e850306f2 0x18ca19cc4ff063a 0xce41f68211047e))) (q (q (w 0x121c00085090972 0xce61b384ff0642 0x974250863b09f1 0xef41a7839304da) (w 0xe841f883cb07b6 0x10f61bc8389076a 0x9c0a382030271 0x10ba09cc31b06ee)) (q (w 0x12840df80c3054e 0x109427b8337076a 0xa3c10782b10722 0xa6c1ba831305b2) (w 0x6cc09c8291053e 0xf9c1e583bd0782 0x18c170843d07da 0xce42f8862f01ae)))) (q (q (q (w 0x134427e85030a0a 0x12e41b385090696 0x25c000850b0a02 0xd9c28484b90a16) (w 0xeac1a840978a02 0x4e6158843681af 0x17c03183fd087d 0xa5431382dd007e)) (q (w 0xa6e0e7820e8407 0xa7e1c4823307d9 0xcbc20981670495 0x161416c84570572) (w 0xde40e083b50526 0x9dc108819f07da 0xcec27e850304ea 0x30601980c082cf))) (q (q (w 0x13e4134816709f5 0xe3c19e84a10c16 0xeac28380970002 0x9ac136834e82cf) (w 0xe240e0c33d0942 0xff215cc0970002 0x13e4275816305ce 0x140c19d860b0866)) (q (w 0xa4c1ce84d109fa 0x141c1a28369052e 0x142415b850b0572 0xae61bc809702ce) (w 0xa440e0814706ed 0x18ca0e0c3ed05b2 0xefc0de84f7045e 0xf9c1f683cb0422)))))) (q (q (q (q (q (w 0x141c1a2860b09f2 0xadc1a5850b0382 0x404b81670a12 0x25407740978572) (w 0x706168833282cf 0x18f215cc23507d5 0x5441f5862102fa 0x6000809707a6)) (q (w 0x25e14483d90bd9 0xef41e181df07a1 0x67c0d083fe83bf 0xe04090836a85a3) (w 0xc4e05080f28243 0xc5a19cc1dd083d 0x95a1a5c2f90162 0x58c1ce434f83a6))) (q (q (w 0x37617d80dc86a3 0xd9e1c4824107d9 0xee21bac22107fd 0xf6c1f5437786f6) (w 0xcf412f84a28703 0x33406883fc883f 0x64c0cb83f8884b 0x33c06983fa8327)) (q (w 0x87e10f8274832f 0x9ea0f2c1e504ad 0xf1a217c1b10476 0x3c20e6c1cd07aa) (w 0x81412b43d58196 0x115e042810a887b 0xf241e281e903a9 0x128617b8316890f)))) (q (q (q (w 0xf2225cc2f50791 0x134617a83c503d2 0xbd426881d50791 0x13ae0b6841489a3) (w 0x45c0a381d90415 0x15d227bc6170276 0x6f40fc44f98b8e 0xa0c1aa85d089fb)) (q (w 0x1406179828e8507 0x1592281c11d0bc5 0x9742264505868a 0xf9c1d481e306be) (w 0xf1404583eb02a2 0x11ba0f1c3d3078e 0xb7202dc05b00ca 0x19407943a9852a))) (q (q (w 0x142603284be8a0f 0x161e0b283fb0831 0x165e0d581a70899 0x136a0b8c17902e1) (w 0x136e294800d0012 0x222eac4c70019 0x175421345e3898e 0x3c26d45d58bc6)) (q (w 0x131c00785d489b7 0x2400784de898f 0x175629d816b02da 0x178e09a80ab041d) (w 0x179e29e82950a69 0x63a2f8c17d07e1 0xf1a305c14d028e 0xc9c240435386a6))))) (q (q (q (q (w 0xc9c247460d8966 0xcf4252462f8ace 0x18ee15b82d88c67 0xc5a31ec2b705b5) (w 0x4d4107463f85f2 0x190e1a285188c83 0x1ac03882d500a1 0x1c611e827a80a3)) (q (w 0x6b40978069031d 0xb5602480e6825f 0xa82322c23d07d1 0x191e1818637000e) (w 0xdba324c3ed099d 0x49c1b5464b868a 0x193e11783ec8c9b 0x194618f83210935))) (q (q (w 0x120a329c3270919 0x8ac13d4655864e 0x22c0ec46578356 0x1944329855a8cb3) (w 0xc5415586128ca3 0x196e19084968ca7 0x834104808503b1 0x197e05784c08cbb)) (q (w 0x198611e8237098d 0x1892331c3ed0ca1 0x3ec217462586be 0x1136007844c885f) (w 0xa0a320c0b30c81 0xa3404b4283820a 0xa360808586812f 0x13aa2c3c023062d)))) (q (q (q (w 0x14a426d44eb8016 0x14a609a861689b7 0xd22332c34506d5 0xa8418d466788a6) (w 0x19ae011820c8cd3 0x1402336c26709c5 0x103c093444f889e 0x1fe03f83868a03)) (q (w 0x16020e4c1c90411 0x421c3c57906f6 0x15d4004800d001e 0x19c615b83308cdf) (w 0x81a339c2b70739 0x2bc1054675825a 0x197e32f84828cef 0x43233cc2e30779))) (q (q (w 0xd74004800d001e 0x19ee0e3844c86bb 0xa233ec00f020d 0x3141fe467f85ea) (w 0x24c1fe40c5818e 0x31e0d884c68127 0x82a06bc0d7073d 0x9e01381310cf6)) (q (w 0x120a1cfc0250cd5 0x674237466b815e 0x101620285008d03 0x132a280c0b10415) (w 0x6f40fd46838756 0x191411b835c8d0b 0x3c242423787d2 0x124c0048493001a)))))))) (q (q (q (q (q (q (q (w 0x3c00481088927 0x1a1e06484aa8c8b 0x1a1a344c0f10b36 0x32c252468781aa) (w 0x3c00484348d17 0x160a346c56b001a 0x19416f468f8556 0x1a4605081fc85bf)) (q (w 0xb2349c0c902cd 0x66c13b402d8522 0x1d40dd81fe8d2b 0x2a4056810880eb) (w 0xd8c1af83e6815b 0xd8e02b80f086bf 0x10c2112c22504e9 0x1a5e1da83a30646))) (q (q (w 0xffa34cc3bb0cb9 0x138a34dc21d042a 0xb341d3469d84b6 0x1a7e06883f2874f) (w 0x3ba350c0c90951 0x9220f9c24903e6 0x1a8e260854f01aa 0xbfe1e4830505fd)) (q (w 0x7fc029811d031d 0x1a9604f83f2860b 0x334068806307e5 0x9ac13684e28d4f) (w 0x1aae1d785548d53 0x1884356c5b304e9 0xfbc1a946af8a6a 0x27c0ff46af8d5e)))) (q (q (q (w 0xfe42aa83f3024a 0x3441238173075e 0x9d41248213019a 0x13842a8854504ee) (w 0x1aa409e8559037a 0x148c28985350982 0x4f61a286aa824b 0x922355c6af0249)) (q (w 0x15640de84c10192 0x1aac25486b18a26 0x14d2355c5230d5e 0x54435446ad8d5a) (w 0x49609286ad07a6 0x9be310817d04dd 0x49425486b10d5a 0x1122092c5230d56))) (q (q (w 0xf4c1a946ab8796 0x1abe0c8827886a7 0x138a137c26f06a5 0x69e0d381ab04c6) (w 0xf921a9c2690249 0x118c0de81b5079e 0xdec34b81f30492 0xebc1d685550aae)) (q (w 0x156c28985510a8a 0x148c1a984a90192 0x18ac23b43538982 0x99c271807101f6) (w 0x9a425480c904c6 0x1a4c24643cf8a46 0xd4c0d38513079e 0x148c09282690952))))) (q (q (q (q (w 0x27c07941258982 0x3441f98061034f 0x9dc0f98193019a 0x84c13a435384ea) (w 0x57c1a4435386a6 0x5400e818906de 0x64c20584010146 0x7f427e81b50376)) (q (w 0x922051c12303f2 0x7e203ac1bb00ea 0x7fa08fc21d023e 0x1a7a0c9c18901da) (w 0x26435241b5819a 0xf3e0af8246843b 0x17cc1fe86670241 0x28c13941bb8376))) (q (q (w 0x156c2d98353044a 0x14d427085510a8a 0xd0c0f140a38a26 0xf4c1f4837906d6) (w 0x61a112c5130246 0x43c1fd80150336 0x91c0ff815d02ae 0x84c1128559037a)) (q (w 0x1d413a8211042e 0x48c27085510a8a 0x13fc29180a30a26 0x9ca051c535024a) (w 0x66c0c1410f8302 0x78c1a6855702be 0xeac2ab41818aaa 0x7c4139c3cf03c7)))) (q (q (q (w 0x15540c0851304ea 0x606291812509fe 0xd1c1a1c3d1077d 0xfe41ff840b08ca) (w 0x7e21a6c2170426 0x91c0ab834d021e 0x6042ac81bd079e 0x144c29184e10aa2)) (q (w 0x1ab41ef812509fe 0x1302051c5350146 0x324260410f81da 0x60612582690952) (w 0xdaa00ec01d06d9 0x1a6c229834906f6 0x55c0dd801d03fa 0x15442a2818102ba))) (q (q (w 0x6020ddc12309c2 0x742e8418182be 0x7fc0ae8157042a 0x1514123811f03f2) (w 0x7609184e10aa2 0x60400e81bd0375 0x19b200ec12300ea 0x6040f1407584c6)) (q (w 0x144c291801d0aaa 0x156c051812509fe 0x89411e8074803b 0xcdc15882da823f) (w 0x30c08786a302bb 0x15640de85e103fe 0x43e2898123023e 0x99c03a8389046d)))))) (q (q (q (q (q (w 0x98c0ea407587a6 0xf4c03a83c50116 0x47c03a85c0823f 0x13fc051810f0aaa) (w 0x1d600e8523024a 0x1d42ac81bd04e5 0x144c291810f0aaa 0x28c00e812509fe)) (q (w 0x10242238328803b 0x91c03d833880eb 0x29c2d740a38496 0x47e2e58534821f) (w 0x197408e85e906d5 0xe72092c555003a 0x1a5427f4181868a 0x11020f1c3ad0377))) (q (q (w 0x9dc11182210d2e 0xebc2aa827506f6 0x13842a8854509fe 0x78c2ab86950ab6) (w 0x4b4206865c8447 0x74354826b0466 0x4f41ed8124844b 0x9bc108855907d6)) (q (w 0x8941d7855704ea 0x6ec29a81e30446 0x1942cd41258a6a 0x6ee096865c827b) (w 0x7120f1c3db0cb9 0x100c06c41c58846 0x1ec0e240d987ee 0x84c1fc407b8206)))) (q (q (q (w 0x17c03180d8838b 0x428480f28447 0xc3c16e4225897e 0x19425d423781e6) (w 0x9be0068644847b 0x8e61ed823907d5 0x9060198241017d 0x3a6007800d01d1)) (q (w 0x9d2139c123030d 0x41c10443298436 0xd3604785068673 0x10ca1a9c55d0841) (w 0xca42674389867e 0x19411b43c58976 0x19721f4c001097a 0x57c12541338266))) (q (q (w 0x100e12d800c87ef 0xce2205c0d50a1d 0xfd42bf43398216 0x30611880c087eb) (w 0x188a211c29506dd 0xea4264444182be 0x3ec02d8237088f 0x17a6091866488c7)) (q (w 0x128c311c0c901e1 0x188a322c06504d2 0x132c258866780ca 0x194344466d8a5a) (w 0xd72349c5250986 0x19ba34bc26704c6 0x148a34dc26704c6 0xaf433b43e987d2))))) (q (q (q (q (w 0x19425e42bd815e 0x18cc344849c8d3f 0x148a349c693067a 0x16c34945238d42) (w 0x122409e84828d27 0x2427346a1891e 0x181a273c00f001a 0x35429846a38a46)) (q (w 0x157c27346a58ace 0x157e193853089cf 0x1a8631786a1027a 0x12221c0c2290701) (w 0xd8c260455f8abe 0xc8424a436388ee 0x1aa627c844c88ef 0x17d2356c44d0b81))) (q (q (w 0x45c09940238046 0x34004867c8267 0x1ac6133844c8cfb 0x1ace2b3833d0965) (w 0x1a6a2d4c5a90419 0x1a8235ac22f0456 0x1a86328831705ea 0x8bc35046b7881a)) (q (w 0xd3605c834d0d6e 0x193c1f5837103c5 0xc9c099869b03c7 0x4ce1a683270d6a) (w 0x7620f4c1e903b1 0x52c09d8615000e 0x193c1f583db0cba 0x19431685068297)))) (q (q (q (w 0x52a1edc65106e3 0x2e40bf83db045e 0x2e612c8133069a 0x168a099c22f0819) (w 0x16e0bf868100b6 0xd36117813303c5 0x8bc1a681330295 0xc9c267413382fe)) (q (w 0x2e612c80b90266 0x1492099c52306c5 0xd3625280cb8196 0xc5c05e83070101) (w 0x175a05ec0af0cee 0x22c27b430786f6 0xc6c18b820d0056 0xaf21b1c0af0cee))) (q (q (w 0xc5c10682ef0292 0x199c2404149815e 0x2e4244848304d2 0xf6e116840c8173) (w 0xf6c29886670965 0x16a2240c0b904d2 0x932252c22d015e 0x4740af818901da)) (q (w 0x82c106866d0366 0xfa427bc507011e 0x9a40bf83ab094a 0x1a8a252c0b9045a) (w 0x1204291c269063e 0x6c4017813a8903 0x1a4c07d827b0176 0xc5c17782f50102))))))) (q (q (q (q (q (q (w 0x5fc0578677041a 0x9a424080bb845a 0x12aa09dc4a50172 0x13da0d8c6050b22) (w 0xeac05c822d04d2 0x14c421d83e88903 0x2e4116817f0902 0x98c0a286a887d3)) (q (w 0x4ca0a2c27b0bf2 0x8340a280fb08c6 0x8b4283808f0416 0xd8c05c83e904d2) (w 0x2e409d822d02fe 0x8b41b1413387d2 0x5fc09d84a50172 0x4ec29181328277))) (q (q (w 0x4ee1a285d88267 0x2e411683db03c5 0xc7c05e84c0828b 0x133c116805b01f6) (w 0x2e41d584cb028a 0x130202dc2690266 0xf6c267831f0176 0x4cc02d80b904d2)) (q (w 0x2f6116814a8177 0x9ec1338263018d 0xc1c26740c781f6 0x16c05d84c9017a) (w 0x8b409980c708de 0x16e12c817f0172 0xda05cc65b0aad 0xde035806f055e)))) (q (q (q (w 0xe9a035c35700fd 0x151c1a9406f86b2 0x2ee08185f280ff 0xcd4180828b08cd) (w 0x82c32c8316817b 0x4ce14a84c8818f 0x6ea0a2c1cf0215 0x52e1158117822e)) (q (w 0x19ba02dc05b0001 0x98c0ddc4e3063e 0x96402d8267022e 0x78c116865083c7) (w 0x3cc22384c083c7 0x91c0aa818f00a6 0x8340d9808f0b4a 0x6ec0d5812d0c36))) (q (q (w 0x72c328822d04ce 0x9640f183ad03ce 0x6ac13d41bb80b6 0x6cc17083c28357) (w 0x2bc1168677062e 0x14ac2968489068a 0x23c15f41e38a5e 0x126424b8605068a)) (q (w 0xdb2115c60d0906 0x834157c291023a 0xc06057822d0636 0xa4418d808f0c11) (w 0xd1407c836908da 0x120c24c84970456 0x8ae193837b0602 0x8ac13382630d19))))) (q (q (q (q (w 0xeb40a5832703c6 0x78e12c805b0376 0xdba115c0c30bb1 0xb8414883c30a06) (w 0x18ba1a9c3170636 0x2bc2c880ef0456 0xd142678353011e 0x15ec2c0857f0a62)) (q (w 0x6ec1d6825903c6 0x99c26d41e380b6 0x122411680f70292 0xe4c02a864c8457) (w 0xf9431a80a3034a 0x10c41e58411083a 0xe841d183a507e2 0x125c24883b50772))) (q (q (w 0xc8c11583010b12 0x5fc13881ef064e 0x1561bd83bb075a 0x3dc33b81490d61) (w 0x28e2b5858f045a 0xab42cb81530899 0x81415082670d1e 0x160c2e183170402)) (q (w 0x72c17a84b90cfe 0x16426741498696 0x12cc16d80f908fe 0x15fc2b382b7067a) (w 0x28c0a483ad00aa 0x79c12c81e30396 0x15602d81bb075a 0x19bc19383010925)))) (q (q (q (w 0x98c13386570d1a 0x15602d81bb00aa 0x15602a83af00b5 0x183a051c1cf0a01) (w 0x17bc14d41498522 0x134a0a9c0a70b92 0x22c30b41a5815e 0xe441b441bb841e)) (q (w 0x78e12e84028397 0x8ae12b825b0ba9 0x3a4096860b096d 0x96c12e80e5008a) (w 0x1160e8816d04ae 0x129a074c3270915 0x11d2116c33d04be 0x14da138c001060e))) (q (q (w 0x3d415e422d845a 0x78c11880330182 0x137c138822d05da 0x14d40a980af062e) (w 0x3a429e853b063e 0x66c1f1403380aa 0x3d634a80008183 0x2bc08740338066)) (q (w 0x13242c88560821f 0x30407441538a56 0x492074c00100aa 0x15407480af063e) (w 0x142416e40e98066 0xc7c092831b0522 0x402a80e901ea 0xe4414c40338066)))))) (q (q (q (q (q (w 0xc8c1bd8331076a 0xc7c18b812481d3 0x20c0878484845b 0xaf623583c284e3) (w 0x14fc1a2833d0a6e 0x14f42538541075a 0x5b412b81d10366 0x19c079846e8603)) (q (w 0x23c102818f00a6 0x153c19e84a8860f 0x1544168838886a7 0xd8e25484e10a8a) (w 0x474096836d0d19 0xd8c18d820d0522 0x844110831f0646 0x6440d1830704ea))) (q (q (w 0x974180816d04ee 0x5b412b825f04b6 0x3a40a4430180aa 0x8b409282e10636) (w 0x164406a808f063e 0x52629085390a66 0xc1e18d82af0c2d 0x49424580af0bf6)) (q (w 0x52429b831f064e 0xd8e005853d097e 0x120c2af85910c5d 0x8321b7c08f015e) (w 0xe461b6811d0b96 0x16ec1f980770491 0x166c06a80150676 0x14ac264856102a6)))) (q (q (q (w 0xe4427485490ad2 0x4941b7831b0522 0x15418f83270646 0xd1430141538072) (w 0xb8417a84970932 0xcdc19a82b1058a 0x2bc241855f01de 0xa441c8436f811e)) (q (w 0xc9c1b783918636 0xdbe02a831f024a 0xc6c148845505b1 0x4941b7858f015e) (w 0x1541b18153063e 0x14da180c0330602 0x197a1b1c4a7067a 0x158a1b7c08f01de))) (q (q (w 0x3a41d685f50a0a 0xdb4307811d06aa 0xc5c18d82e10522 0xc7c193836f06a6) (w 0x1582074c37b0b12 0x3a41a9c4af067a 0x37e06180df01ca 0x8b409282f5060d)) (q (w 0x3bc29b808f063e 0x2c29e84bf0292 0x4941b7839081d3 0x9d20a4c31f064e) (w 0x67c257838906ea 0x54c1f180e10342 0x5242b4854909d2 0xc8c02a80c301d2))))) (q (q (q (q (w 0x37e180803301be 0xc7c29a80b10535 0x137c0e7822b025a 0x3c108867481d3) (w 0x43c12d825d04ea 0x16bc2468553039e 0x84405183388293 0xc7c193814904ea)) (q (w 0x6ea074c05501d2 0xd2c116831b055e 0x69424241498162 0xc7c19381250292) (w 0x22c2e585008293 0x163c09280af045a 0x52429e8435063e 0xcc02a80e90293))) (q (q (w 0x9c4269403381be 0x292074c31f064e 0x3bc2dd80150802 0x12a4260833b07aa) (w 0xc8c18b854f0aa2 0xdec2c4831f064e 0x38c06d835303de 0x22404180730186)) (q (w 0x52401980df01d2 0x14da019c05501be 0x150a052c53f0ce2 0xcc28680550d2a) (w 0x63c09681e281bf 0x6440d1847f00ce 0x1542a1857504ee 0x3a606f816d0066)))) (q (q (q (w 0x12ca0a4c25b0cdd 0x3a0a9c33d04be 0x29c0ed8207025a 0x156c190849b044e) (w 0x67c0d082110146 0x95c0b5827704ea 0x1542a1857503de 0xcc0748011039e)) (q (w 0x9dc2a140a381be 0x1842053c03300aa 0x1b20d2c31d09ea 0xc6c15082a9055a) (w 0x23c00a81a5024a 0x13426785930b36 0x6440d1847f00ce 0x159c19e84b3014e))) (q (q (w 0x1542a1857309e6 0x15ec051853101be 0x23c302404d8066 0x494148831b099e) (w 0xcdc158861105b2 0x1082053c5310966 0x37e18e82950612 0xbd42bf813b0b01)) (q (w 0x49419b8335058a 0xcac05380eb01be 0x1542b9854d009a 0x13601980a30af6) (w 0xcb42e780150621 0xc7414a83a90c22 0x1cc2b984f30ace 0x15ec2ad804d0022))))))))) (q (q (q (q (q (q (q (q (w 0x77416840a78066 0x3241c482750492 0xc7406f84cf04ee 0x13cc2ad80a70656) (w 0x1542a185730a9a 0xcc05185310af6 0xa8c03185ce8147 0xa8426782dd05b2)) (q (w 0xbc42b386370522 0x2c41a5831705ee 0x13400880730146 0x136019857309e6) (w 0x9d4124808f08d1 0x14c426780a381de 0x3a4053c0550a86 0x37e02680c30066))) (q (q (w 0x4406d80e30d65 0x29c026803301be 0xce02680c30066 0x13618182890cd1) (w 0x29e08181050785 0x14f42a0864b0a7d 0x136026831681b7 0x19ca06fc08b0c39)) (q (w 0xb9421440e9868a 0x4ee0b682568207 0x12820d2c2c10665 0xbdc2ee41bb8162) (w 0x6960d28600839f 0x6220edc0590b55 0x8d433b42278246 0x8b61af85ec8457)))) (q (q (q (w 0x167a0d5c23b0355 0xeb4000423b853a 0xa26170831884e3 0x42214dc0950a0d) (w 0xebc00042a982da 0x5360a6840c855b 0x1a2a157c35d0d59 0x9da160c0ef0b22)) (q (w 0xc9421942e58346 0xb3616683b685e3 0x63a180c06505b9 0xc1e0b680e5087a) (w 0x93218cc09107f9 0x21c19a424d82be 0xb8c198432d81c6 0xd4e1a2857e8697))) (q (q (w 0x9ba1b6c69d0249 0x6f40ff436f83d6 0xe4632983e686eb 0xc4217ec64705f9) (w 0x30c077439385c6 0x6c41608524874f 0x404082839c8363 0xf5612f801c8583)) (q (w 0xf6e24e833d0985 0x721f2c6950a69 0x13fc1f283e784b2 0xfa604581d687cb) (w 0x47c13a840d0b65 0x155208fc5350ab2 0x16141b6864b06ce 0x5dc168845b04ba))))) (q (q (q (q (w 0xa9c15283b50772 0x154400e833f00ea 0x84c10d854509c2 0x144c10c848d023e) (w 0xf5425485b30a6a 0x47e1f3853504ea 0x15642aa83450685 0x96c271840d06ce)) (q (w 0xb44246846504ba 0x86410d821303e2 0x9d413b82110b66 0x144c2708551003a) (w 0x761f38535023e 0xf9400e83ad0aad 0x3cc04f80c4803b 0xb8c338411f81e2))) (q (q (w 0x14da0f8c5150a36 0x183c29e421984ea 0x540ad85d086cf 0x3bc078824b007a) (w 0xf5618e843286db 0x75e17b82f503ad 0xf9619982d50669 0x63a1f3c3af0065)) (q (w 0x86c2904401849e 0x3b412444038a62 0x7ec0da81c4883b 0x71605d841d01de) (w 0x12fa087c0ab021d 0xc8429a441d8d2a 0xde41dc819b0916 0x51405980ab0cc6)))) (q (q (q (w 0x64420044298402 0x433183790772 0x8041cf82050852 0x9640a280b30156) (w 0xe4e14a8392828b 0x5140728047066d 0x11340a783ec808f 0x11c183814f82f6)) (q (w 0x8042e38145038e 0x8042e3814e808f 0x5140b6818f038e 0x3cc1ed414f840a) (w 0x23c0a7805304be 0x35a023c001008e 0xe2c1d8828f0586 0x78c1ec83ef053e))) (q (q (w 0x5fc2e3814503a2 0xfb41f5824f008e 0x13c01b40478402 0x51c1b74037800a) (w 0x3cc35380ee809f 0x53e1b9862481af 0x8a0bdc0470419 0xd742de4023804a)) (q (w 0x7442fb8179009e 0x82c10781eb028e 0x5ec104402583a2 0x51e1768334809f) (w 0x2ac0988231040d 0x4c4119804e8157 0xde08a80368263 0x40a08ac101080d)))))) (q (q (q (q (q (w 0xf7c01941038502 0x4ee072813a82f3 0x32a0bdc5db0975 0x4b400040cb8d0e) (w 0x1aa433e8208838f 0x15411783df09f2 0x53e155814e8403 0x99c100840d0295)) (q (w 0x96402d8055045e 0x25428a405584c6 0x354338405b891e 0x1a241a680f08297) (w 0xbe40e983c88403 0x5ee0bd84ce83a7 0x1882102c4030a1d 0x68c237417d82fa))) (q (q (w 0x2fe30580be840f 0x82628c80a10991 0x49609280550039 0x115c041810d0791) (w 0xa41628317066a 0x105a105c59905ea 0x83e16c82cb04fe 0x91c02081730229)) (q (w 0x19fc09241158492 0x81c13b422f863e 0x14f41bb8542840f 0xa541a2860e849f) (w 0xa7e343834c8503 0x14520a8c3d302a1 0x54415742ab8816 0x81e10384be8587)))) (q (q (q (w 0x158c2a782810ac1 0xc741c442c58ace 0xd361528432860f 0x5441af81eb055d) (w 0xbbc18b4151881a 0x14b41a2852a83d7 0xbbe321851a855f 0x5a21aec15f08b1)) (q (w 0xbd42c341698832 0x5460be815086bf 0x15742b786790aa1 0x14a20bec35b06aa) (w 0x21c012436f800e 0x7442fe82ff0112 0xf1c17c85ac804b 0x12c2043c3d30c3e))) (q (q (w 0x19cc2764089867a 0x159a17cc101020a 0xd7c26785310b36 0x160402980330046) (w 0xbfe357818e8047 0x17d40b882110a86 0x1409a80b3041a 0xeec1f3802300aa)) (q (w 0xb2c15285ba8047 0x6d403282db0602 0x194079809f01e2 0x15bc2a584ef099a) (w 0x96429780550a3a 0x1a5428541718a16 0xbc20b8c1710a82 0x1e4198435f8676))))) (q (q (q (q (w 0x3c2198c0cf01de 0x5c21b9c3350186 0x11c0194377875a 0xe9c1d7841504ae) (w 0x5c4002800b02da 0xf82005c4cd011e 0x30c12b8085028a 0x18ea0a2c08f01de)) (q (w 0xe742dd811b0526 0x65c19783f308a2 0x13bc2b280cf0676 0x46e2be856f0a96) (w 0xb1c16982cf00d9 0x8408d833700db 0x18c077803b0186 0x23c304847d01e6))) (q (q (w 0x10e4196811a832f 0x3cc01d8063032e 0x5540c5818d01de 0x13340478171028a) (w 0x2e0b883ad0016 0x17c031833107f9 0x18ec1a682b70c7a 0xcec2b7854b09de)) (q (w 0x46e26683770afa 0xdf20a2c31905e1 0x51403a82a70396 0x30c266806301de) (w 0xc2415882bb066e 0x13bc14882d905ba 0x46c2b2856f0a96 0xe120c6c57907be)))) (q (q (q (w 0x65e1d183090706 0x16ec06bc0d70999 0x15bc2a584ef054a 0x72e005852f011e) (w 0xcdc06180ef0999 0x23c0e582d90562 0x65c2ac818d0636 0x46c2b283af0af2)) (q (w 0x18420c6c57d02e2 0x25c0c6830b0272 0x15940b883af0af2 0xbb42ef41398236) (w 0xe842b882b10666 0x2c06b852e831b 0xb64148831b011e 0x65c1da85bb031a))) (q (q (w 0x152c2778579070e 0xc8c08d85650ade 0xebc2c0831f0ab2 0xddc09c857d02e2) (w 0x4d409b81788017 0x1541d784fa81af 0x4de15886028237 0x4e633283b30305)) (q (w 0x16602c862d0c11 0x2a0b8c33b0b75 0xf2400541838972 0x15fc31e8566831b) (w 0x72e0eb8334832f 0x18c14983f302e1 0x15cc2a681970c76 0xadc198857b09e6))))))) (q (q (q (q (q (q (w 0x72c1d685670afe 0x15fc1ee8566832f 0x19c01a80be8397 0xb94190847f0936) (w 0x97404085430cde 0xbcc12f8259089e 0x65c2ad80b70396 0x95c1a7857b0aea)) (q (w 0xe400285f703ca 0x3ca01ac4cf075a 0x1a42c64039860a 0xc6a033c191031e) (w 0x2842ad80670056 0x9dc0c88039011e 0x95c0d9851f099e 0x169c12c85430bee))) (q (q (w 0x9da015c257006a 0x1542a1813500ce 0xd6003802b07c2 0x22c0a983350acd) (w 0x13aa01cc0350022 0xac01a803907ce 0xa3414b863a8057 0x95a01ac2b7073a)) (q (w 0x18fc005402b8056 0x19e0d786388073 0x50c0de82130229 0x2de32a84ce8103) (w 0x76205fc2f50015 0xeec18141158776 0x65e17d800a82a7 0x7b20e5c1d10015)))) (q (q (q (w 0xeec31b41d18776 0x7661dd847083af 0x2a0f6c3bb086d 0x134400540dd81ba) (w 0xb1e1dd86168527 0x2a0e6c1cd0015 0x19fc00542cf8b82 0xb96243800a85a7)) (q (w 0x2a178c5fb0015 0xeec06342f3881a 0x45e1dd8116818f 0x13206dc3bb01b5) (w 0x114005404d8776 0xbd62cc800a808b 0x2f20a6c14d0015 0xeec17e40bd8776))) (q (q (w 0xbf630f800a85f7 0x2a161c2c30015 0x8bc005420b8416 0x74e0e9800a845f) (w 0x2a043c0870015 0xeec0be40238046 0xc0e1dd836e82fb 0x2a0a8c1510015)) (q (w 0xeec0f441eb83d6 0xc161dd83e883d3 0xcd2005c0250015 0x6a40064025817e) (w 0xd141cc41a9835a 0xc661bd8664835b 0x14b429585e90a1d 0x14fc2f48510865b))))) (q (q (q (q (w 0x6f412643338a7a 0xd3610f82d0849b 0x816290820504e9 0x9ca1a7c0c90bc1) (w 0x214178405780ae 0xbc2042c2930306 0x12416984d70106 0x12605f82f5066a)) (q (w 0xc0a041c31d0b9d 0x67402b42938166 0x676134849c80af 0xa3a1b7c3c5097d) (w 0x16c4007428f8b62 0x362d8800c801f 0x19ea004c5b10011 0x16c401343778b62))) (q (q (w 0x9be2d8826e804f 0xb0a0f1c5b103c5 0x16c402242c38b62 0x6a62d881a8808b) (w 0xbaa1bec1bd079d 0xa54188807d08ba 0x3cc077803b00c6 0x8a4013804e80fb)) (q (w 0x9f416c40278232 0x4c4137411984fe 0x34c0784229804e 0x24404940d380be) (w 0x17941ce40918232 0x4c40044093871e 0x9f631584788263 0x9fe1b482890785)))) (q (q (q (w 0xa3a013c0270261 0x108c27441318592 0x133a144c0ff020a 0x3ec033428f863e) (w 0x5c4152863a80cf 0x72434c40fb8232 0xb2612d80088393 0xc22175c5070001)) (q (w 0x10441ea8129052a 0x34403183fb07fa 0x46428380ef01e6 0x16d42dc80328253) (w 0xe1e05483168707 0xa0acc11902b1 0x4641fd40038232 0xe6608c83fc8717))) (q (q (w 0x108214cc1190531 0x464142439f8232 0xe9e08c8430850b 0x10ca1d8c1190b75) (w 0x46420443b38232 0xf1608c83f28777 0x80a1e3c11907ad 0x46420b42038232)) (q (w 0xf4e08c84248793 0x312146c1190519 0x46410e40c58232 0x2ee08c80ba843b) (w 0x1ba0dac1190369 0x4641c4406f8232 0x36608c80d88713 0x88a03dc11900f5)))))) (q (q (q (q (q (w 0x4641b642238232 0x71608c81c486db 0x1d208fc119023d 0x4641ea40758232) (w 0xc1e08c830687ab 0xd21afc11906bd 0x4640b840358232 0x51608c814482e3)) (q (w 0xbca03ec11900f9 0x3ac0654119847e 0xbce02a85ac8197 0x7241bc811d0cc9) (w 0xc741cf41c987da 0x74c04243d78612 0xf660ba828c83a7 0xf7615b8673072e))) (q (q (w 0xf1c1f0c30907a9 0x88a04ec09d061e 0x88e1c982950c4e 0x103a1a8c2bb06a1) (w 0x6b2093c1270776 0xde432441398272 0x9e41dc83e30422 0x18c06783988727)) (q (w 0xd7c04880f301de 0xeee06984d50a2e 0xf12165c2cb05b5 0x3cc0778063019e) (w 0x14821f3c0d30122 0x5c21f4c53701aa 0x6415283ef878a 0x33c19782d905b6)))) (q (q (q (w 0x8741d840cf81a6 0x354051432f81a6 0x9b4135800c8147 0xfb40a782c684d7) (w 0x2be05781c3046a 0x12c20a7c3230531 0x23c302829984d2 0x6f41e082e1062e)) (q (w 0xf2c08c82590a5a 0x15428d823f07d6 0xd3c14c41198996 0x132c02a851b0a5a) (w 0xcec19742c784b2 0x2a4073434f8b22 0xbc401281a504d2 0xc8c1a78563017e))) (q (q (w 0x15428d856d09da 0xb1c08c857f0996 0x155a054c2590a5a 0x146c26580a90c32) (w 0x32414c40a980aa 0x96429684cb0152 0x14010806c8153 0xb64148831b016a)) (q (w 0xcdc19a82b105ee 0x14c23d80c3035e 0x2542d581db01de 0x2e402a851b0996) (w 0xf4a010c0a9092e 0xf9c265406d80c6 0x15b4276835f02e2 0x2a424b83250ac6))))) (q (q (q (q (w 0xa6c26540218042 0x2a424b80550a36 0x14fa010c0210002 0x192a054c02104ea) (w 0xe7200cc0170032 0xf1a05ac0410086 0x205cc09b061e 0x1f42bd40e782d6)) (q (w 0x5ae1c584108233 0x80a0b8c0a106e9 0x15ec0d7c2950612 0xaa0edc289063e) (w 0x80e008816d01ca 0x18c18883090205 0xc7c2798573052a 0x3cc077803b063a))) (q (q (w 0x2e605c83e08077 0x13cc2b98299861e 0xec201dc31f0076 0x18c1b483c506ae) (w 0x189c15d83a9068a 0xa5430881af0612 0x3fc0c4429b8512 0x18640f841018202)) (q (w 0x9b6136849c83e3 0x145208cc4f30231 0xcba15dc4a3067a 0x149c298850f0646) (w 0x87407d42c78676 0xc3e06082ac8613 0x4f61d7813d0001 0x147a188c6070559)))) (q (q (q (w 0xd3a1afc0d50bc2 0xfa4188434f8646 0x1364067831086eb 0x159a09ec13d0a4e) (w 0x4f61ba813d061e 0x712187c60704e1 0x67c0d0805f00c6 0x4aa1bac27701e6)) (q (w 0x6e09f801b02d6 0xfd4032819b0309 0xebc00080c10002 0xd641da412b8756) (w 0x6c2e9413f86ae 0x141c06880cd0b42 0x7bc08d83110a12 0x87200dc4dd06ca))) (q (q (w 0xec4311860500be 0x1424156416b873e 0x6c288816b0596 0x137409e832b0646) (w 0x14fc2a185210a72 0x9d200dc3ab0256 0x60a095c0c903e6 0x3740d2810b021a)) (q (w 0xc7c09240dd817e 0x4f61788124821b 0x3ba024c3290091 0xe62036c0f300da) (w 0x616036809f0132 0x14920f9c0250249 0x2242b143118c66 0x8660a582188113)))))))) (q (q (q (q (q (q (q (w 0x418180df0099 0x22410c821107ee 0x23c14f831705c2 0x2044c3110362) (w 0xa4c0bc40df8606 0x14c210cc0010363 0x30c19b43118652 0x4de170813686af)) (q (w 0xc8c1f1817700dd 0x14ac1bd8531076a 0xd961c7801b0a62 0x404783030065) (w 0xc0e34a85930a3e 0x6c428c8517029d 0xc0c0608001021a 0xd7c2b343c78036))) (q (q (w 0xf1c0f7832906bf 0x6d42ae83f8878f 0xe3c1e343e181aa 0xa4c019436586ca) (w 0x9dc040827487cf 0x409283e70a3e 0x13cc2b98695035e 0xcac1c785310af6)) (q (w 0x6c40ed81248103 0xfce194851883b7 0xfcc1fac13f029d 0xe3c34a800103b6) (w 0x6c1b280810656 0x6c406080008103 0x7bc18180c1821a 0xd7c29841db8036)))) (q (q (q (w 0xc46188850e8607 0xecc093821d00d9 0xda41c282970762 0xd1407f81a106a2) (w 0xfcc18c83e306f6 0xc8c18883c7027e 0x6c0ed86950606 0xf9c01d812483b7)) (q (w 0x3042bd86950002 0x61422540c18036 0x4ac1a883850682 0x15ec2bf851f068a) (w 0x7c093430389e6 0xee430783850342 0x145c17783190646 0x9fa093c37b0a36))) (q (q (w 0x49404780a9068a 0x6f410d831f03f6 0xc0c1f9837b024e 0x20406086950622) (w 0x2060ed832b0036 0xfa2054c3a30769 0x150a060c0c3066e 0xe3c00d853d07ea)) (q (w 0x4dc06041278102 0x148406183e9066a 0x40d885108183 0x14242f38323065e) (w 0x14fc054853909ba 0x144209bc53d06f6 0xc8c00081b102d6 0x14e426e85090bce))))) (q (q (q (q (w 0xd9c05481370a42 0x3c4077853d06f6 0x49c2f2853f0182 0x20600d80810a86) (w 0x149426c8527019d 0x7ac11d8130824f 0x18bc092810f0762 0x4c0da831f0646)) (q (w 0x15742728179000a 0x3542b383290556 0x43e040801b024e 0x9409282b10c21) (w 0x49e061857b06ae 0x432098c0d70419 0x30c0938137804a 0x43e00d8081021e))) (q (q (w 0x4f2093c0b302f1 0x5ae047813d8142 0x35c017802d0c75 0x14c40bc855f07ea) (w 0x18ac00084730a56 0x14c077808f0d2a 0x43c102852501e2 0xeb4011402d8036)) (q (w 0xf52011c6950002 0x17c16c83990566 0x159c2798573052a 0x3bc2cd80150136) (w 0x159c2bd8023024a 0x6840cf81c48047 0x27c017c27700be 0x8c28f80ef0b36)))) (q (q (q (w 0x6c2b984f30ace 0x8e016810f0102 0xca428a86710a35 0x9c206bc2e505c2) (w 0x172c09841b18d2a 0x3bc04786070002 0x1582098c10f0046 0x4fc2748519069e)) (q (w 0xe406b41b587ea 0xe3c0f380ef011e 0x49430c85b681af 0x4c40da80d7038b) (w 0xb401180810036 0x23c1784023821e 0xad4308402d81de 0x15fc02f839907aa))) (q (q (w 0x35e2b984f30af6 0x42e0c681a50215 0x6c406b822f0065 0x49404d80f1002a) (w 0x20400d80ef005a 0x147a00dc023021e 0x712016c08f027a 0x43c077802d0092)) (q (w 0x6e04080230036 0xc3a011c0690001 0xfba016c01b07d2 0x29402f832300f2) (w 0x166c00a853909ba 0xfa42a185370b22 0xb600d802d0a42 0x432024c0c3026d)))))) (q (q (q (q (q (w 0x124077808f05e2 0x6c040802d0a86 0xb605483b28037 0xd02024c3af01e9) (w 0x3b4034c44b0596 0x13942ae8375030a 0x32c15580d101aa 0x85c0d082788103)) (q (w 0x32e03181a6814b 0xf12058c0b10071 0x3ec14b833101a6 0x14ac296863b056e) (w 0x75a069c52709b2 0x35e15182a1012e 0x1240d880a301a5 0x157406b839e8147))) (q (q (w 0x6c149808901d6 0x35e18e829a8113 0xd141c28089024a 0x1a5400081b10ac6) (w 0x22602480a30ac2 0x224051c1510035 0x25c15182fa8113 0x254086c31700ea)) (q (w 0x18640778125011e 0x149428780cf0676 0x43e1ef852709b2 0x29c03982a30b9d) (w 0xb840a982fb05b2 0x25c18d83170522 0x54047801b027e 0x3c2039c5910b36)))) (q (q (q (w 0x1454065802f0102 0x20a040c4e50aba 0xb8c1a5809b014e 0x1cc00a812502fa) (w 0x2042c8859b01aa 0x224024801b021e 0xbaa039c01b02a2 0x4b40c74081875e)) (q (w 0x38419b804b04d6 0x20e11981168097 0xb2025c04b01f9 0xc942bb82d100d6) (w 0x2bc24a83ad043e 0x1a540d0819f0002 0xf7c2b484e904ee 0x172c063402d8376))) (q (q (w 0xda035c0f3011e 0xd1423d81a90096 0x17c417083cb077a 0x361d6800d034a) (w 0x424083821105fd 0x1ac029800d0672 0x6ec1c081150456 0x1cc024802d00b2)) (q (w 0x3d400d80830526 0x764143838c801b 0x8d41d6809707da 0xc1c1eb402d88ee) (w 0x17c1cc8295027e 0xa54313823700c6 0x4041802c806f 0x49414480370d2a))))) (q (q (q (q (w 0x1cc195801b001a 0xb4c085400d8092 0xb605f820b03ce 0x14ac14a80b900f9) (w 0x542025c2890a4e 0xc1a006c01b001a 0x189c02f82230732 0x28418986190196)) (q (w 0x1364295850f052a 0xd541a140538a4e 0x50410984650252 0x5c4314806d019a) (w 0x18e0de80a10c32 0x32c01783d301e1 0x5c407f806280d7 0x8b417084f080c7))) (q (q (w 0x24403640838c26 0x20c15183b300ea 0x146c177838506a2 0x135434a8001075a) (w 0xc2c1ef85170a1e 0x1d4062816680db 0x20c15183b3073e 0xeb429682af070a)) (q (w 0x136434a80cb0002 0xc2c19583df0a4e 0x1cc006804900da 0x17ac1b540898036) (w 0x3fc08284e909fa 0xbc03580688123 0xcac065812b027e 0xd840e083f0805f)))) (q (q (q (w 0xefc1e183cb05c2 0x224048802e80d7 0x124006807300da 0x135401b402f8036) (w 0x49402980630a32 0x6c1ef8049005e 0xbe00680730656 0x80201bc01b02a2)) (q (w 0xebc000806504d2 0x14e13482ba8093 0xc6c148845505bd 0xebc00086070186) (w 0x1240508125011e 0x9a425140498102 0xebc180800080c7 0x492036c31b0522))) (q (q (w 0x145c047806d0532 0x204024805509aa 0x1b621784da8093 0x1a2039c0550c89) (w 0x34407f818500ca 0x6f412681930192 0xcac010815f00e6 0x15415583f680d3)) (q (w 0x11042e6819280e7 0x1a403981bd049a 0x840af804900aa 0xb3c0cb81d480d3) (w 0x98c18f851f05fa 0x154040c085024a 0x1240f3800100d2 0x6640ca80ba8113))))))) (q (q (q (q (q (q (w 0xd7409181ff0123 0x18413484af095a 0x1864189860501a2 0x49401080890142) (w 0x79c0008069010a 0x82034c04900aa 0x1ce034800100e6 0x15740c980610121)) (q (w 0x3441ae8123044e 0xfdc0af859501aa 0x4010804900e6 0x324031406980d2) (w 0x2a41ea406380aa 0x9240dc83f906fe 0x58c0ad83c50732 0x3c400a809b0496))) (q (q (w 0xdfc15f407381de 0x92403b81b906da 0x14641778073024a 0x15426a85170092) (w 0x18c04080ef011e 0x154024802103ce 0xf0a029c05500a6 0x9a42e2406385d2)) (q (w 0xd1415e40738092 0x35403e4081837a 0x226134849e80fb 0x21409280a100f9) (w 0x32404480550102 0x1240f380730186 0x1f6134829e80e7 0x6ac346407380e6)))) (q (q (q (w 0x206130826501ee 0x49402a85e10109 0xcf404084ae8113 0x1fa040c561092a) (w 0xdec05483990712 0x15742b3805f0646 0xb94170814b09ca 0x2042f08039010e)) (q (w 0x26404f80950112 0x3bc0788125011e 0x15402980730c32 0x1a4010804903ce) (w 0xdca029c3ad0073 0x50c14181e10892 0x89c13984fd02ae 0x111403183470246))) (q (q (w 0x3b408083d308a6 0xcac1c780d1019a 0xe428380a1013e 0x17840298001037a) (w 0x1a403e85e080d3 0x914048845880d3 0x1f60b5850680e7 0xdac35283790859)) (q (w 0x7e41f08349042a 0x9140ab819908a6 0x16c113827307a6 0x17342ca80ed013e) (w 0x35427280550092 0x7fc030807280b7 0x17342ae805b01e6 0x15406a80d10b2a))))) (q (q (q (q (w 0x1a403e86070092 0x14c0008039071e 0xaac11e815c8073 0x430380010186) (w 0xe601c805300aa 0x36416e82a50711 0xe64076852701a6 0x2d42878099013e)) (q (w 0x14e26c852d055e 0xe741cb81bf07b1 0xcdc17082b10786 0x143c0698525066a) (w 0x1540798019055e 0x12401c852b0a5a 0x14b415780b500a6 0x5fc01c804900aa))) (q (q (w 0x54416340538186 0x7ca02dc52509b2 0x149c06785250096 0x12402980c309b2) (w 0xc8c298404b8072 0xe1410e80670762 0x149c315805f08e6 0x1224078852d09b2)) (q (w 0x143c02580ef012a 0xe402482af00aa 0x14c042805a80a7 0x12c0778619024a) (w 0x12402a81e70a1e 0x6dc0ac404b8072 0x3cc0ff8061037e 0x254216848880a7)))) (q (q (q (w 0xdfc298813900a6 0x149c196831906f2 0x15428781230a5a 0x1b202dc0490a56) (w 0x254244826304ce 0x124295805708e6 0x402bc0550a1e 0x1ea033c0390096)) (q (w 0x7f4030805d03ba 0x19c07780f303fe 0x12c000812300b6 0x12402a850f0a56) (w 0xe2c0b440498072 0x89c139804102e6 0x10604c809f01da 0x124138803900ad))) (q (q (w 0x3c402182da8097 0x1a7c138404380be 0xe4024804b01e6 0x672024c4bd0073) (w 0x22c179404b867a 0x12ea02bc2cf05fa 0xa9c037405b8072 0x91c1dc83b702ea)) (q (w 0x133c330827b0322 0x6f42628267029e 0xe3c01c84bd0992 0xa5409f820e80bb) (w 0xeac02e405f863a 0x18617b838680bb 0xecc1e683a507fd 0x4841c283bf076a)))))) (q (q (q (q (w 0x6f42df837b0646 0x12d425e84c9099e 0x1740108067898a 0x6408140698072) (w 0xe4409283a9063a 0xefc1e183cb05c2 0x6f42df8351070a 0x131425a84bd0992)) (q (w 0x8401c80690033 0x64033406980ba 0xebc1e7800080cf 0x10ac318406d837a) (w 0x1b4024406f81f6 0x12602e802100d2 0x53a02ec26907b5 0xe3c34184c9098a))) (q (q (w 0x54426740698072 0xe4024806980d2 0x1a5c0a6807080e7 0x18416a405780ae) (w 0x49401282f501ba 0x133c18f80b7045e 0x1cc01c805700e3 0xe402e40498092)) (q (w 0xe403440498092 0xe40a8807080af 0x16a02ec03900ba 0x1322024c0550092) (w 0x1314267814f0756 0x1aac1f2405b871e 0xf0a030c06107d6 0xf24228830d068e)))) (q (w 0x49402f831d074e 0x130c02d823f00c2 0x3dc24e833d067e 0x16e1c78039098a) (w 0x3e41cf86810599 0x2fc4c501d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,1805962143481282566),(4,98967590600839),(5,8338910223695779127410),(6,864793395317973023),(7,98967590600851),(8,1116972981198831736),(12,616564870210906839372668526622),(13,136352328269855),(14,14362787926),(16,15705055338),(17,79724190687278),(18,120410952908914),(19,1121499123834781831),(20,14430126215),(21,74961887160650264221007992),(22,1035948325248057458),(23,864793390754570271),(25,136354878382214),(26,2170472872860861672912885133754378),(27,105565599047711),(28,12953534495),(29,1116955936419405855),(31,1486246157188956230),(32,2150190451166623591223145204506647),(33,253963),(34,6899906538516918657138),(35,1121499123834839191),(36,12953534624),(37,12952756254),(38,69521278376613707965841523),(39,1121499123901980838),(40,435806883542358030672054009992),(41,19109822904840388723010964683852341270),(42,1581239),(43,129205569798258),(44,14428659729),(45,71031513183329967546458162),(46,128655813984370),(47,58336611355112216507834398),(49,102158474949975365736874002),(51,70730646787462472904663070),(53,1053962717046259762),(54,1040394743022313527),(55,32342529260892363460001864),(58,4427668984937130295320),(65,9187514494832574619746),(73,69520318695538267999698986),(78,450407795184123927),(81,105565599449119),(82,4362526761),(83,7718191139),(85,824256599686324359),(86,968367938397724810),(88,118209782112370),(91,16644243486),(94,70730241085215083955568755),(96,475425194379431181811578036251),(98,15089589791726120427526),(101,3691241479),(103,450409992798068763),(107,8486020244494430691359),(109,70730646814484068185931814),(111,6863013036624194723886),(115,102815948431406),(116,517972787932651562),(125,213312437256283),(128,3154403342),(132,94018043199622),(134,338959457180231179092969931488954447134744),(136,95117554827398),(137,99515601338502),(140,614087777147908495059185819670),(141,127005874454574),(143,15089684368967696883726),(146,14362820694),(147,1035946124077359225),(151,788223404620783751),(153,126449676247070),(156,4243233078741328805926),(157,986391134678147211),(159,101),(162,247610978702166955280281190406),(163,120410953392282),(164,1116995523469181048),(168,2039922),(172,264949393471234821048244518918),(178,10994520702001000833034),(188,126456119214201),(189,1116998272918429726),(190,119861129666661),(192,517972787932512298),(193,1017933926738837618),(214,517973337956999210),(215,34760528487584460678905887),(225,118210789040281),(227,100616656707630),(228,616550361403957515835134533735),(229,102816619585650),(230,1121520564580032626),(231,120410953179283),(232,136355281272947),(233,8338914727844826472562),(239,1675405039797813330),(241,12550733963),(242,102816485294234),(243,15705358563),(244,1103484175300837491),(246,986405980367044723),(248,70730204047590304023568410),(257,614087780800692631159679533176),(259,12886081566),(260,1035927976699158551),(268,69521167565563016778768430),(270,14351814606019314769930),(274,105564793733142),(276,9187320822454533054599),(283,5838725134),(284,16711590041),(288,9187239741167089385617),(295,1117019164310503472),(310,11610079260),(311,98967590625448),(312,1925166),(318,1035907085977772058),(319,64985297345479569671209010),(320,544998784011919447),(322,220458792878152),(326,17531121683048928624328710),(327,16643711006),(333,69517477842898376223948831),(340,842269349062525062),(342,1892398),(348,136905573720217),(352,7181254691),(353,136901278662770),(354,74962034928281280326819930),(356,102815881298055),(359,136904365719666),(372,1522266157846519826),(375,8634112154473641828406),(376,120410952876146),(380,15704219683),(384,4698005535),(386,950359589014364275),(388,264949394910116882646202245130),(393,47832447049742),(396,544998784011919398),(404,8120705079),(408,50032745373715),(409,579425458704555252495883436079),(412,828762946549137542),(422,15089887047994566787097),(425,9150638968851158327395),(433,119859653607488),(435,8486367031561879601216),(439,136352328237086),(440,14428790815),(443,842273747646120104),(446,517972784979566639),(448,16711606453),(449,6752310067928904155270),(450,7181451341),(452,224307083542557),(457,4362469406),(460,1841990940500246534),(463,450409445861163036),(473,224307083575368),(477,819705163584626713),(484,3911160153072286105670),(488,204517216788532),(490,224307083665484),(494,264948790447220592726694248454),(505,1035927977974349889),(506,8121040999),(511,15089887040847405711394),(514,2028374673607142817089751238328326),(521,3186987),(525,3350827),(526,12885286942),(527,102816551755830),(531,80273610948638),(538,1035908187906162790),(585,810742502202212376),(611,98967590600734),(619,819735405792378934),(623,864771402066083904),(627,981883686357368922),(644,105557411618831),(709,6980165667),(711,136354878128230),(718,4362534959),(727,963850593868234838),(731,136353804632118),(735,1053905541636317214),(741,1515585),(752,63225878470682),(753,824256600088977543),(754,8634112159971199967296),(767,136904902877388),(775,66527366496326),(780,47832447049754),(789,2080587793),(797,7181393990),(798,7181393934),(800,968374537145409671),(805,517972787932479526),(808,16644751512),(809,128108541436114),(821,968374535332282392),(834,517946396499173398),(838,1035926881885814886),(840,391843957598109727),(842,532527),(844,6863017558368784269427),(853,134704335314994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xf0434281e107a1 0xc5418d82e1011e 0xa141e484610522 0x131402f849d067e) (w 0xeb4000804b037a 0xc841928327024a 0x12f40de805b0906 0x126024838f0072)) (q (w 0x84033806d0979 0x15c010c0390092 0x9fa010c02100ba 0x16fc0de8685011e) (w 0x12e0b780008093 0x202bc1350001 0x62c000405b82da 0x17e097800080bb))) (q (q (w 0x2030c5e30001 0x5fc11240678c82 0x1b609d800080d3 0x2015c02b0001) (w 0xaa40004045808a 0x1ce1c1800080e3 0x12ea000c2030001 0x8601c80550042)) (q (w 0x133c0108329097d 0x194a01cc0210036 0x1ee1f683eb0d56 0x7203ec02f0979) (w 0x7fc04e821100f6 0x14f40de812303f2 0x8429084dd0a72 0xd541df407b83de)))) (q (q (q (w 0x1a5403d407f86b6 0xeac01c827102a2 0x8403e852080f7 0xecc152803e80fb) (w 0xdec024403f887e 0x12f40bd828f003a 0x8400d84cf0992 0x132a024c07b03de)) (q (w 0x66024807b0032 0x14fc2f280c10bc1 0x64017807b0042 0x15da00cc07d0042) (w 0xb6a024c57f07ea 0xf0c1738035007a 0xadc1cb83a501d2 0x661568018806b))) (q (q (w 0x84290837d0a7d 0x6434a807b0032 0x640a880388033 0xe614585fe8033) (w 0x1a6203dc6950a21 0xbc25d407d823a 0xbe00c80210a22 0x8428880370975)) (q (w 0xc6c09240198032 0xc0411b808f0522 0x8428484bf00d2 0x1a60cd8392806f) (w 0xdc1384081801a 0x8413880190102 0x1cc0e481e88103 0x51424582350572))))) (q (q (q (q (w 0x3c4047801501be 0x14e426e80c101de 0x8408d853d0036 0x46c2f283850086) (w 0xdc01084bf0a7e 0x49200dc081005e 0x133c14782ad0432 0x1d41a683b2806f)) (q (w 0x16fc1c280830546 0x132c26284b50992 0xe4c156830b07be 0x8400d800d006e) (w 0x192a039c081005e 0x1324099823500fa 0xc841c082ad0906 0xdc2658073024a))) (q (q (w 0x204010801b001a 0x6c0068069005e 0x28a006c021005e 0x130a00dc00d0042) (w 0x70c17882910c76 0x133c19380b70cd6 0x132c267831f024a 0x6c040800d0032)) (q (w 0x7b2006c00d02a2 0x90c00640198562 0x8612c800c8037 0xe22017c25f0019) (w 0xd9c19182d7023e 0x12fc2f28093094e 0x150c28884dd0a72 0x6b41d081d0806f)))) (q (q (q (w 0x1464194857a80d3 0x554129814700d2 0xec2bd4069801a 0x1a400e828f063e) (w 0x1240aa802f006e 0x59201dc2710042 0xed41c481770836 0x10c191837b049e)) (q (w 0x12fc29e8037094e 0xde00d85430a72 0xca40d082210809 0xd641d2827704ea) (w 0x183c2c5801f076a 0x7e1a2837b0632 0x423f805f0291 0x133c06180e30c56))) (q (q (w 0x6006825d0056 0xdc000801f07e5 0xec006825f0092 0xcd2000c2710042) (w 0x340f28257060a 0x5c1098690803f 0xc4c1ea80c507fe 0x12bc1d183a50c32)) (q (w 0xe6c16085190ad2 0x5e00e80930302 0x3201bc25b0019 0x394006403b8096) (w 0x1a6071800c8097 0x32039c2550019 0x95c006407584a2 0x20600d816480fb)))))) (q (q (q (q (q (w 0x32042c1cb0019 0x16c006408781ce 0x22612e800c80b7 0x32045c2530019) (w 0x7340064091883e 0x25e00d828c8127 0x3204dc3770019 0x73c006409d83c6)) (q (w 0x1b6036800c8147 0x32027c04f0019 0x2c0064047808e 0xae015800c8017) (w 0x32022c0450019 0x8a4006407180e2 0x9e013800c8153 0xf72006c2c90019))) (q (q (w 0x6c02040af8036 0x6e00d80348083 0x14407e80ad0481 0xbc02e8031011a) (w 0x8c043803704de 0x28c084802905da 0x16423d802380b6 0x132c2bb81af0aae)) (q (w 0x4138832b09da 0x22c19b40298042 0xc61a2839d0562 0x6400b403582aa) (w 0x9dc0d184790046 0xd428c853d014a 0xe401481550042 0x5e000802f04e2)))) (q (q (q (w 0x55400b80310991 0xe6401f40178052 0x10c077833f0132 0x12c400f80c30196) (w 0x146c27684cb0ada 0x1aa00cc02f0656 0xe7416b864b03ee 0x30c07780f1068a)) (q (w 0x8e43464023803e 0x10d413e849500be 0x12c04480950046 0x7c06180ef00d2) (w 0xc6c14e80828047 0x12c01182ef09ae 0x30c077808f00d2 0x35c1044023803e))) (q (q (w 0x5cc1db402981de 0xbbc1e14031874a 0xd604c807700f2 0xf401cc031012d) (w 0xcac014801d0046 0xd407880150032 0x6600f80c301de 0xdc004805f040d)) (q (w 0x12c0348019084e 0x8400b8089003e 0x92000c2710002 0x462004c18300e6) (w 0x16dc14780a1063e 0xb200bc01d0656 0xb0a00cc1e703a6 0x6400b80930112))))) (q (q (q (q (w 0x6000827103ce 0xf0c11883450b1d 0xb8410681b30136 0x2f419a80670166) (w 0x15c003805b010e 0x5e024808b0066 0x2400cc0610ca1 0x79c0198017010a)) (q (w 0x1942004c00104e2 0x5e01980670156 0x5c006c0890019 0x9d42f240178066) (w 0xb8410683c30422 0xac05e8335024e 0x5c0d9807500aa 0xcc002800700ae))) (q (q (w 0x60c00c8032800b 0x79c0048005010a 0x13a002c2710002 0x9ba003c233038e) (w 0x140038087006e 0x172c19c40098002 0x1c006805509be 0x2403e806d00d2)) (q (w 0x26a004c001000a 0x1400480070112 0xd4c2bd40018002 0x260bc8010800b) (w 0xd8c19480910a29 0x40108011805e 0x33c18480ee802f 0x133c28f85670086)))) (q (q (q (w 0x12400b857309e6 0xaa00bc03b0002 0x5c00080210022 0x3bc0218308802f) (w 0x13cc267851f0ace 0x84024813f0022 0x400b80c304e2 0xecc062839e8023)) (q (w 0xd141c280830546 0x15742b085630196 0x33a00bc51509ca 0x9c400b813f05f2) (w 0x110c17481de802f 0x874001834508be 0x13942b085630086 0x43200cc0350a2a))) (q (q (w 0x3bc047830b07be 0xeea00fc13f0676 0x5400c801f012a 0xc2c00b80ef01e2) (w 0x158200ac27107be 0x29c06740178536 0x7c418e801705c6 0x9c400a801d02fa)) (q (w 0xc4040401582a2 0x3a4209863d007a 0x132c261815101f6 0x9c400a84c50992) (w 0x2ba008c0010022 0x6cc13f40158662 0xd141bd812700ce 0xcc2b38561058a))))))) (q (q (q (q (q (w 0x10c1988038802f 0xcc00982b701d2 0xadc18f806e8033 0x6609f83230032) (w 0x1415b80430029 0x5c01980130032 0x13040d98066800b 0x133c2df82810036)) (q (w 0x12400b80050992 0x9c400880010066 0x240178044800b 0x21400580670162) (w 0x413881e7000a 0xc8424940058022 0x16bc0898111046a 0x139a004c0070672))) (q (q (w 0x2e1c080070112 0x4e04380a900e1 0x11c07780c300f9 0x340264015811e) (w 0x360038013002a 0x9b2007c089001d 0x2c00684c7067a 0x2e0038381001e)) (q (w 0x2740048089004d 0x2c1c08007001e 0x600880050002 0x21413881e7059d) (w 0xab400880050002 0x3cc02080f08003 0x137425f838f0a12 0x401085110a7a)))) (q (q (q (w 0x28418d801c800b 0xa4409c8053011e 0x14fc19980db06fe 0x144429c8123000a) (w 0x401084bf0a7a 0x1ea002c0010d2a 0x14fa003c0010042 0x8425f40098d2a)) (q (w 0x3603280008017 0x33c0db839500c5 0x14e40cc815905b6 0xc22180f10142) (w 0x4080809902c2 0x61c0cd80f3013e 0x14da001c0010312 0xb6c06782b1066e))) (q (q (w 0x3c406180010202 0x3cc00181f700fe 0x3cc00181f50b3a 0x8400080090002) (w 0x1a540004003801a 0x1c001800b0013 0x2001c0050756 0x8dc29a400586e2)) (q (w 0x15434a80078a12 0x1600280030002 0x154003c371000d 0x15420e400b8d2a) (w 0xe00080050006 0x2002c00b0001 0x542002c005083a 0x1c00040038006))))) (w 0x14001836f0012 0x42 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h56 h59 h61 h79 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1370,Z3422,(R u1 Z8 1)⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),Z3918,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2114 u97 97),Z4024,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1130,Z2656,Z4165,Z1130⟩⟩,⟨⟨(R u65 Z116 65),Z1407,Z3559,(R u65 Z116 65)⟩,⟨Z531,(R (R Z1795 u97 97) u103 103),Z3943,Z531⟩,⟨Z926,(R u48 (R u44 Z2230 44) 48),Z4050,Z926⟩,⟨(R u56 Z1200 56),Z2753,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨(R u1 Z211 1),Z1440,Z3697,(R u1 Z211 1)⟩,⟨(R Z616 u108 108),Z1887,(R Z3970 u79 79),(R Z616 u108 108)⟩,⟨(R u18 Z972 18),(R (R u46 (R Z2354 u42 42) 46) u62 62),Z4076,(R u18 Z972 18)⟩,⟨Z1254,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1254,Z1254⟩⟩,⟨⟨Z317,(R u94 Z1538 94),Z3847,Z317⟩,⟨Z653,Z2064,Z3995,Z653⟩,⟨Z1039,(R u98 (R u82 Z2586 82) 98),Z4127,Z1039⟩,⟨(R u18 Z1303 18),(R u44 Z3085 44),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u95 95) u123 123),Z3491,(R u65 Z26 65)⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),Z3924,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2163 98),Z4029,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2682,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z129 65),Z1424,Z3632,(R u65 Z129 65)⟩,⟨Z542,(R u98 Z1826 98),Z3950,Z542⟩,⟨Z940,(R u44 (R Z2247 u42 42) 44),Z4058,Z940⟩,⟨Z1211,(R Z2802 u120 120),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z3745,(R u65 Z238 65)⟩,⟨Z621,Z1905,(R Z3975 u79 79),Z621⟩,⟨(R u82 Z999 82),Z2512,Z4091,(R u82 Z999 82)⟩,⟨Z1264,(R (R Z2964 u123 123) u125 125),Z1264,Z1264⟩⟩,⟨⟨Z332,(R u126 (R u94 Z1542 94) 126),Z3866,Z332⟩,⟨(R Z666 u79 79),(R Z2086 u42 42),Z4005,(R Z666 u79 79)⟩,⟨Z1048,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4141,Z1048⟩,⟨(R u82 Z1323 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,Z3505,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z513,Z1746,Z3932,Z513⟩,⟨(R u82 Z902 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4035,(R u82 Z902 82)⟩,⟨Z1182,Z2706,Z1182,Z1182⟩⟩,⟨⟨Z173,Z1428,Z3639,Z173⟩,⟨Z554,Z1852,Z3956,Z554⟩,⟨Z951,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4063,Z951⟩,⟨Z1225,(R (R u119 (R Z2855 u103 103) 119) u120 120),Z1225,Z1225⟩⟩,⟨⟨(R Z298 u66 66),(R u94 Z1479 94),Z3773,(R Z298 u66 66)⟩,⟨Z632,(R u98 Z1937 98),Z3981,Z632⟩,⟨(R u82 Z1011 82),(R Z2538 u97 97),Z4116,(R u82 Z1011 82)⟩,⟨Z1274,(R (R Z2991 u42 42) u62 62),Z1274,Z1274⟩⟩,⟨⟨Z404,Z1606,Z3900,Z404⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z2094,Z4012,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1074,(R u119 Z2627 119),Z4148,Z1074⟩,⟨Z1343,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1400,Z3524,(R u1 Z101 1)⟩,⟨Z524,Z1770,Z3937,Z524⟩,⟨(R u82 Z910 82),(R (R Z2220 u108 108) u123 123),Z4044,(R u82 Z910 82)⟩,⟨(R u56 Z1189 56),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z194,Z1436,Z3649,Z194⟩,⟨Z565,(R u39 Z1867 39),(R Z3963 u79 79),Z565⟩,⟨Z964,(R (R Z2327 u110 110) u125 125),Z4071,Z964⟩,⟨Z1242,(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),Z1242,Z1242⟩⟩,⟨⟨(R u39 Z309 39),(R u126 (R u94 Z1530 94) 126),Z3813,(R u39 Z309 39)⟩,⟨Z643,(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3985,Z643⟩,⟨Z1027,(R u34 (R u18 Z2560 18) 34),Z4121,Z1027⟩,⟨Z1286,(R u126 Z3003 126),Z1286,Z1286⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3912,(R u1 Z421 1)⟩,⟨Z817,Z2106,Z4018,Z817⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2647,Z4155,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z3323,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1375,Z3445,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R Z3919 u79 79),(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2115 u97 97),Z4026,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u56 Z2664 56),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z125 65),Z1412,Z3560,(R u65 Z125 65)⟩,⟨Z534,Z1799,Z3944,Z534⟩,⟨Z935,(R u48 (R u44 Z2240 44) 48),Z4054,Z935⟩,⟨(R u56 Z1202 56),(R u56 Z2756 56),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u1 Z212 1),Z1447,Z3703,(R u1 Z212 1)⟩,⟨Z618,Z1888,(R Z3971 u79 79),Z618⟩,⟨(R u18 Z981 18),Z2488,Z4077,(R u18 Z981 18)⟩,⟨Z1259,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1259,Z1259⟩⟩,⟨⟨(R u39 Z318 39),(R u126 (R u94 Z1539 94) 126),Z3848,(R u39 Z318 39)⟩,⟨Z663,Z2076,Z3996,Z663⟩,⟨Z1043,(R u98 (R u82 Z2587 82) 98),Z4128,Z1043⟩,⟨(R u82 Z1316 82),(R u44 Z3091 44),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),Z3495,(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z3925,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z4031,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u119 Z1159 119),Z2693,(R u119 Z1159 119),(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1425,Z3633,(R u65 Z130 65)⟩,⟨Z546,(R u98 Z1828 98),Z3951,Z546⟩,⟨Z941,Z2276,Z4059,Z941⟩,⟨Z1213,(R u127 (R u119 Z2843 119) 127),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z3749,(R u65 Z239 65)⟩,⟨Z622,(R u46 (R u34 Z1910 34) 46),(R Z3976 u79 79),Z622⟩,⟨(R u82 Z1000 82),Z2513,Z4097,(R u82 Z1000 82)⟩,⟨Z1265,Z2965,Z1265,Z1265⟩⟩,⟨⟨Z400,(R u126 (R u94 Z1545 94) 126),Z3868,Z400⟩,⟨Z671,(R Z2089 u42 42),Z4006,Z671⟩,⟨Z1051,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4142,Z1051⟩,⟨(R u94 (R u82 Z1325 82) 94),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩⟩,⟨⟨⟨Z88,Z1395,Z3517,Z88⟩,⟨Z517,(R u39 Z1752 39),Z3933,Z517⟩,⟨(R u82 Z903 82),Z2211,Z4039,(R u82 Z903 82)⟩,⟨Z1184,Z2707,Z1184,Z1184⟩⟩,⟨⟨Z184,Z1429,Z3641,Z184⟩,⟨Z558,(R u39 Z1854 39),Z3959,Z558⟩,⟨Z952,(R (R (R Z2323 u110 110) u111 111) u125 125),Z4065,Z952⟩,⟨Z1235,(R u56 Z2872 56),Z1235,Z1235⟩⟩,⟨⟨Z300,(R u94 Z1481 94),Z3774,Z300⟩,⟨Z633,(R u98 Z1938 98),Z3982,Z633⟩,⟨Z1021,(R Z2539 u97 97),Z4117,Z1021⟩,⟨Z1280,(R u126 Z2992 126),Z1280,Z1280⟩⟩,⟨⟨Z406,(R (R (R (R Z1628 u30 30) u31 31) u64 64) u160 160),Z3902,Z406⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z2096,Z4013,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1077 18),Z2630,Z4149,(R u18 Z1077 18)⟩,⟨Z1344,Z3317,Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,Z3525,(R u1 Z102 1)⟩,⟨Z525,Z1780,Z3938,Z525⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z4045,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u56 Z1191 56),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u1 Z205 1),Z1437,Z3661,(R u1 Z205 1)⟩,⟨Z612,(R u39 Z1868 39),(R Z3964 u79 79),Z612⟩,⟨Z966,(R u48 (R u46 Z2331 46) 48),Z4072,Z966⟩,⟨Z1247,Z2912,Z1247,Z1247⟩⟩,⟨⟨(R u39 Z310 39),(R u126 (R u94 Z1533 94) 126),Z3817,(R u39 Z310 39)⟩,⟨Z650,(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z3986,Z650⟩,⟨Z1032,(R u34 (R u18 Z2561 18) 34),Z4122,Z1032⟩,⟨Z1288,(R u126 Z3004 126),Z1288,Z1288⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1657 u95 95) u128 128),Z3913,(R u1 Z423 1)⟩,⟨Z820,Z2109,Z4019,Z820⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u56 Z2652 56),Z4156,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z3325,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,Z3488,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R (R u34 (R Z1729 u2 2) 34) u42 42),Z3921,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z4027,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u56 Z2665 56),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z126 65),Z1413,Z3582,(R u65 Z126 65)⟩,⟨Z536,(R u44 (R u34 Z1801 34) 44),Z3945,Z536⟩,⟨Z937,(R u48 (R u44 Z2241 44) 48),Z4055,Z937⟩,⟨Z1203,(R u56 Z2757 56),Z1203,Z1203⟩⟩,⟨⟨(R u65 Z231 65),Z1464,Z3706,(R u65 Z231 65)⟩,⟨Z619,Z1898,(R Z3973 u79 79),Z619⟩,⟨(R u82 Z997 82),Z2499,Z4081,(R u82 Z997 82)⟩,⟨Z1260,(R (R Z2959 u123 123) u125 125),Z1260,Z1260⟩⟩,⟨⟨(R u39 Z320 39),(R u94 Z1540 94),Z3849,(R u39 Z320 39)⟩,⟨Z664,Z2080,Z3997,Z664⟩,⟨Z1044,Z2594,Z4130,Z1044⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1392 u95 95) u123 123),Z3496,(R u65 Z29 65)⟩,⟨(R Z510 u66 66),(R u98 Z1742 98),Z3929,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u44 Z2172 44),Z4032,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u119 Z1171 119),(R Z2696 u120 120),(R u119 Z1171 119),(R u119 Z1171 119)⟩⟩,⟨⟨Z139,Z1426,Z3635,Z139⟩,⟨Z547,(R u98 Z1829 98),Z3953,Z547⟩,⟨Z948,(R u46 Z2281 46),Z4060,Z948⟩,⟨Z1214,(R u127 (R u119 Z2847 119) 127),Z1214,Z1214⟩⟩,⟨⟨Z275,(R (R (R Z1473 u31 31) u61 61) u157 157),Z3756,Z275⟩,⟨Z630,(R u46 (R u34 Z1922 34) 46),(R Z3978 u79 79),Z630⟩,⟨(R u82 Z1007 82),Z2525,Z4099,(R u82 Z1007 82)⟩,⟨Z1268,Z2969,Z1268,Z1268⟩⟩,⟨⟨Z402,(R u126 (R u94 Z1546 94) 126),Z3895,Z402⟩,⟨Z735,Z2091,Z4007,Z735⟩,⟨Z1063,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4143,Z1063⟩,⟨(R u94 (R u82 Z1332 82) 94),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1398,Z3519,(R u1 Z99 1)⟩,⟨Z518,(R u39 Z1763 39),Z3934,Z518⟩,⟨(R u82 Z906 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z4040,(R u82 Z906 82)⟩,⟨(R u56 Z1186 56),Z2719,(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z185,Z1430,Z3642,Z185⟩,⟨(R Z559 u79 79),(R u39 Z1855 39),(R Z3961 u79 79),(R Z559 u79 79)⟩,⟨Z960,(R (R (R Z2325 u110 110) u111 111) u125 125),Z4068,Z960⟩,⟨Z1236,(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),Z1236,Z1236⟩⟩,⟨⟨(R u39 Z307 39),Z1490,Z3800,(R u39 Z307 39)⟩,⟨Z634,(R u98 Z1944 98),Z3983,Z634⟩,⟨Z1023,(R u34 (R u18 Z2551 18) 34),Z4118,Z1023⟩,⟨Z1282,Z2995,Z1282,Z1282⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64) u160 160),Z3903,(R u1 Z417 1)⟩,⟨Z814,Z2102,Z4014,Z814⟩,⟨(R u18 Z1083 18),(R u119 Z2639 119),Z4150,(R u18 Z1083 18)⟩,⟨Z1349,Z3318,Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1403,Z3550,(R u1 Z103 1)⟩,⟨Z528,Z1781,(R Z3940 u79 79),Z528⟩,⟨Z917,(R u48 (R u44 Z2228 44) 48),Z4047,Z917⟩,⟨(R u56 Z1192 56),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z206 1),Z1438,Z3665,(R u1 Z206 1)⟩,⟨(R Z614 u108 108),Z1877,(R Z3965 u79 79),(R Z614 u108 108)⟩,⟨Z970,(R u48 (R u46 Z2333 46) 48),Z4073,Z970⟩,⟨Z1248,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1248,Z1248⟩⟩,⟨⟨Z314,(R u126 (R u94 Z1535 94) 126),Z3823,Z314⟩,⟨Z651,(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z3987,Z651⟩,⟨Z1037,(R u98 (R u82 Z2577 82) 98),Z4125,Z1037⟩,⟨(R u18 Z1290 18),Z3015,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z3915,(R u1 Z424 1)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2111 u97 97),Z4020,(R (R Z826 u79 79) u112 112)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u56 Z2653 56),Z4159,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z3327,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),Z3489,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z3922,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),Z4028,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2671,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z128 65),Z1418,Z3613,(R u65 Z128 65)⟩,⟨Z541,(R u44 (R u34 Z1813 34) 44),Z3946,Z541⟩,⟨Z938,(R u48 (R u44 Z2242 44) 48),Z4057,Z938⟩,⟨Z1210,(R Z2778 u62 62),Z1210,Z1210⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z3726,(R u65 Z233 65)⟩,⟨Z620,(R (R Z1901 u97 97) u103 103),(R Z3974 u79 79),Z620⟩,⟨(R u82 Z998 82),Z2511,Z4083,(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2960 u123 123) u125 125),Z1262,Z1262⟩⟩,⟨⟨Z329,(R u126 (R u94 Z1541 94) 126),Z3854,Z329⟩,⟨(R Z665 u79 79),Z2083,Z3998,(R Z665 u79 79)⟩,⟨Z1046,Z2597,Z4131,Z1046⟩,⟨(R u82 Z1322 82),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1393 u95 95) u123 123),Z3500,(R u65 Z31 65)⟩,⟨Z512,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3930,Z512⟩,⟨(R u18 (R Z900 u2 2) 18),(R u44 Z2179 44),Z4034,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1176 u95 95),Z2700,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z172,Z1427,Z3637,Z172⟩,⟨Z548,(R u98 Z1838 98),Z3955,Z548⟩,⟨Z949,(R u46 Z2285 46),Z4062,Z949⟩,⟨Z1216,(R u127 (R u119 Z2850 119) 127),Z1216,Z1216⟩⟩,⟨⟨Z276,(R u94 Z1478 94),Z3765,Z276⟩,⟨Z631,(R u98 Z1932 98),(R Z3979 u79 79),Z631⟩,⟨(R u82 Z1009 82),(R Z2537 u97 97),Z4114,(R u82 Z1009 82)⟩,⟨Z1273,(R (R Z2990 u42 42) u62 62),Z1273,Z1273⟩⟩,⟨⟨Z403,(R u94 Z1547 94),(R Z3897 u79 79),Z403⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z2093,Z4011,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1064,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4147,Z1064⟩,⟨Z1341,(R u126 (R u94 Z3221 94) 126),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1399,Z3521,(R u1 Z100 1)⟩,⟨Z519,(R u39 Z1765 39),Z3935,Z519⟩,⟨(R u82 Z907 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z4042,(R u82 Z907 82)⟩,⟨Z1187,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1187,Z1187⟩⟩,⟨⟨(R Z191 u66 66),Z1433,Z3644,(R Z191 u66 66)⟩,⟨(R Z564 u79 79),(R u39 Z1866 39),(R Z3962 u79 79),(R Z564 u79 79)⟩,⟨Z961,(R (R (R Z2326 u110 110) u111 111) u125 125),Z4069,Z961⟩,⟨Z1239,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),Z1239,Z1239⟩⟩,⟨⟨Z308,(R (R Z1499 u95 95) u125 125),Z3810,Z308⟩,⟨Z637,(R u39 Z1971 39),Z3984,Z637⟩,⟨Z1025,(R u34 (R u18 Z2557 18) 34),Z4119,Z1025⟩,⟨Z1285,(R u126 Z2998 126),Z1285,Z1285⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64) u160 160),Z3907,(R u1 Z420 1)⟩,⟨Z815,Z2103,Z4017,Z815⟩,⟨(R u18 Z1089 18),(R Z2644 u123 123),Z4153,(R u18 Z1089 18)⟩,⟨Z1355,Z3321,Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1406,Z3553,(R u1 Z104 1)⟩,⟨Z529,Z1792,Z3941,Z529⟩,⟨Z922,(R u48 (R u44 Z2229 44) 48),Z4048,Z922⟩,⟨(R u56 Z1197 56),(R Z2751 u125 125),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u1 Z207 1),Z1439,Z3670,(R u1 Z207 1)⟩,⟨(R Z615 u108 108),Z1886,(R Z3966 u79 79),(R Z615 u108 108)⟩,⟨(R u18 Z971 18),(R u48 (R u46 Z2344 46) 48),Z4074,(R u18 Z971 18)⟩,⟨Z1251,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1251,Z1251⟩⟩,⟨⟨(R u39 Z315 39),(R u126 (R u94 Z1536 94) 126),Z3842,(R u39 Z315 39)⟩,⟨Z652,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3988,Z652⟩,⟨Z1038,(R u98 (R u82 Z2583 82) 98),Z4126,Z1038⟩,⟨(R u18 Z1297 18),Z3071,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z3916,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2112 u97 97),Z4023,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,(R u56 Z2654 56),Z4160,Z1129⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z3328,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
