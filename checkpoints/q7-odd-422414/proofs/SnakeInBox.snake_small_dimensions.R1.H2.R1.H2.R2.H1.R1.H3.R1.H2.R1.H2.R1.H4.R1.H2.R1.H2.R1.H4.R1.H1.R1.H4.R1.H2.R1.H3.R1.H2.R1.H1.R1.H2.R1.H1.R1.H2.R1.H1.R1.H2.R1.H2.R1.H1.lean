import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2539080 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443220149) (lf 133606435250403) (lf 12482723864)) (node (lf 12282224791) (lf 4094042145) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 352291) (lf 15906513101) (lf 3244303) (lf 352291)) (node (lf 12684992683) (lf 12617996333166656798742) (lf 3359067) (lf 12684992683))) (node (node (lf 95118293082253) (lf 1515577) (lf 1612345848116297766) (lf 15369207836)) (node (lf 102815008792731) (lf 125358554317000) (lf 8121131123) (lf 14630559834)) (node (lf 88859811120682653817520134) (lf 123709085573325) (lf 3162407) (lf 88859811120682653817520134)) (node (lf 97318524510375) (lf 136903762043093) (lf 3342697) (lf 97318524510375))) (node (node (lf 113811198713999) (lf 33539064487979) (lf 132506789404873) (lf 16107421726)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 16712114361) (lf 15705350250)) (node (lf 11879653543) (lf 8855446076609772716176) (lf 3506487) (lf 11879653543)) (node (lf 132503030849681) (lf 120410617757850) (lf 3408249) (lf 132503030849681))) (node (node (lf 1466519) (lf 102816283967642) (lf 129758144315562) (lf 119858981978166)) (node (lf 1318945) (lf 129207314784459) (lf 1974497) (lf 1318945)) (node (lf 90068884532266470469812234) (lf 7852433491) (lf 3227973) (lf 90068884532266470469812234)) (node (lf 133603213631667) (lf 6376087583) (lf 3539327) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 31339772698647) (lf 827491) (lf 1835032)) (node (lf 31337759301653) (lf 175925887369248) (lf 64329148424243) (lf 15369617486)) (node (lf 1417385) (lf 43435743043599) (lf 3490077) (lf 1417385)) (node (lf 12684992653) (lf 118761685926086) (lf 3244381) (lf 12684992653))) (node (node (lf 17043571204107) (lf 8120639543) (lf 128108608413863) (lf 10603487262)) (node (lf 120409073885339) (lf 47834057990151) (lf 136905641320661) (lf 16107913306)) (node (lf 127005875364007) (lf 132505178595529) (lf 3359023) (lf 127005875364007)) (node (lf 96768768688270) (lf 1117015867454554312) (lf 3457387) (lf 96768768688270))) (node (node (lf 113261375783055) (lf 1414163272303001642) (lf 9150666052578913616040) (lf 13825064995)) (node (lf 10551681742394114621454) (lf 14564270279) (lf 16711884985) (lf 16242221170)) (node (lf 12416589993) (lf 12470404365078758056002) (lf 3440955) (lf 12416589993)) (node (lf 1466419) (lf 6241869853) (lf 3187075) (lf 1466419))) (node (node (lf 1728691) (lf 4094124061) (lf 7315742765) (lf 128655075131446)) (node (lf 18144022437905) (lf 128657491853515) (lf 3195139) (lf 18144022437905)) (node (lf 129205167055019) (lf 16443416787) (lf 3211591) (lf 129205167055019)) (node (lf 3825639475) (lf 15101305049) (lf 9663963152) (lf 3825639475)))) (node (node (node (lf 4765048839) (lf 1396146674501730326) (lf 1876195) (lf 1966104)) (node (lf 32437673631771) (lf 680003) (lf 1666395641519685682) (lf 133054732320846)) (node (lf 1368103) (lf 114912858300615) (lf 3440927) (lf 1368103)) (node (lf 26941189349415) (lf 1777753) (lf 3309923) (lf 26941189349415))) (node (node (lf 25840603750411) (lf 8120639529) (lf 1044962122311188646) (lf 113260301500446)) (node (lf 14698373275) (lf 118211393167559) (lf 1117027413064843444) (lf 15436873830)) (node (lf 126456052433063) (lf 132505178595473) (lf 3522863) (lf 126456052433063)) (node (lf 3288719405) (lf 12765570287955624935450) (lf 3285391) (lf 3288719405))) (node (node (lf 114910844690577) (lf 103916399648939) (lf 1630362445917470794) (lf 16643981347)) (node (lf 88521357615255) (lf 15638143177) (lf 7852630077) (lf 16108011622)) (node (lf 1400875) (lf 133605361361107) (lf 3350935) (lf 1400875)) (node (lf 63225878470707) (lf 123709890977949) (lf 3416479) (lf 63225878470707))) (node (node (lf 1237015) (lf 499765) (lf 130307900154029) (lf 117660227125306)) (node (lf 2214830097) (lf 5167996941) (lf 3293443) (lf 2214830097)) (node (lf 1417261) (lf 16443482325) (lf 3457359) (lf 1417261)) (node (lf 4094074901) (lf 15101272225) (lf 9664503824) (lf 4094074901)))) (node (node (node (lf 5033287691) (lf 101167352135846) (lf 1892455) (lf 102265050841116)) (node (lf 50029859659787) (lf 1679561) (lf 134156727894194) (lf 14362124374)) (node (lf 30239724199943) (lf 114363102478534) (lf 3227941) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 66526426882073) (lf 3424615) (lf 1360113478899417126))) (node (node (lf 43433863667727) (lf 136351858475188) (lf 66527500755017) (lf 10604027934)) (node (lf 121508719763613) (lf 117661570236615) (lf 1693419988130267192) (lf 16644833400)) (node (lf 7046766631) (lf 123709085524113) (lf 3359031) (lf 7046766631)) (node (lf 97318524526737) (lf 120960977617098) (lf 3424627) (lf 97318524526737))) (node (node (lf 1237141) (lf 846779546229620890) (lf 130307900137643) (lf 136351119769646)) (node (lf 87971601793174) (lf 99740291179273090748661770) (lf 208914457788476) (lf 16242311282)) (node (lf 58827831894059) (lf 14698602707) (lf 3473729) (lf 58827831894059)) (node (lf 12550840499) (lf 123709890863261) (lf 3408255) (lf 12550840499))) (node (node (lf 30238650327047) (lf 103916399599773) (lf 16175177937) (lf 136351925076026)) (node (lf 123705863954577) (lf 14027432139) (lf 3482023) (lf 123705863954577)) (node (lf 7315267629) (lf 48934106587159) (lf 3359063) (lf 7315267629)) (node (lf 16443154611) (lf 63229100089443) (lf 10469212184) (lf 16443154611))))) (node (node (node (node (lf 1161964990027087878) (lf 1499191) (lf 128658297356515) (lf 13825064984)) (node (lf 14429708439) (lf 3825606689) (lf 1990771) (lf 119860592590926)) (node (lf 417827) (lf 15906611405) (lf 3375385) (lf 417827)) (node (lf 15906218155) (lf 12617996332616565440534) (lf 3391835) (lf 15906218155))) (node (node (lf 112161729937549) (lf 3825655861) (lf 1612345848116068390) (lf 126454307012636)) (node (lf 120407194837147) (lf 1630279) (lf 7852679253) (lf 15369715802)) (node (lf 100617059377319) (lf 132505178595533) (lf 3162411) (lf 100617059377319)) (node (lf 97318524510351) (lf 123709622509769) (lf 3359083) (lf 97318524510351))) (node (node (lf 113811198828687) (lf 33539064487963) (lf 132506789404841) (lf 133051511095326)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 136905641238713) (lf 1966181)) (node (lf 12416524455) (lf 1728595) (lf 3522871) (lf 12416524455)) (node (lf 132503030833297) (lf 1810525) (lf 3424633) (lf 132503030833297))) (node (node (lf 1728663) (lf 1548349) (lf 129207784521898) (lf 15033876534)) (node (lf 18144022470681) (lf 129207314800843) (lf 16644964576) (lf 18144022470681)) (node (lf 102816082665643) (lf 6241853525) (lf 3260741) (lf 102816082665643)) (node (lf 16308953267) (lf 6376054863) (lf 9663873040) (lf 16308953267)))) (node (node (node (lf 4764852231) (lf 30239992635415) (lf 860261) (lf 1875992)) (node (lf 84628054252200188107210772) (lf 175925618933792) (lf 63228563054643) (lf 126457662455886)) (node (lf 1482921) (lf 12322848423588720623630) (lf 3522845) (lf 1482921)) (node (lf 15906349229) (lf 118761685926038) (lf 3318163) (lf 15906349229))) (node (node (lf 25840603766799) (lf 66524279136281) (lf 127008828350631) (lf 100066161770526)) (node (lf 12550660251) (lf 56630151012359) (lf 136905641320629) (lf 136354072559706)) (node (lf 100067236446375) (lf 114912858284177) (lf 3408175) (lf 100067236446375)) (node (lf 96768768655502) (lf 1794139) (lf 3539307) (lf 96768768655502))) (node (node (lf 114908697059469) (lf 1414163272303001626) (lf 1925227) (lf 1835043)) (node (lf 10551960966121102983190) (lf 15638012103) (lf 136904835801273) (lf 16643981413)) (node (lf 15637815465) (lf 120410953392339) (lf 3473723) (lf 15637815465)) (node (lf 32439284441139) (lf 12839352759550854397980) (lf 3219847) (lf 32439284441139))) (node (node (lf 945853788618670228) (lf 499771) (lf 13429720636300764741676) (lf 16107618358)) (node (lf 2214846489) (lf 1679437) (lf 3227907) (lf 2214846489)) (node (lf 102266259734699) (lf 14832836821) (lf 3162443) (lf 102266259734699)) (node (lf 4094074931) (lf 15101305041) (lf 100065222246416) (lf 4094074931)))) (node (node (node (lf 13423149193) (lf 1396146124410372118) (lf 1908965) (lf 16643981336)) (node (lf 50029859676187) (lf 811075) (lf 1666395090623021106) (lf 136353267253326)) (node (lf 30239724216359) (lf 114912858300559) (lf 3490079) (lf 30239724216359)) (node (lf 26941189349391) (lf 66526426882133) (lf 3342691) (lf 26941189349391))) (node (node (lf 43432789794827) (lf 8120639513) (lf 127558852591782) (lf 117658348077086)) (node (lf 85837127663781805736280084) (lf 127007486189767) (lf 2039929) (lf 15705309290)) (node (lf 1384489) (lf 132506252353741) (lf 3162419) (lf 1384489)) (node (lf 3288719401) (lf 12765570287405265141786) (lf 3482023) (lf 3288719401))) (node (node (lf 7674638247921714299016) (lf 103916399648923) (lf 1630362445917470762) (lf 15033810990)) (node (lf 88521357615247) (lf 1663051) (lf 208914994790492) (lf 136354877866086)) (node (lf 32438747504683) (lf 14698586323) (lf 3375425) (lf 32438747504683)) (node (lf 11289668611578937106466) (lf 121510733455517) (lf 3539325) (lf 11289668611578937106466))) (node (node (lf 30238650343447) (lf 499757) (lf 1067481769849749676) (lf 15033909306)) (node (lf 2214797329) (lf 7315529805) (lf 3326211) (lf 2214797329)) (node (lf 3288703019) (lf 14832803989) (lf 3490127) (lf 3288703019)) (node (lf 7852236853) (lf 15101206689) (lf 126453501706256) (lf 7852236853)))) (node (node (node (lf 2885902347) (lf 101167352135830) (lf 57731273482279) (lf 113260167282716)) (node (lf 50031738740763) (lf 1745097) (lf 134156727763122) (lf 16107880534)) (node (lf 56628540203047) (lf 114363102478478) (lf 3260709) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 66526426865689) (lf 3457383) (lf 1360113478899417102))) (node (node (lf 81605370723237347941498886) (lf 136351858475176) (lf 66527500754985) (lf 15369224222)) (node (lf 121508719730837) (lf 126457663258823) (lf 1693419988130136120) (lf 15435874405)) (node (lf 3825606697) (lf 132505178546321) (lf 3408183) (lf 3825606697)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3539315) (lf 132503030849709))) (node (node (lf 1466517) (lf 103366643826858) (lf 129207851638955) (lf 102266795671606)) (node (lf 87971601793166) (lf 99740291233316286277107722) (lf 3129438) (lf 16644964472)) (node (lf 58827026554891) (lf 16309215443) (lf 3522881) (lf 58827026554891)) (node (lf 133603213615283) (lf 1008927826794610844) (lf 3441023) (lf 133603213615283))) (node (node (lf 47830836371463) (lf 103915929829532) (lf 16175177905) (lf 1835075)) (node (lf 123705863938193) (lf 14832738507) (lf 3514795) (lf 123705863938193)) (node (lf 7315365933) (lf 47834326425623) (lf 3424599) (lf 7315365933)) (node (lf 12685090997) (lf 106993846205060452603936802) (lf 10603446296) (lf 12685090997))))) (node (node (node (node (lf 1006706695) (lf 31339772796967) (lf 133056343867619) (lf 14362001432)) (node (lf 14429905047) (lf 175925887434800) (lf 64329148555347) (lf 15034073166)) (node (lf 811043) (lf 15906480269) (lf 3490073) (lf 811043)) (node (lf 12685025453) (lf 119311441748167) (lf 3490139) (lf 12685025453))) (node (node (lf 112161730035853) (lf 3825655849) (lf 1612345298024710182) (lf 16107405340)) (node (lf 12550643867) (lf 47834058006599) (lf 7852679221) (lf 126458467762266)) (node (lf 127005338443943) (lf 114912858316945) (lf 3244331) (lf 127005338443943)) (node (lf 96218744414351) (lf 136904298930391) (lf 3391851) (lf 96218744414351))) (node (node (lf 95668115996815) (lf 33539064422427) (lf 136904835915945) (lf 136350046027806)) (node (lf 1302559) (lf 7047159881) (lf 16712016089) (lf 1966309)) (node (lf 11342766217) (lf 63228026200147) (lf 3359035) (lf 11342766217)) (node (lf 132503030800529) (lf 6241869909) (lf 3449251) (lf 132503030800529))) (node (node (lf 1466523) (lf 4094124085) (lf 1941613) (lf 12214640694)) (node (lf 18144022470673) (lf 119860593524939) (lf 3162371) (lf 18144022470673)) (node (lf 129204361732267) (lf 14564368595) (lf 3293509) (lf 129204361732267)) (node (lf 16308986035) (lf 6376054815) (lf 85771570872336) (lf 16308986035)))) (node (node (node (lf 2617434119) (lf 1396146674501828646) (lf 893029) (lf 15435874328)) (node (lf 84628054252200188107210760) (lf 581699) (lf 1666395641519816786) (lf 128656685744206)) (node (lf 1482925) (lf 12322848423588720590862) (lf 3359007) (lf 1482925)) (node (lf 15906218125) (lf 118761685827734) (lf 3514795) (lf 15906218125))) (node (node (lf 43432789811215) (lf 8120639541) (lf 127558852821190) (lf 102265185058846)) (node (lf 14698143899) (lf 98530627489893313900199942) (lf 134706483601589) (lf 1835109)) (node (lf 126455515512999) (lf 132506252353743) (lf 3457327) (lf 126455515512999)) (node (lf 96218677297294) (lf 12765570287955625001034) (lf 3244397) (lf 96218677297294))) (node (node (lf 114908697059465) (lf 1414163272302936090) (lf 59930565173291) (lf 15435874339)) (node (lf 10551960966121102983182) (lf 14564335817) (lf 1121530463204868280) (lf 16644874360)) (node (lf 15637881001) (lf 133605092925651) (lf 3506491) (lf 15637881001)) (node (lf 63225610018867) (lf 123709890978005) (lf 3375485) (lf 63225610018867))) (node (node (lf 12147990677) (lf 4094124085) (lf 132507057873101) (lf 136351656640566)) (node (lf 2214846481) (lf 5436448843) (lf 3260675) (lf 2214846481)) (node (lf 128654538801323) (lf 16443449557) (lf 3244363) (lf 128654538801323)) (node (lf 4094107701) (lf 15101304993) (lf 113259361976336) (lf 4094107701)))) (node (node (node (lf 1812062219) (lf 101717107957911) (lf 1941733) (lf 86871887822876)) (node (lf 50031738724379) (lf 696397) (lf 134706483585203) (lf 119861129461846)) (node (lf 56628003282983) (lf 114912858267791) (lf 3522847) (lf 56628003282983)) (node (lf 26941189316623) (lf 66526426882121) (lf 3359079) (lf 26941189316623))) (node (node (lf 25840603750407) (lf 136901614297269) (lf 127008761233574) (lf 119857371365406)) (node (lf 85837127663781805736280076) (lf 127008023060679) (lf 66528306077785) (lf 1966304)) (node (lf 3288670247) (lf 123709085556881) (lf 3277107) (lf 3288670247)) (node (lf 3288719377) (lf 121510733439179) (lf 3359091) (lf 3288719377))) (node (node (lf 7674638256168252850316) (lf 103916399583387) (lf 1630362445917274154) (lf 16107552814)) (node (lf 88521357582479) (lf 58829979639883) (lf 208914994790460) (lf 16108044394)) (node (lf 58827026571307) (lf 16309199059) (lf 3408193) (lf 58827026571307)) (node (lf 11289920815357093109794) (lf 121510733389981) (lf 3359103) (lf 11289920815357093109794))) (node (node (lf 47830836387863) (lf 499741) (lf 1080994217999302828) (lf 126456320278586)) (node (lf 88521357631633) (lf 7315628109) (lf 3350935) (lf 88521357631633)) (node (lf 4094009387) (lf 16443416725) (lf 3162451) (lf 4094009387)) (node (lf 12416622771) (lf 1013430876934635680) (lf 16107307024) (lf 12416622771)))) (node (node (node (lf 5033385995) (lf 101167352037526) (lf 56631493189671) (lf 119857237147676)) (node (lf 50031738707979) (lf 1876169) (lf 133605831098546) (lf 136353804124246)) (node (lf 56628003266567) (lf 114363102445710) (lf 3309861) (lf 56628003266567)) (node (lf 1360113478899384334) (lf 66526426767385) (lf 3539303) (lf 1360113478899384334))) (node (node (lf 96217938927759) (lf 136351858458792) (lf 13282128667113555558440) (lf 126454441230366)) (node (lf 121508719730829) (lf 126458200129735) (lf 1693419987324829752) (lf 15436914790)) (node (lf 3288670217) (lf 132506252353681) (lf 3424567) (lf 3288670217)) (node (lf 97318524493969) (lf 120960977617050) (lf 3252619) (lf 97318524493969))) (node (node (lf 1728661) (lf 103366643826842) (lf 129758144512202) (lf 113261912113206)) (node (lf 87971601760398) (lf 120410416455883) (lf 2040049) (lf 87971601760398)) (node (lf 58827831861259) (lf 16309248211) (lf 3547567) (lf 58827831861259)) (node (lf 16308936883) (lf 6376087639) (lf 3473791) (lf 16308936883))) (node (node (lf 47832447049751) (lf 4094107697) (lf 16175145137) (lf 1966147)) (node (lf 123156108116112) (lf 15906480331) (lf 3547567) (lf 123156108116112)) (node (lf 7315234829) (lf 12617996333166656897094) (lf 3490135) (lf 7315234829)) (node (lf 16443187381) (lf 106994141352965631956762658) (lf 11677319192) (lf 16443187381))))) (node (node (node (node (lf 1543626759) (lf 31339772796951) (lf 133056612303075) (lf 14630469656)) (node (lf 118209782210711) (lf 175925887434784) (lf 64329148555315) (lf 13825253454)) (node (lf 10773348927599370633250) (lf 1695823) (lf 3391773) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 119311441649815) (lf 3539291) (lf 15906250925))) (node (node (lf 1171471) (lf 3825655833) (lf 128108608643239) (lf 136349911810076)) (node (lf 14698127515) (lf 56630687948871) (lf 8121131061) (lf 128657491050586)) (node (lf 127005875314855) (lf 123709085573321) (lf 3309867) (lf 127005875314855)) (node (lf 96768768688294) (lf 136903762043081) (lf 3441003) (lf 96768768688294))) (node (node (lf 113260302041231) (lf 32439015923739) (lf 9150634525732254580904) (lf 12214255651)) (node (lf 17044242358287) (lf 14027399367) (lf 16712016057) (lf 16241279077)) (node (lf 15637749927) (lf 63228026216531) (lf 3391803) (lf 15637749927)) (node (lf 1080961228892078224) (lf 6241869901) (lf 3539321) (lf 1080961228892078224))) (node (node (lf 1728667) (lf 4094124077) (lf 7315742797) (lf 126456051843126)) (node (lf 2214846493) (lf 128656686547147) (lf 3187075) (lf 2214846493)) (node (lf 129205167038635) (lf 14832804051) (lf 3162439) (lf 129205167038635)) (node (lf 1482805) (lf 6375989279) (lf 86871082516496) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 1396146674501828630) (lf 958565) (lf 15704342552)) (node (lf 1269787) (lf 614467) (lf 1666395641519816754) (lf 16107814990)) (node (lf 125356406571176) (lf 12322848423038629232654) (lf 3408159) (lf 125356406571176)) (node (lf 1433647) (lf 118211594469526) (lf 3162467) (lf 1433647))) (node (node (lf 43433863553039) (lf 3825541145) (lf 127558852821158) (lf 10603749406)) (node (lf 120409073901723) (lf 98531217821732469624815622) (lf 1103514964915290292) (lf 1876192)) (node (lf 126456052383911) (lf 123709085573265) (lf 3506479) (lf 126456052383911)) (node (lf 1450033) (lf 12765570287955625000986) (lf 3309933) (lf 1450033))) (node (node (lf 114909770817679) (lf 1414162721943142426) (lf 58830516477995) (lf 1966115)) (node (lf 10551960966121102950414) (lf 15638077641) (lf 7852630109) (lf 128658296356966)) (node (lf 8560118009301034123400) (lf 14430150867) (lf 3522875) (lf 8560118009301034123400)) (node (lf 63225878454323) (lf 123709890977997) (lf 3391869) (lf 63225878454323))) (node (node (lf 116560313417877) (lf 4094124061) (lf 132507057873069) (lf 113262180548666)) (node (lf 2214830105) (lf 7315497035) (lf 3285391) (lf 2214830105)) (node (lf 128655344107691) (lf 14564368533) (lf 3342667) (lf 128655344107691)) (node (lf 7852204085) (lf 123709622460577) (lf 15033565200) (lf 7852204085)))) (node (node (node (lf 2885804043) (lf 101717107859607) (lf 2007269) (lf 100066027552796)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 134156727894226) (lf 15034138710)) (node (lf 56628540153895) (lf 113813078204559) (lf 3178789) (lf 56628540153895)) (node (lf 25841409253391) (lf 48934106505241) (lf 3408231) (lf 25841409253391))) (node (node (lf 43432789794823) (lf 136901614297257) (lf 1908841) (lf 15033679902)) (node (lf 103914654638229) (lf 127008023109831) (lf 1693419988130267224) (lf 16242180210)) (node (lf 3825541159) (lf 132505178579089) (lf 3309875) (lf 3825541159)) (node (lf 3288670225) (lf 121510733373595) (lf 3391859) (lf 3288670225))) (node (node (lf 7674638256168252833928) (lf 102816351084699) (lf 1630361895557480490) (lf 133052584837166)) (node (lf 720663361889681550) (lf 58829979607051) (lf 208914994659388) (lf 136355146301546)) (node (lf 32438747488267) (lf 133605361377491) (lf 3440961) (lf 32438747488267)) (node (lf 102816619602099) (lf 123709890928797) (lf 3383707) (lf 102816619602099))) (node (node (lf 47832447000599) (lf 103916399665309) (lf 16175177961) (lf 16107651130)) (node (lf 123705863954589) (lf 7315496973) (lf 3449251) (lf 123705863954589)) (node (lf 4094042157) (lf 1761367) (lf 3293523) (lf 4094042157)) (node (lf 12685058227) (lf 1859683) (lf 136349106503696) (lf 12685058227)))) (node (node (node (lf 5033517067) (lf 100617260679318) (lf 1612345848116297798) (lf 15033663516)) (node (lf 10671595675) (lf 1745101) (lf 2007157) (lf 15034171482)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 3326245) (lf 88859811084653856798556166)) (node (lf 1360112928808026126) (lf 123709622509781) (lf 3309929) (lf 1360112928808026126))) (node (node (lf 113810124972175) (lf 1531963) (lf 13282196222757233557544) (lf 128653464518686)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 16712114393) (lf 15704342629)) (node (lf 7046832169) (lf 8265082710607389065360) (lf 3473719) (lf 7046832169)) (node (lf 132503030849705) (lf 120960977551514) (lf 3375481) (lf 132503030849705))) (node (node (lf 1269911) (lf 103366643761306) (lf 129758144512170) (lf 117659958689846)) (node (lf 87421510402190) (lf 129206509478091) (lf 2040033) (lf 87421510402190)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 3178821) (lf 90068884478223274941366282)) (node (lf 12550856883) (lf 6376087631) (lf 3506559) (lf 12550856883))) (node (node (lf 47832446984199) (lf 4094107681) (lf 16174948529) (lf 16643981379)) (node (lf 319523) (lf 14832771277) (lf 3383707) (lf 319523)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 3539287) (lf 11879686315)) (node (lf 12685058197) (lf 106994141370980030466244642) (lf 12214255640) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x184236ec3570711 0xb3415046df8466 0xc7c163831a8dc3 0x16562eb85948dc7) (w 0x154c372c5d70a19 0x154a374c0cb0dcf 0x1b9c14446eb8bae 0x1bbe04d80ca8ddb)) (q (w 0x156a378c05f04b9 0x17142e1455b89fa 0x19ca379c5570b87 0x100421646f58136) (w 0x1be62eb85288def 0x136a37dc0610939 0x1bfe27d86fd8bbe 0x1c0e06787018a26))) (q (q (w 0x1c1627f85d509b5 0x175c2df47078b7e 0x15162eb85448e13 0x1094385c4f90b35) (w 0x1c3e0a1821a8e1b 0x14e2294c6eb0a51 0xb8c1dc47098e12 0x1c4e110821a8e23)) (q (w 0xee238ac1470891 0xbe4370471786ae 0xa8238dc31d0e33 0x1272192c3250656) (w 0x1b8c15e432b80ca 0x13f428a471d863e 0x1c7e0b481ac8a2b 0x1822390c11b0331)))) (q (q (q (w 0x78412d47238732 0x1c1e38384ba8e4b 0x972393c2690c49 0x86a394c1e50156) (w 0x2b41de472b80e2 0x1a5c1ee869e8e5b 0x1cc604d80cc8e5f 0x86238dc71b063d)) (q (w 0x1cce0938433029a 0x1cd634f83e10c6d 0x17ba39bc1590335 0x3e406e473981da) (w 0x14ce2e485328e77 0xa1239ec2290419 0x7f4258473f84d6 0xb1c166838c8e83))) (q (q (w 0x1d0e2a28552859b 0x15823a2c3650e31 0xf2c14b85890b7a 0x1586094842e8797) (w 0x17322c4c04301b5 0x16cc2b8474789fe 0x15ce2c685728ae3 0x143227bc4f70a79)) (q (w 0x17442aa450d8e8e 0x1d1e144853d8b9e 0x16023a4c3dd0c69 0x17442a3474b8bae) (w 0x1d3e3a585cc8e9b 0xc623a8c3270541 0xf3c3a84753856e 0x176e2ed84da8ea3))))) (q (q (q (q (w 0x6743aac4f90a59 0xf8c34b45598ab2 0x1a1402186528eaf 0x1d6e19082a08eb3) (w 0x1a0631883e50d01 0x1a041f383e30c65 0x14e62eb85388d03 0x12ea3aec7090421)) (q (w 0x14e42a9475f8de6 0x15023b1c2110ec3 0x17142bd476589f6 0xe043b3c5110af7) (w 0x15e62eb85788ed3 0x13dc288476b8b7e 0x144c3b282128a23 0x14b42d985dc8ecb))) (q (q (w 0x1db60ce852d89b6 0x87a298c4fd0a61 0x17442e7476f8252 0x13ee27d85128ee3) (w 0x144e33182290d71 0x146c0ea84ef0a69 0x146e2af829689df 0x13d608384f50a3d)) (q (w 0x147e12f806504b5 0x12623b9c3e50c6d 0x2bc06f4775882e 0x1de61ac838a8eef) (w 0x14ea3bdc04301bd 0x84c125877d8e9a 0x1e06200845e8eff 0x3623c1c5590511)))) (q (q (q (w 0x1e1e0408785815a 0x12723c4c5d10b05 0x110c219478b8802 0x1da4067478d824a) (w 0x1d263a486328ed3 0x1d241f283e10d29 0x1d2609481ac8d2b 0x136c14486eb0ba9)) (q (w 0x188a375c2750bab 0x1a5a33ac67504d2 0xfe431f47738ee6 0x1e461fc86b28f1f) (w 0x24c34f47938d6e 0x105c24b47958c3e 0x16342ef47978822 0x1e660ef821a8bbf))) (q (q (w 0x1e6e30f83c90d3d 0x1e760c0818b08c1 0xd0614d829f0681 0x8e22d1c5d70b45) (w 0xa2a11cc23b0216 0x1564145423b836a 0x17142dc4559836a 0x1e7e17c82e88b73)) (q (w 0xb9a2dac5d70b69 0xb9e1de83c105f6 0x77c12e45d78086 0x14f629e82868f43) (w 0x1e9613a87a389ae 0xa823d3c11b0ab1 0x16fc25e47a98696 0x11ce20a84728f57)))))) (q (q (q (q (q (w 0x1eb60fa81fb04b9 0x1ebe14387430495 0x1ec634283df0d3d 0x145c3d9c5c909c9) (w 0x56c3dac1070006 0x128432247b782aa 0x16de2e885b68f73 0x18223ddc159033d)) (q (w 0x14a414447bd8466 0x6d413587bf8336 0x139c27280028f83 0x139e250849089cb) (w 0x744124877d0425 0x1c2425e47c38d6e 0x5fc0b747098422 0x89c11486128f8b))) (q (q (w 0x1f263a1824c8f8f 0x2bc1de47cb850e 0x1f3e11585fa8f9b 0x93a3e8c3290541) (w 0x13f42a747d383a2 0x153e08d842489fb 0x1732202c4110809 0x13e429f47d58a8a)) (q (w 0x1cbc171868489f3 0x8a4145453f8eae 0x1a141f386368faf 0x1f6e39a82e30fb3) (w 0xf023eec1690351 0x1d5c34247df815a 0x2c41ac83c08fc3 0x1f9603180d88fc7)))) (q (q (q (w 0x1f9e1438761041d 0x16a23f4c0b10779 0x115c2a585a98b66 0x1adc33981590fa6) (w 0x6040c281a88a97 0x1fae0a081a88b67 0x109410684f90b35 0x166e0e8824a89f3)) (q (w 0x9222d2c5d10b49 0x2ac33947ed89fa 0x15d62e485748fdf 0x1d422b5c5c90ad5) (w 0xb8c1e04751879a 0x1fce0da85f48fe3 0xe6425e47f58caa 0x1fe608882108fef))) (q (q (w 0xe2c158839f0541 0xb2415d47fb871e 0xe323fec38f0716 0xf023ffc3a30562) (w 0x17142cc480186ae 0x17161f880d88b33 0xc7a387c70f0259 0xf3c1df4803856e)) (q (w 0x201e1e782a0900b 0xa82404c3cf0771 0x10c18d480b86d6 0x203e17d83bc901b) (w 0xe32408c0ad01bd 0xe8c15047458e8a 0x42411e4813873e 0x205e409838c902b))))) (q (q (q (q (w 0x12ea40cc3cd100d 0x1df4107481b8732 0xc4618883888efb 0x1d6a40ec12b085d) (w 0x10c18f475b864e 0x2086387821e903f 0x208e34483df0d45 0x1df63e981d10ef9)) (q (w 0x13fe27f85cd09b1 0xa5c00187b30abd 0x1ece0e587b48abf 0x87a412c2010961) (w 0x784130482783c2 0x1a6c1f1868e9053 0x1a6c1ee86a89057 0x100e2088402905b))) (q (q (w 0xe2a417c2c90571 0xdc424b483186ae 0x20d61a883bd1067 0x17aa41bc2e30631) (w 0x13bc08345eb8056 0x203e40783c089df 0x20e61f280750195 0x101241dc1e10939)) (q (w 0x1744287483d8856 0x21062508706907f 0xeb4421c7890bb1 0xb1c219484589b6) (w 0x14440674847859e 0x9d41434511841e 0x1d7e3af82869093 0x1602425c0af04b9)))) (q (q (q (w 0x160a27fc3ad09fe 0x24c1d84581907e 0x80412d458385aa 0xadc1c7483f83f2) (w 0x1fae3f581ac909b 0xb6427985510add 0x78424c456f8006 0x3d405080da909f)) (q (w 0x110c2174851807e 0x177c2be4853824e 0x21561c085df89b6 0x136a42bc7010ddd) (w 0x17442ec48598bb2 0x134c2e7c4db0b9e 0x216e27086548bb3 0x161242ec0850715))) (q (q (w 0x1841c546ff8dfe 0x17762ee84da90bf 0x15f2430c0e101b1 0x1f442a457d8b1a) (w 0x93c27e85e090ab 0x38406d424f89b6 0x150e2ae854290c7 0x219626d820f0bc2)) (q (w 0x2162433c0770456 0x9bc12548698ba2 0x21b62a1821290d7 0xc6215dc2bb0711) (w 0x1f4065486f857a 0x21ce031821a90e3 0x10d243ac2b90859 0x151a38ac42d0e2a))))))) (q (q (q (q (q (q (w 0x21a6126854790d2 0xa5a404c2e11011 0x7e425845658aca 0x10fa43bc497093a) (w 0x21e620f84250272 0x83a2c2c58d0b09 0xb9422e487b80fa 0x151e2a3824a90fb)) (q (w 0xeba379c6f3050d 0xe22421c4db1086 0xb4066487f856e 0x4e0a28012805b) (w 0x1d02257c417095d 0x105c2584741882e 0x112620984488963 0x111a23ac41508e9))) (q (q (w 0xdc441244478826 0x57e080815e904b 0xaba21ec40b0879 0xa3c16d42af851a) (w 0xb6614782d885b7 0x10fa0b0c10102c1 0x40c0ea443f8816 0x74e08181d283ab)) (q (w 0xd22235c40d08d5 0x3fc09043498522 0x47e07f811e8243 0xff2156c28d0559) (w 0x4141fd43fd820a 0xffe08283fe87f7 0x1bba3acc7590ee5 0xa3c2b746ef87c2)))) (q (q (q (w 0x15be08087b6851f 0xa278c4f10005 0x13a400144f389e6 0x13ae275800289d3) (w 0x41a001c4ed0005 0x146408344ed8a2e 0x41e28e81068a2f 0x136a14bc563052d)) (q (w 0x174428344db8bc2 0x14162c685048a0f 0x142a284c58d0a11 0x17242c7450b8aba) (w 0x14762e485668a33 0x148a290c5c90a41 0x172c27445238b92 0x13ae2de84ea89d3))) (q (q (w 0xa28bc5bd0a2d 0x16c414b40038b62 0x15762c58576852f 0x1592278c58b09e1) (w 0x154427945638b16 0xff614983fc89e7 0xffa1fdc29307f5 0x10241fe43ff8526)) (q (w 0xfee20483fa87fb 0x101a1ffc40907fd 0x105c41244078822 0x15963ab87588aa3) (w 0x21522b3c3e510e1 0x31c187457787ca 0x15ec2b883b30706 0x21642ed85dd0f12))))) (q (q (q (q (w 0x163604a886a8b17 0x21122c7c269050d 0x18c41045b185aa 0x9740c0816c8b7b) (w 0x172e03385c984c2 0x3322e8c7050aa5 0x13c429b45818b02 0x12ec3b5837e8bc3)) (q (w 0x1d661b388328eaf 0x1dae24c83690939 0x13d23dbc2e90631 0x1d3c1d8482584e6) (w 0x9bc1e4809509b2 0x160e1e485828e9f 0x164a419c5d10515 0xd0c24d484589e6))) (q (q (w 0x1c0638080ca90ab 0x1c4a126c7d50499 0xd6c1c747138392 0x165e3b885968fab) (w 0x1d5a435c55b050d 0x1744143475780ee 0x9d43a384d690e3 0x11d23a3c4a10792)) (q (w 0x220e23188818306 0x1d5a395c1c90e55 0x21141fd47578456 0x221e02f838a910b) (w 0x1752444c2ef051d 0x1a42de488b84d6 0x2236151838e8b7b 0xe22447c29f0751)))) (q (q (q (w 0x11aa448c38d00c6 0x110421645ad8b5a 0x21da449c401056a 0x100422e48958802) (w 0x226610381d2912f 0x123244dc7e50779 0xb8422e489d8692 0x29c1de489f88da)) (q (w 0x228e27a85a09143 0x229621a82cb085d 0x223a453c2010961 0x794130488f8532) (w 0x22ae2a9828a9153 0xdf2456c067077d 0x1a42e548af854e 0x22c615a88908b97))) (q (q (w 0xa82459c1e10431 0x22021eac3d507a6 0x220622e84630606 0x57e28b852502bd) (w 0xa8245ac46d08b9 0x1b8245bc3a70742 0xee2370c36b05fe 0x9ac14348b9915a)) (q (w 0x22f613582889177 0x123243cc59f10f1 0x87a45fc5db0b72 0x230e04288c183be) (w 0x177e2ef8347115d 0x32a457c35d0939 0xbf41dc48c580e6 0xbfc15048c78606)))))) (q (q (q (q (q (w 0x23260f0825c85ff 0x125c465c0690931 0xfc07a80da919b 0x234615b842c919f) (w 0x1c42469c03f01b5 0xb7445c48d586ca 0x236616f82a091af 0xb6246dc18302d5)) (q (w 0xb6600e851b0ad6 0x123a2b5c3d5077d 0xe3246ec4a5039a 0x237e43f82b700c6) (w 0x2352448c2b11121 0xacc18c48d586d6 0x22d616f88b491c3 0x22b617188ad0e21))) (q (q (w 0x1082471c4a109ad 0x33a08bc43b022e 0xbec405443b80fa 0x239e21b843291cb) (w 0x2172474c0270635 0x2c41e0485d86b6 0xe1418c48eb86ba 0x23be16f831891db)) (q (w 0xe2a191c3230fa1 0xba43a947d186b6 0x23ce03e86ee91e3 0x74a47ac2b10f6d) (w 0x54422b48f78a6a 0x23ee1a983bc91f3 0x228247ec1d10fcd 0x18c43f48a186ba)))) (q (q (q (w 0x19c02f884c91ff 0x10b416887149203 0xc0618082a09207 0x194a482c34706fd) (w 0x12843af490790b6 0x242e0f2825c9213 0x862486c08101b1 0x1cc288490f8392)) (q (w 0x16062c085828a23 0x160e258810d08e9 0x19aa488c4dd0cd5 0x2456331891389c2) (w 0xefc1e083ed0fc9 0x19b41cc85fe922f 0x246e119866c9233 0x98248ec9110cd9))) (q (q (w 0x1004231491f82d2 0x8b413882869243 0xa1c0f784d69247 0x6cc276492584e2) (w 0x1f2445e49278362 0x13c245ec26b0f93 0xf5c15049298132 0x6cc08343d787b2)) (q (w 0x7dc130492b8362 0xd9424b492d84be 0x1384331492f86da 0x24ce03a85fe9263) (w 0x97a49ac1c10351 0x1004497493782d2 0x1fac09781ac9273 0x24f6241883c9277))))) (q (q (q (q (w 0x201a49fc89f1101 0x1f140d6480786d6 0x1d43b447c58356 0x25060e081aa8ed3) (w 0xc724a1c125085d 0xbf417249458086 0x2526231894788be 0x1b603680a50181)) (q (w 0x220a4a5c147025d 0x69a441c8970802 0x624011494d824a 0xa82011c0bf0182) (w 0x23a406441898566 0x1f64125854d09f6 0x135c0a8824c8193 0x936201849f08c2))) (q (q (w 0x74435b849d0936 0xf0c370826f0192 0x1abc16e88c71172 0x24041c58065011e) (w 0x1dcc3ec835900be 0x19cc053861f0c6e 0x6b2064c7350162 0x13e40a886530222)) (q (w 0x1e4c3be854b03a2 0x8ac16983170d6e 0x1ae445c86b30936 0x22dc1b588d506da) (w 0x1cc07180c90542 0x18dc30f86730c12 0x194058808f0d5e 0x2404358838b014e)))) (q (q (q (w 0x17c1c782b10546 0x1dcc3ec873506b2 0x98c14440c98cc6 0xeee02f83ba89f3) (w 0xa843bec36b0779 0x253e042877291d3 0xeee37083bb0e69 0x17c1e049518632)) (q (w 0x74424749538716 0x1cd41ac877292ab 0x20dc370838892af 0x44438446e18e22) (w 0x1c262168435086e 0x1c2420380610935 0xe8430486b90456 0xe4403886e106da))) (q (q (w 0xadc43f894f0cc6 0x1dcc42686af0e6a 0x4443ae47098fb2 0x1ae4219822b0976) (w 0x127c15088b705a2 0x1c4400849b05ba 0x24044a786630722 0x21fc384860900c2)) (q (w 0x21343578735056e 0x1d4a3aec7d90ee6 0xb4415082dd0776 0x1c243ae8407085a) (w 0xadc426887f0dc2 0x1cd43ec87730d5e 0xe244a8838e8777 0x1c2635787d90ee6)))))))) (q (q (q (q (q (q (q (w 0x46c0a881a70ca5 0x150c2d1821108ae 0x52c25e85c70b7e 0x10dc1688447028e) (w 0x111e35c83910d62 0x83c0e887e90ce5 0x22dc35c822b00e2 0x18241c7894f0cc6)) (q (w 0x1cd43ec870905ba 0x1dcc1c4836b0d5e 0x16fc25084ba897b 0xe443a9c5390b47) (w 0x22dc35c822b097a 0x18241c7894f0cc6 0x1adc1c4870905ba 0x1abc3b987d90e6a))) (q (q (w 0x11cc24086b4897b 0x97413081810346 0x46c0e886530ce6 0x1843a98211041e) (w 0x12f438d871900be 0x1ac435b8793088e 0xe4437086b30776 0x1ae411582d300e2)) (q (w 0xe3c4a78663116e 0x1f6438482dd0c12 0x1abc3b983890e6a 0x1b841c784030df6) (w 0x1cd43ec87730d5e 0x9bc12644478776 0x194339849d0936 0xf0c1ea861f0162)))) (q (q (q (w 0x203c46383b9011e 0xac41dd86af05ba 0x1cd43b987d9088e 0x23544438800849b) (w 0x93415087350fb6 0x1dcc3ec84470562 0x217c3b544bd8d5e 0x12f420186e1925e)) (q (w 0xeec357824d0542 0x1dcc3ec84470562 0x1943be838a849b 0x24ec32944bd80c2) (w 0x1acc33980910a96 0x198c31b86b10f26 0x6bc27c454b84c2 0x1f4a27cc1ab04ba))) (q (q (w 0x194c27c86730122 0x166421281110236 0x16ac2d3855b09fa 0xc5c2a5815108ae) (w 0x38c1e0866305a6 0xe2c30f805f129e 0x1adc151836b07a6 0x9343c986b30c6e)) (q (w 0x12f430483bb0d62 0x1dcc39a87d9088e 0x10942ca85a286d7 0x86c10f82210222) (w 0x22dc2a5c6b909f3 0x17c064838b0722 0x1abc25e836b077a 0xa7c35b82a30e6a))))) (q (q (q (q (w 0xeec358824d0f26 0x187a1b5c773088e 0xf0c1e984d704de 0x168e26e86b4897b) (w 0xdac3ed88d512a5 0xdae3ec87730e6a 0x169e16e893f0e21 0xa8c27c84dd0d71)) (q (w 0x10142d387930d6e 0x1941dd86b1049a 0x17c1c583910192 0xdac15082dd0782) (w 0x1f6435784470562 0x32635a87730e6a 0x1ae2126c0730c11 0x644229436b8942))) (q (q (w 0x3264ab80c88777 0x111e15083290d69 0xb2427cc80f11d1 0x2b42d3c38f0716) (w 0x15943d8808306b2 0x1abc064818f0086 0x16ae04188108acb 0x1f2237dc7b10fc2)) (q (w 0x6b40d7815104d2 0x1bea384c0e10356 0x1f9a37dc0c90aca 0x7dc13d4719844e) (w 0x3f40e086b48e6b 0x18c1de80b90ea7 0x14e410881110356 0xa1c0e4855304ba)))) (q (q (q (w 0x1c407082270e32 0x19cc05780df0c12 0x245238cc0c90aca 0x2bc06f87190102) (w 0x1c6606486730aca 0x37a3aec0830191 0x1cbc3aec75d0fde 0x1c6606485650e32)) (q (w 0x1d7606485650eb9 0x1dce06f806104b9 0x98c3ae872f015e 0x19cc2b280c90e32) (w 0x1d763b1828a8e33 0x1c6406487ef01b5 0xd9c17f47198aca 0xb1e16383c1077e))) (q (q (w 0xc74028847f0681 0x126c13787c280a3 0xef41ea83710c3e 0xa6c02881a902a2) (w 0x18c03080710d5e 0x204331805f01b6 0x20c29f87c50222 0x159437d8719047e)) (q (w 0x4240b740518192 0x5be3e2893b025e 0x1abc18e8051088d 0x1462b286fb05ba) (w 0x1cb426e836b0979 0x14ec3b886b50192 0x20d435b81d10426 0x144159842b0542)))))) (q (q (q (q (q (w 0xb743e2811102de 0x20c03886af0a7e 0x17c040866300c6 0x32437d8719047e) (w 0x17c03183c10aca 0x1462b280c91022 0x37c201835b0655 0x1594028872f0192)) (q (w 0xa8c1c8854a85ff 0x86c1c7838b0992 0x1adc1fc806500ce 0x2404358816f05fe) (w 0x32406f8719047e 0x1bec028872f0d66 0x1e7c18e42ff8aca 0x1d4a1a0c81f0657))) (q (q (w 0x6a406e80df013e 0xc721b5c5650192 0xcc435a44478e8a 0x37c04f80dd01fa) (w 0x11fe37d85650192 0x94009805301f9 0xac423f831b05be 0x19c0d08165071e)) (q (w 0x37406f836b013e 0x1bec028872f05fe 0x187a009c0c90aca 0x23c009809f0e12) (w 0x159406480df01ba 0x14439780830e32 0x16ac06440138192 0x20c3c240258f62)))) (q (q (q (w 0x14e1ac87fc80a3 0x1ed217fc3570939 0x2b4064417582ea 0x4a410e436b8f62) (w 0x10c04080de88ff 0x1326113875c897b 0x324041890101b1 0x4aa29dc72f0f62)) (q (w 0x152e2168435028e 0x1c0e8884507fd 0x834212815902ae 0x16540cc819d0422) (w 0xa2c2a986f90a72 0x56435945658236 0x46c10f86628b2b 0x154c37c819d0222))) (q (q (w 0x6d407882690512 0x27c03285ef0c3e 0x364013803f0fde 0x14ec358808301ba) (w 0x194c39787b10192 0x3cc2b2453b8026 0x17ba2b2c227036a 0x6d435a86fb8662)) (q (w 0x2b448680c88e13 0x19ca38cc53b0192 0xf0413082e30b2a 0x154c37c819b02a2) (w 0x182411380f30516 0x14ec06c806100c6 0x6d401387190cc6 0x194c064803f0bde))))) (q (q (q (q (w 0xd4c15045958026 0xefc1e082b30606 0x1acc171883708c2 0x1c66357815102b2) (w 0x2b4064859501b5 0x36229dc53b0192 0x1f841b585958106 0x11721b5c0c90a76)) (q (w 0x10ca29dc46311b6 0xadc21a474585a2 0x56413487ca8ea7 0x32404780af0ce6) (w 0xc7c163831a8ebb 0x1d8e15a82a0858f 0x11823bec2b70a95 0x4543da447988f2))) (q (q (w 0x165c26b4115823a 0x126c1fb849f084a 0x2241064597893a 0x142427b86090166) (w 0x16343bf854d0a92 0x9bc2cb86b703a2 0xa8c04780e10792 0xdac06480d1071e)) (q (w 0x4c329811b0d3e 0x2084358861f0cc6 0xdac06480d10026 0x1fbc04f806500ce) (w 0x22606480ad1202 0x22604480df0191 0x1242059c52309d9 0x14c40cc45098b6e)))) (q (q (q (w 0x15360e8820c8a93 0x104420988d10d79 0x165e00986528b1b 0xadc40184471099) (w 0xd941c2871a888f 0x14a629481988ca7 0x1ed23bfc2270c11 0x2223c2c2930812)) (q (w 0xe32044c0c90106 0x923c9c2d10596 0x35402940258112 0x1ec4012836b0192) (w 0x1e7e0c584748113 0xe3c1c582b509f1 0x354069835909f3 0x943d880890d5e))) (q (q (w 0xea2044c0c906d6 0x1efa3c9c793098a 0x101a3d8c15104c6 0x6d42cb47c386b6) (w 0x3843bf87a68f93 0x17bc2cb836b004e 0x3240128089007e 0xe3c18b853a8eff)) (q (w 0x77c0f18069080a 0x1ac43bf89151042 0x2241b580d50026 0x1e4a3e5c0250192) (w 0x213446f843306ca 0x32406a87cb056e 0xd96012808906d6 0xadc42687c30869))))))) (q (q (q (q (q (q (w 0x19cc0ac87c08f27 0x1dfc48a882103be 0xd9435987930d62 0x38400985970bde) (w 0xfc1b580d5004e 0xd9606480250112 0xb3614c82cd11e9 0x9401f87c90bdd)) (q (w 0x9723bfc0890192 0x19cc3c9c2610f62 0x152c1fb849303a2 0x34c07080130406) (w 0x1adc0348343056e 0x354044884d06b6 0x14ac2db836b0192 0xd94088877f033a))) (q (q (w 0x14ae01280270b2e 0x198c10d82210ab1 0x38442680690a56 0x3541b28111004e) (w 0xfc2f7859706d6 0x14ae06480250112 0x10941fc853b0d65 0x10140ef86b10222)) (q (w 0xc5c15181e30d6e 0x4c44108069071e 0x3541b280130a56 0x94044836b0192) (w 0x14c43e4819c8027 0x165c2f780130b3a 0xd94088803f004e 0x4e06480250112)))) (q (q (q (w 0x96056806301bd 0x874044c0610431 0x32403080de81ab 0xd9608d86b08263) (w 0xf5407e44c98992 0x1f841b583290662 0x1abc35a80130e5e 0x6d415984c88653)) (q (w 0x38407e85ef07aa 0x4c39787e106d6 0x132630486af0b2e 0xdc4484849b0d6d) (w 0x3d430f83db04ea 0xef4194831d0992 0x384304839900c6 0x37c03886b906d6))) (q (q (w 0xb1c09882dd0192 0x144c331872f0d5e 0x1ad400987e109ba 0x4c606480df0102) (w 0xca417187190805 0x22841e084970ce6 0x128435b835d1152 0x66c25d8151093e)) (q (w 0x154c2ab86f90b86 0x3f411983990516 0x1cbc1b580e10c12 0x6d401384dd0d72) (w 0x324098803f0bde 0x165c00987e10d6a 0x14fc23c831a8263 0xca600987e10d6a))))) (q (q (q (q (w 0xdac07087bd0eb9 0x1cbc051861f0b2e 0x22f223cc0c90026 0xca418d81510e12) (w 0x19cc23c86b30a7e 0x4c404780d3015e 0xdac07080c90d72 0x1f8426e872f0b2e)) (q (w 0x126a064c6b50026 0x32434b40d380c6 0x4440cc40138026 0x72c13682488193) (w 0x4c270882c8263 0x9b615987448397 0x123a194c4e10025 0xbf4231436b87f2))) (q (q (w 0xe42f3447988be 0xac2f644c9805e 0xc32264c4c90c62 0xe4381430d854e) (w 0xd961b286628a57 0x187a29fc07d06fd 0xb84402455984ea 0x167605080d88b2f)) (q (w 0x19dc32080910c49 0x1c26237845e8bdb 0x11e422f879f04bd 0x1cbe3f684da8e33) (w 0x2bc130474584d6 0x1dfe31d810e8ebb 0x1e7e24c876b0e81 0x4b606e80430259)))) (q (q (q (w 0x10d23d8c8a50571 0x100421747c18802 0x1f260fd825a8f87 0x69a3e5c0670935) (w 0x10d23e9c1490286 0x19410f47d98546 0x58c2d9825e8fb7 0x1f260fa87c88fc3)) (q (w 0x1f9e27a859307f9 0x16523f6c09f0b29 0x175c2d545958156 0x16ae0b480af06b2) (w 0x132e46f84cb11a1 0x97a1a7c34f0541 0x16d424845d7815e 0x200602480de8923))) (q (q (w 0x199a348c4a10d21 0x5a44a4480387f2 0x20460b48462900b 0x21d240fc49f10a9) (w 0x20b6208829d0826 0x972422c7e505cd 0x215605883c100d2 0xa823e5c7cb1215)) (q (w 0x1c2219ac3350672 0xa7c19f433982ca 0x21d60f48898867f 0xb5437e85730615) (w 0x9c0d4489987be 0x231e11385fa917b 0xa8246dc2d50761 0x2a41de48e98676)))))) (q (q (q (q (q (w 0xb4416486f691eb 0x24fe092853a925f 0x127425581e50efe 0x19024a4c401092e) (w 0x18ec25482a1116a 0xacc20088cb0802 0x253e222842e9197 0x225c23889490efe)) (q (w 0x12a425582a105be 0x100431d88cb092e 0xe5416c44718566 0xdf41d683af0726) (w 0x134c2e685790e96 0x1a5406186150792 0x18bc1ae80670c6a 0x8041a186330c72))) (q (q (w 0x174466849f0962 0x1194181830510ee 0xa7c17582df112e 0xc1c200844b0c76) (w 0x24fc21742d98c8a 0x60c0f2877f0886 0x100444b84631106 0xdf62708636860b)) (q (w 0x6340c580c30c29 0x30e23284750e9e 0x5940c6c4491039 0x52c0d543938212) (w 0x1dfc0b58125085e 0xdf406187810726 0x7940f180650c5a 0x1a5418282d3062e)))) (q (q (q (w 0x1c4425683750c6a 0x1d643b58355092e 0xacc23882d90542 0xa8c200863b056e) (w 0x16fc3e784b88187 0x30c31883df0e0a 0x19142008497093e 0xb6427c863485b3)) (q (w 0x10bc45284370572 0x18ec3bf816b024a 0x21da16cc0c30802 0xae427c82e5053e) (w 0x4240b2881d0596 0x194030862b05b2 0x18ec03481dd03c6 0xb2e0f280c30802))) (q (q (w 0xae414c835d10f9 0x1164165849d06b6 0xb92165c0c30802 0x18ec14d887706ba) (w 0x100416584790186 0x18427c82b885b3 0x1dac061835100ca 0xb2c23c82d90542)) (q (w 0x11e417284010c76 0xb2e06184010596 0xd3424b84ad0609 0xb66200829f0ed6) (w 0x21da182c79f0435 0x100431d835b05b2 0xb2e06182b90596 0x17ec16cc3990ead))))) (q (q (q (q (w 0x1d5c10d862a86a3 0x1a403185fb0732 0x127c43b87410686 0xad43198681119a) (w 0x18ec32282cb0536 0x1902061c0c30802 0xb92061c0c309ba 0x110415042cb853e)) (q (w 0x12ac466435588da 0xe5610d854a86eb 0xd6c319869506a1 0x18c10d862b06ba) (w 0x7e40fe88770686 0x2334322849f095a 0x7e6200863b06ea 0x125425884c30729))) (q (q (w 0x7e43bf816506d2 0x10d403186f7028e 0x1a424c84010186 0x78c2a543518802) (w 0xda41a8849c86d3 0x51c0fc877f02ca 0x30c37b8401086a 0x1bdc23b864083f3)) (q (w 0x10040fc845f0186 0x7e6171831a8187 0xd461fc870d0bb9 0xda633c83990c01) (w 0x1ae21bac2cf0891 0x1f6c48643958e46 0xe5434b43ad8102 0xcb419e84c8872b)))) (q (q (q (w 0x11b603b85fa867b 0x11c60a581470355 0x11de14c82e90dc5 0x18da24ac0e31189) (w 0xe432e44a98e72 0x1326499865e8987 0x72a269c3a3100d 0x2b448b457986ee)) (q (w 0x1b613b806c8c5f 0x241229fc3e50a7d 0xf9c01643dd87ba 0x1a561f08730805b) (w 0x1e1221dc3e50875 0x10541aa470d820a 0x10563cb887686ab 0x21122efc3df0bbd))) (q (q (w 0x3fc08a4711815a 0x1c8e1f28768822b 0x22422c5c3e70b15 0x7943e543a7874e) (w 0x16c61ef85b08e63 0xea1a0c0430681 0xba201dc4eb0a02 0x12c424c42e9876e)) (q (w 0xfe421043b78ed6 0x1ce617182c68a03 0x6aa3a7c4291295 0x86a3abc0270222) (w 0x27c486475983ee 0x2040f1821e8ed3 0xd0423b82bc8eff 0x10bc45284488683))))))))) (q (q (q (q (q (q (q (q (w 0x1f2e26f823c8f0b 0x11d23edc03d0e75 0x43a403c45f08f2 0x1ec421a481d8d9a) (w 0x211616a84568f63 0x69a43bc1690a3d 0xbf4239489182ca 0x232e0f0879e918b)) (q (w 0x17ea482c3470919 0xf6440949178732 0x1b3425086c887b3 0x24fe208810e9267) (w 0x1b624a4c1d7021d 0xf2435549518942 0x128433649538c4e 0x197e48c865e92af))) (q (q (w 0xefa48cc357092d 0x17c13049598152 0x25763e4823c92b7 0xe2c1c782c91015) (w 0x4a402f821e8593 0x257e1cc83dc9017 0x2586403818708bd 0x86a4b1c2d30781)) (q (w 0x4a410c4965810a 0x173e2e788e292cf 0x207e1d7881f09ad 0x30e32180c30c7d) (w 0x24fa4b4c1d1041d 0x18423e4c7c90fa6 0x25b6009896b89c2 0xe261c483b50631)))) (q (q (q (w 0x18124b7c3eb0025 0x18c2302c07d00e6 0x13224b8c3df07c2 0x1cc30644c98c0a) (w 0x25ce357810e8c0b 0x136a35ec6bd021d 0x46c36945498a92 0xd5c2d349758cda)) (q (w 0x25de03e82108b4f 0x213a3b2c07d0ec9 0x18224bcc8cb0982 0x3ac143497b81d6) (w 0x11ec4b0497d844e 0x34c10d447b88be 0x184069497f83c6 0x1834075863c81a7))) (q (q (w 0x20ce11488329303 0x217a4c1c1e10935 0x43440a485f80d2 0x11ae2d7846a902b) (w 0x147a2d7c2711049 0x5a422f88070316 0x2096031883a900f 0x6640ce801702c1)) (q (w 0x128425387e6930b 0x1f9e2218942894f 0x261e05281d904b9 0x18ca08fc00d023d) (w 0x22423f46338992 0x4a43c2814d0113 0xd743f449898ac2 0x263601e80da9317))))) (q (q (q (q (w 0x243a229c5a908a5 0x1a5a487c1290442 0x23024c7c69b09c2 0x25724c8c1290102) (w 0x77c13047d38fa6 0x264e04b84e492bb 0x16b24a7c125129d 0x1e2440f45178a2e)) (q (w 0x9c0d545ad8ee2 0x26561e788d6903f 0x13b24cbc07909c9 0xb0c21f49998a42) (w 0x1cba4cdc421084a 0x14641fd472f82b2 0xd401884f0933b 0x26860b28460933f))) (q (q (w 0x61e0bf818708c1 0x92219bc33711d1 0x8402a48e982b2 0x15609480888043) (w 0x115a044c3f90925 0x268e1fc88590b4a 0x13d44cdc5a11335 0x7dc0fd8218934b)) (q (w 0x8660f188ae83ef 0x9ea0eac5e103a9 0x178612e82610302 0xa2a0eac10303a9) (w 0x186a0dbc225036e 0xa9c2a7461b84ea 0x6e60dc81a8915f 0x130c31549a782c6)))) (q (q (q (w 0x1f1c48d85fe8987 0xddc264846c9237 0x26a601c80ce88db 0x48c0d549ab80ea) (w 0x236422e49ad837a 0x1db608d876c91b3 0x1efe0da802f0f7d 0x1aa24d7c2750c49)) (q (w 0x1a524d8c6250126 0x222c43484fb0326 0x26ce04d826b0dfa 0x26d6207840b096d) (w 0xa2c08882210439 0x8a443849b7833a 0x824dcc6450c56 0x7442a340218386))) (q (q (w 0x5e00b84f08387 0x26ee32e82290d25 0x26f60e883470925 0xeca04ec09d09e1) (w 0x43a16bc09905ae 0x46c280417f82fe 0x19e40ac86d6937f 0x19dc0ac86d49383)) (q (w 0x396072861e9387 0x1b424e2c6c5021d 0xb8c29d49c7854e 0x272e481838c9393) (w 0x272a4e6c8410db1 0x23fa4e5c2b70b1a 0x106415b858d1206 0x240e20c89ca91ff)))))) (q (q (q (q (q (w 0x1eaa4e5c9cd0db5 0x25441b547ab8e0a 0x1221b5c6d90daa 0x21c06c80dd1202) (w 0xba617d82e8939b 0x11b24c3c277130d 0xf8c186446d8406 0xb5e1f082d6861b)) (q (w 0x1d62378c0610de1 0x414253475983f6 0x145e2068516894f 0x1eca1f1c3e31355) (w 0xf9c29547b38206 0x125e20084968a57 0x129a46dc3df11b5 0xa6c19f44a7881e))) (q (q (w 0x1b6c1b586d0867f 0x1a6c4a8881a86d7 0x19c24d5c6110db6 0x1e6c2e7467186d2) (w 0x18924e7c6b90d6e 0x23da4e8c64101c6 0x39431b40038006 0x274430840e58bde)) (q (w 0x38e071861e91ef 0x92247fc8ff1205 0x77c4b2490382a2 0x274e0b1810e93a3) (w 0x18424eac1e312c9 0x2143bc49d780ea 0x78438788268ef3 0x276607a890c8e1f)))) (q (q (q (w 0x276e0ef80851041 0xef24eec069043d 0x14a414449df8b7a 0x27860b4895c8a53) (w 0x5e0838007002d 0x124a11dc5d10475 0x2222e8c103020a 0x48c0d34089868e)) (q (w 0x1a443949e3837e 0x2796191831890e7 0x127603280670939 0xc7249ac0411269) (w 0x72447449e78662 0x4442a9821f0a8a 0x14a60ac85290512 0x25c431a83e70d05))) (q (q (w 0x4c270882a8a8b 0x9a6134852892e3 0x263c1f283290c81 0x263c1f286408a53) (w 0x1cce0f0873287cb 0x27a600986c51025 0x18ee31d83e70d11 0xf9e32083e70d1d)) (q (w 0x1aa2344c0eb0c05 0x1a3a1f0c64107c2 0x23a21efc6a907be 0x137c20a49eb84d6) (w 0xe1c3ad831893db 0x1d024f7c013073e 0xfcc00949f1873e 0x1b5c134862693e7))))) (q (q (q (q (w 0xd3c3fd42698cf2 0xc441dc434f8ffe 0xb74362834e8623 0x1fec1f488b88ff7) (w 0x2141ac87790ffa 0x1fee1f083e50026 0x23ea3ffc6c50541 0xbf445c48fb815a)) (q (w 0x2b425e89de85fb 0xfb43c349df8ff6 0x4c4ef87fb13eb 0x14a4fbc82b13bf) (w 0x1fec4ef89f7010e 0x20824fbc1cb13bf 0x21c25e85c510be 0xfc4091812c93f3))) (q (q (w 0x1941c58821043e 0x21c00989f900ce 0x9a61348658825b 0xf7c4fb812d0ff5) (w 0x4b600984e113be 0x17f2029c08500a5 0x1be42e1819d0fee 0xa2c21b85530aae)) (q (w 0x88421682690222 0xc5c2e58407043e 0xd740348873004e 0x3dc07c87f505c6) (w 0x22e439680df01c2 0x2040568787097a 0x14a400984df131e 0x9a600984e1025a)))) (q (q (q (w 0x14a413489f50025 0x4c270882b0396 0x9a604287d48397 0x138438a45fd880e) (w 0xe8c40988ef0bfa 0x163415b88df074a 0x72c09684190026 0x17f61ac87e8874b)) (q (w 0x1de237cc3a507cd 0x2b404380130b8a 0xf7c37c81cb0e2b 0x19c06c43a5874a) (w 0x4c27083a48df3 0x15144098778874b 0xcb419986810c76 0xf9c199c3a50026))) (q (q (w 0x204c1a5887e8a8b 0x4c1d283210eb6 0x18ee09684190b1a 0x151431d833307c1) (w 0x151419983e48a8b 0xeb22a2c7150667 0xfbc19a89cd0252 0xccc1d28013073e)) (q (w 0xcca1d6c823025a 0xfcc1d243ef8df2 0x15141d6838b07de 0xeb60098333010e) (w 0xc842c682b7102d 0x10640098087075a 0x72c19983a5025a 0x4b629e84d4810f))))))) (q (q (q (q (q (q (w 0x20242df83430921 0x4c1c888130976 0x16d41a184e68397 0xa1c03885530716) (w 0x72c1fa80e111fa 0x128400981d104d6 0x13841f341cb8452 0xb7440943338026)) (q (w 0xeb600986c5074b 0xeb41dcc8ed0771 0xef21d6c3330652 0xeb41ac83e7910e) (w 0x1b143ad43ad8a52 0xcb44f483110696 0x4c19983ad0642 0xeb419683e48623))) (q (q (w 0xc4618883330026 0xc441a5c32907c1 0xeb616f88128623 0x1e0a1f0c46d0c65) (w 0x189c32c827512ea 0xac43ff43e5810e 0xf3c27083e90712 0xc441998013079a)) (q (w 0x4c1f583108667 0xc461a585290666 0x3844a889af0ebd 0xcce009831101ee) (w 0xf7a1a5c0f10bc5 0xf7e009838989c2 0xc4400983f100a1 0x246a1c4c0130712)))) (q (q (q (w 0x16ac13043e9810e 0x153405681c90cee 0x1efc09c86550e7a 0x22741fc844d087a) (w 0x146c2b185750b3e 0x238c25c812d05ea 0x1b0c36a85f512a2 0xc4436c868f0cfa)) (q (w 0x1dc42e183ab06ee 0x15542ab85390b6a 0x4e642482750aa6 0x4e21bbc1cd0e79) (w 0x384199839b073a 0x4e6009831101f2 0x1842096c4a10259 0x3441de41398272))) (q (q (w 0x4e41ab883101a3 0x138448a80f70c4a 0xc44043801307ea 0x182a09cc38907d2) (w 0x9d449987a301de 0x105c31089190737 0xf341e882a10822 0x4c09c83c3079e)) (q (w 0x138436d413987d2 0x4e41f5c013073b 0x165c3d483bc8273 0x1b640e58677015e) (w 0x72e18880130d8a 0x34618880d10715 0x138404381cb1229 0x3441ab81390026))))) (q (q (q (q (w 0x72e1c4801307ea 0xe6e150839b0c41 0xd5c3cb88950575 0xf3c1e683d10736) (w 0x4e400981cb0786 0xf7c1f5838907d2 0x3cc2f2413992e2 0x26bc3d141cb81de)) (q (w 0x2ac0b742bb92a2 0x10c4a283870ef6 0x12620b7c311010e 0xf243d1849f10be) (w 0x138431289af0d52 0x24543e380f701c2 0x237c20180870622 0x1f421c4c01307e2))) (q (q (w 0x4e21cdc3110106 0xf2415d43898712 0x4c27086250d52 0x1f1c1c486db0577) (w 0x245427080e101ee 0xe2600980870622 0xc4404189010b89 0xd6c4f643e98026)) (q (w 0xe6c1cf83e90806 0xaea1f5c0130272 0x21c48a82290396 0x36c174831a8577) (w 0xaec36d42e98622 0xf5c4b682e9007e 0x4e41c4831107ea 0xaee1f5801309c2)))) (q (q (q (w 0x12ea174c34b0bf1 0xd2e00984e112a2 0xfbe2fa80f30c21 0x4c27087f50516) (w 0x3741c3871a87e7 0xe1e009839f0622 0xd2c2e3855b07e5 0xe7e04389150f8e)) (q (w 0x1b4c32c80f30f4d 0xfc1cf86130bee 0x5bc3e38387004e 0x101c47f82bb0722) (w 0x2454270813907d6 0xe2400980870622 0x5be00984e10d8a 0xb7c15dc083069d))) (q (q (w 0xd3e1888013101a 0x1e4c131812d0cad 0x2ac3fa80e104ba 0xfc23283f510be) (w 0x117429d8881004e 0x138418882df0636 0x4b646f84050026 0xaee18882bb0025)) (q (w 0x1fd43e3812d07c9 0xb7c18d8027007e 0x21c48a834f0576 0x19c06c80f701c2) (w 0x237c1cd80830716 0x4b6009831109c2 0x1b3436487f50e8d 0x1dec07c86210d46)))))) (q (q (q (q (q (w 0x36407080f7025a 0xe6c041838b00ce 0xd3e00984e10622 0xa140ce811b0ce9) (w 0x1b4a1c4c55b0a62 0x19fc30985f70aca 0x171c25d86770ca2 0x19424d849f0712)) (q (w 0x4c42d8595013e 0x14ea1c4c7f50622 0xe141c484050b2a 0x9c01f85c50546) (w 0xe1c40689ef0632 0xfc41c884e1075a 0x5bc1a787c707d2 0x21c18889150272))) (q (q (w 0x4c27086c50026 0x3461ac80d082df 0x4c0b7881907ea 0xd3c1d283b8869f) (w 0x5bc27086c51032 0xa820b7c1390026 0xd74396434f91f6 0x20644ca834e870b)) (q (w 0x15e409c80130622 0x1384362816f131e 0x4b43db41398026 0x4c4c783a30562) (w 0x15e409c829d0532 0x254426b412d87be 0x12843d1416f935e 0x1dc40b7429d84ea)))) (q (q (q (w 0x4b41f680d082df 0x34600981390746 0x344158c0510621 0xd3e4b880d1825a) (w 0x4c09683ed0709 0xe6419943858622 0x263c1c286db0c22 0x4c48d80d109c2)) (q (w 0x127c0694333810e 0x170c4c780d91036 0x25b40e5828b0aae 0xccc06880871236) (w 0xef427087f507a2 0x251400980ad06ba 0xacc18e803f025a 0x1b6c1a783110272))) (q (q (w 0x10521c2c01309c2 0x4e414d840306ba 0x18ba09cc385025a 0xc44009813905c6) (w 0x170209cc34f025a 0x263c1cc834b02de 0xf0c09c832901a2 0x1b6c096801307a2)) (q (w 0x25b419480871236 0x21c056889a810f 0x21e199812d0622 0x21a068c7630db9) (w 0x25bc043c01309be 0x4e64f98086825b 0xcb419086c50575 0x263c043801307be))))) (q (q (q (q (w 0x4e4158816f8af2 0xac627086c48273 0xc4209cc13912e1 0x1ffc096816f11f6) (w 0x4e41908327065a 0x2212009c013010e 0x72c17440878526 0x4e60098704825b)) (q (w 0x5be46d80130dfd 0x1ba20e5c0eb0bf1 0xa4e009897d00e6 0x17ba15dc0131115) (w 0x67a174c60901e6 0xc46009811b0a5a 0x1b52190c0eb0bc5 0x39c0e5432785aa))) (q (q (w 0x187c07386368397 0xcce4bd86368653 0x21c21a5c91b0515 0x18521a7c0131236) (w 0x72e0e585fb01de 0x16021c2c22100a9 0x4c36a86411362 0xe2601c8310870f)) (q (w 0x97c12e81db13a5 0xe6e042821e83b7 0x242a1cfc1e50b91 0xbc2fa43a3814a) (w 0x4c193830e805f 0x98c28f43278546 0x1cc30843ad850e 0xd9c1b889828773)))) (q (q (q (w 0xb6076802c86cf 0xf7e368811b0cd5 0x1b4433583890c81 0xf9600988428713) (w 0x22c21f4c6910d25 0x1eba1f5c3d707b2 0x11fc10f82210392 0x4c06543f38252)) (q (w 0x33e00980ce8197 0xec2066c0130199 0x4c1d743b18026 0xe060098380875f) (w 0xdfa1c1c0130705 0x4c1d9437f8026 0xc2e009830a8767 0x1c0a187c013061d))) (q (q (w 0x4c375444d8026 0x11b600984fe88bb 0x2192248c0131081 0x4c43344ff8026) (w 0x14a600987068a37 0x176a26dc01309b5 0x4c42c452d8026 0x151600986fc8a7b)) (q (w 0xb622abc0130bb9 0x4c12742d98026 0x15960098700849f 0xd422bac0130e89) (w 0x4c45f43518026 0x125600984948af3 0x173a2c0c0130bb1 0x4c2a345978026)))))))) (q (q (q (q (q (q (q (w 0x167e00988328a8f 0x17522dac0130e5d 0x4c2d645c18026 0x170e00989a28b5b) (w 0x26e22a4c0130a91 0x4c3b645cf8026 0x176600988688bab 0x14422edc0131365)) (q (w 0x4c0e145118026 0x177600989ca8387 0x1eaa2f1c013139d 0x4c11d45e58026) (w 0x17e600988568477 0xe02009c0131351 0xf84315460b8afa 0x12ac08743e18992))) (q (q (w 0x1d9c1c144ab919a 0x143c3c483ae8993 0x18be4a581a68c43 0x157a319c0910199) (w 0x4dc0ba463b86be 0x6740cd801b001a 0x145429880cf019a 0x16f43fe413783da)) (q (w 0xa2c09b828882eb 0x14c44db41378ab6 0x99414241ed8ab6 0x55c27881070446) (w 0x66c089811902a6 0x19562ad8531033a 0x14f232bc51509b5 0x156c26d46598ee2)))) (q (q (q (w 0x1a060b487ea8ceb 0x93a348c1af0b81 0x3dc2ce46a382b2 0x1b260ef895a8b3b) (w 0x24ea195c32b063d 0x8dc10d46dd82d2 0x1bae09484348dd3 0x10bc238847d0f09)) (q (w 0x117c23787188df3 0xf961a383e48dfb 0x1b5a37fc3470765 0x89c308470187f2) (w 0x1c160e886768e07 0x22aa383c0eb07c5 0xd1c1d747158272 0x18243ca8292875f))) (q (q (w 0x3cc11d47198cc6 0x1cbe2dc852c8e37 0x25da149c0eb0525 0x5a41d647458ec2) (w 0xe6403a837e8e8f 0x6e60b281b88ec7 0x15123b3c0eb1071 0x1f42b2476d8afa)) (q (w 0x1426284853c8f07 0xf1c1e282d70abd 0x16c415482a50f12 0xa9616a858b0a7a) (w 0xaa620784090af1 0xb5e080810508ad 0x162c154828d0549 0x14f42d282d7068e))))) (q (q (q (q (w 0x21ac26d428d85aa 0xaa637380ca854b 0x69a16bc5a90aad 0xb740c4412f825e) (w 0x626192831b063a 0xf1613c8277021d 0xece1a382d50765 0x162e330865d0cd2)) (q (w 0x18d431f83b30c85 0xbec18c43b38c62 0x190e3aa855685f7 0x15123c9c061123d) (w 0x1e5e153860b8c16 0x140bb81f10f69 0x234145808b027a 0x12842c04005819e))) (q (q (w 0x2361fc86d08117 0x86a09ec0e70b1d 0x1b144a489c503f6 0x9c2d941f18246) (w 0x21242a986e5019a 0x1904073821b0442 0x189404782530156 0x1ad2129c1f104f2)) (q (w 0x7241b5858189be 0x156c14382210436 0x98c29684db0b72 0x19043ed85f486d7) (w 0x189407386b501e2 0x20a4202845f06d6 0x62c0c0827904a6 0x1e84078c12903e2)))) (q (q (q (w 0x58c12d806503e3 0x25443d2425381e2 0x8d447b87310db6 0x1e64312822103fa) (w 0x271405886a90792 0x2ac078812304a6 0x23040f880a50c4a 0x16002828681e3)) (q (w 0x5428284fb0aa6 0x11342a281390aca 0x193c33e864101d6 0x20407841f18d86) (w 0x1a6c1cc81f084a7 0x1c436d839b0102 0x3c410a82170442 0x8dc4e242178c22))) (q (q (w 0xa1a10bc217046a 0x23c07582358552 0x96c130864104c6 0x854110807104a6) (w 0x184410b816301e2 0x85e0758610842b 0x4a403184031075 0x7c211bc1691166)) (q (w 0x184434d83990466 0x20436d807113a2 0x3c62c080f1042a 0x19e20f8c2d708ad) (w 0x39c31342158452 0x1aa404d867681cf 0xaa63de86b884a7 0x168c1548333050d)))))) (q (q (q (q (q (w 0x18402f825d04c6 0xba216bc4db0ab6 0xa1c07082d7131a 0x98c2e485a30552) (w 0x156c030805f04ba 0x20416b436b89b6 0x135417a851685af 0x12842cb81cd0a0b)) (q (w 0x6c4358878b0d6e 0x112c48f89070236 0x1ae4031864b06d6 0x4d427f853d0ee2) (w 0x198c03885430422 0x168c154828505ae 0x97426d855b04c6 0x19cc154c06100be))) (q (q (w 0xdae43684da85af 0x93a362c4a1091d 0x6fc4a6424f83a2 0x25a43b088ba8f4f) (w 0x2c42e582e68ec3 0x1eae03985f88f53 0x144611380eb0a21 0x10ea3d7c039061d)) (q (w 0x17023dfc07d0992 0x6ec08747d184c6 0x75c4f181a70fab 0xe1e1c386a883af) (w 0xa223c8c7910d61 0x5a422f47f7935e 0x1a5632b86948ff7 0x18943208039070d)))) (q (q (q (w 0x1ba425543878d1e 0x105c03188730e82 0x784427883b0ed6 0x50c3d6810e882f) (w 0x1ffe09487b08dd3 0x372404c0770701 0x2036021858900be 0xc7240bc1271181)) (q (w 0x151a17cc31f05f2 0x1a1218fc5650e56 0x100420b472b89c2 0x9a615b8268882f) (w 0x49c40a81fd12e5 0x87c10d870f1306 0x208e0f0805f00ce 0x60420b82a90e1d))) (q (q (w 0x208c41488c9073e 0x98c075875e882f 0x34c3788637093e 0x9a43b783950102) (w 0x9a635c823303c2 0x86c20181690fa5 0x105c13482a9060a 0x9a630484dd03c2)) (q (w 0x34c4bf86e9043d 0x2324414818103c2 0x1caa154c98300ce 0xa12134c4e104d2) (w 0x60437842858cea 0x9a434743058d92 0x19d613182a4882f 0x604374893f0ee9))))) (q (q (q (q (w 0x7ec0a181e11052 0x7f4260823c8e1f 0x86c0a184110552 0x86c4bc81e1043e) (w 0xd9c05f423d83c2 0x12e02783250096 0x137c320897b019d 0x12c437829b0962)) (q (w 0x1140cf852f09f6 0x5b422d871d004e 0x8dc0888127120e 0x20404280711166) (w 0x24fc364815100b2 0x17c0f085e1060a 0x209420882a90402 0x112025c23d0de2))) (q (q (w 0x116c38e886f065e 0xa6c078816d0802 0x12c26084b109c6 0x1b2404083050402) (w 0x209420880850552 0x9a420b823d0de2 0x87c38788c88097 0x183a027c1e10436)) (q (w 0x59c3844059844e 0x5b604f89d8817f 0x57a0f0c30305f9 0x10c1a0415f8202) (w 0x8f6148863a846f 0x1bf20bac08502e9 0x12cc2ee426982d2 0x6d437680cc8523)))) (q (q (q (w 0x62c23942a98056 0xc0e3e7862a85fb 0xc6a182c1af103d 0x17ba180c6e30602) (w 0x38c3044341836a 0xd9e11382a481c7 0x19ba208c22b0a51 0x105e31886830136)) (q (w 0x752260c6570199 0xc0c32241d583d2 0x85610a865a83d3 0x14be33582290db5) (w 0x22ea2eec36d0961 0xe4347460f8452 0x9d430c463b8c82 0x6fc3ea461984d6))) (q (q (w 0x1b2601383108cb7 0x53e09281bf029d 0xf9a371c9c70d1d 0x1fd42e043e786ae) (w 0x6c0b9815e8ddb 0x19020afc24b0492 0x1c2619986fd89c2 0x1b5a1e5c2f50795)) (q (w 0xc2a387c6690fae 0x1884065471d85aa 0x1d7e0ac85d88c43 0x1b42383c7070c21) (w 0x1b6435486d50112 0x245c32247758d36 0x1f4e07786128f9f 0xbce17682f308a1))))))) (q (q (q (q (q (q (w 0x12723eac1e31015 0xd3437047d78802 0x154c102873e8dc3 0x56409c85b50a92) (w 0x3bc30f420584d6 0x62c4b9480b8c12 0x200c334481f83f6 0x208e2d0843e9007)) (q (w 0xe0a293c52702c1 0x79448f48258eda 0xdae088836a9057 0x211400d82ab0abd) (w 0xc3c17982bf068a 0x1c742d883f911b6 0x155c2d4857105aa 0x1242179c5450b0a))) (q (q (w 0x3b4320455f9236 0x24bc15045718bea 0x1384199471d9272 0x1f9604f87e49063) (w 0x4da397c72f0925 0x188a419c1b50056 0x241434c483984ea 0x103c20486a10d8e)) (q (w 0x1bfc22e861c8d33 0x17d4015864088bb 0x87c0a689488c3b 0x191210ec413043a) (w 0x1902350c61301d6 0x210630886c781d6 0x136a29dc2df0a75 0x1d9c30848339066)))) (q (q (q (w 0xdfa3b3c64104a6 0x1b9c377437f8afa 0x18c02748439176 0x257241dc83b00ce) (w 0x205c20248458162 0x247c39a8936902f 0x213e46982e88e6b 0x215e15180270f7d)) (q (w 0x105242cc47d085d 0x105624e835d106a 0x536217814d0f09 0x187e31284e10c3d) (w 0xa8225fc4bf092d 0x1cc309485b85f2 0xadc2c6885a90cb 0x216e07c898c8b1b))) (q (q (w 0x1f72433c4e10ce5 0x5bc3424869804e 0x8bc38a486b8d66 0x138435b422f8366) (w 0x8943da46b78db2 0x1ed611387148db3 0x2022436c22b0421 0x21a406648098732)) (q (w 0x136c2e08515035e 0x7d60fa876e90d3 0xc72437c2290549 0x10ca3a7c1ab0e9e) (w 0x69a0a0c14b0282 0x20f64038169107a 0x13fa438c1850f91 0x90e2b282a50486))))) (q (q (q (q (w 0x69c4b3887104b5 0xe6430548718252 0x2216137859690ff 0x15223e0c7c10d6d) (w 0x922443c5d90502 0x6460e8854d0322 0xf9a17fc2ff0d6d 0x1dc33543e78e3a)) (q (w 0xe64355488b8c22 0xe041c183470c0e 0x226e039896a8703 0x223244ec7b30491) (w 0x5a436b835100ce 0x8840e58714911b 0x6a40d789d1014a 0x1adc4618111111a))) (q (q (w 0x1b4c05583070096 0x98c434488d9202 0xaf2434c6450a3e 0x24ec1958477111a) (w 0x151427d80cd004e 0x2c402f808f10d2 0x39c20c80ab0c8a 0xaf605280ab0c8a)) (q (w 0x1dbc34e87830cd9 0x39c15e86d31202 0x19405580a50c8a 0x191215ec08f00be) (w 0x11de0138043019e 0x9c021844d0c89 0x21a434881a890d3 0x1a4615e825f04c6)))) (q (q (q (w 0x3b40d787d10a3d 0x17dc0218645034e 0x184a3e8c7eb0082 0x150427d847701d2) (w 0x9840e488650426 0x1042fb80430c8a 0x19b43f582bd0222 0x1a72074c7d10246)) (q (w 0x39c426869100fa 0x61413c8645025e 0x1a440e866d0ef6 0x98449681df00c2) (w 0x3a607482bd0a3e 0x1702091c36d114d 0x226435542bd81da 0x196c45e436d8dae))) (q (q (w 0x19fc26786db05e6 0x123c36686510d96 0x11440e4852d0b72 0x155c2d483f905aa) (w 0x1adc36981d90d26 0x1aaa179c0e91152 0x1a436b82f305ce 0xf0c26c42f381d2)) (q (w 0xc3c153869d0bfa 0x62c40e8681004e 0x20143fd82d308ca 0x15cc2e682f31022) (w 0x1b4c34985450272 0x764454840501d2 0xbce130851f04c6 0x98c13c895309ad)))))) (q (q (q (q (q (w 0x1146496825f103a 0xc2c17582bf0ac5 0xb4c17284a3061e 0x62c3c0879d0d6e) (w 0xafc00782ae85d7 0xb542d8830f06f6 0x147417586d706da 0x7bc11284ed020e)) (q (w 0x1734109820d08a2 0x136c09c85730a86 0x1944365867f0a8a 0x5c420c80e90d26) (w 0x9c13081c90d56 0x44413c89530fc2 0x6140d381290cda 0xbcc40e817184be))) (q (q (w 0xabe3d386da83df 0x5a4179892d03de 0x5a415782f283df 0xf6c19f8480855f) (w 0x1f3406c83ed09c6 0x109c030804700d2 0x62c13c82e1034e 0x20743ce81850b66)) (q (w 0x24b4130825f01d2 0xabc0b482f303de 0x7be01e80de8317 0x24b434087e11039) (w 0x1d9421d42af82d2 0x191427c80e70d3a 0xf4030866d00d2 0x69c0c581110252)))) (q (q (q (w 0x61413c817104d2 0x97c17986cd103a 0x5a413081c9125a 0x17020b8c2af004e) (w 0x984023806110c2 0x6bc157825f04c6 0x5c4179894d037a 0x3320b8c16901d2)) (q (w 0x2942a284fb01ce 0x2ac322808f004e 0x138435c40e782e2 0x1ada0c5c6db030b) (w 0x229c48541bd9152 0x79424e84990ed6 0x1c9c47b85c0855f 0xe426042bf8cee))) (q (q (w 0x1a0c2ed866e85d7 0x1dc30442f385d6 0xc8619085e68617 0xc8407980ed0bf5) (w 0xd1c250857881db 0x26c135824a81e7 0xcfe13b893e8643 0x125a1b6c7630c21)) (q (w 0x57a1bdc895095a 0x57e09d81d10446 0x1a3a1edc1bb1121 0x1e0435b402f805e) (w 0xd5e1ab86b687db 0x1ada0eec1dd0d6d 0x126c35b44278932 0x100620086b688a3))))) (q (q (q (q (w 0x1ada23bc483095d 0x120c20341e583ca 0xd361a686b6880f 0x1ada1aec35d0d6d) (w 0x78c35b435b86b6 0x125e39486b683c7 0x1ada202c4830809 0x209c35b4499906a)) (q (w 0x128e44a86b68937 0x1ada256c8930d6d 0x1dac35b44af8dee 0x147644b86b6899f) (w 0x1ada2b1c8cd0d6d 0x23ac35b45b190ba 0x179e45086b68b67 0x1ada33fc8830d6d))) (q (q (w 0x1cc435b46839216 0x1a763cf86b68d23 0x1ada366c8cb0d6d 0x246435b43b7876e) (w 0x1ca624189508def 0x1ada392c7250d6d 0x260c35b47319166 0x169e2d386b68ecb)) (q (w 0x1ada3b5c9790d6d 0x16b435b40d381a6 0x1e0649086b68b5b 0x26aa3cec98b0d6d) (w 0x120c148479f8906 0x178e24185e28523 0x1ada10cc2190d6d 0x127435b47d193aa)))) (q (q (q (w 0xe8e1d186b6893b 0x1ada38bc7170d6d 0x34435b41db83b6 0xe7e1cf86b681a3) (w 0x1ada1f4c48307d1 0x12ac35b48279052 0x1e2e3c586b68957 0x1ada3e1c7c30d6d)) (q (w 0x120c1d948299192 0x12e02586b68767 0x1dd2027c04f0d6d 0x1ccc35b47758906) (w 0x1f5e3eb86b68e67 0x1a6238ec71d0d6d 0x120c40b46998906 0x20ae41586b6902f))) (q (q (w 0x1ada370c6e10d6d 0x20ec35b47d58faa 0x105620a86b6906b 0x1ada25fc4bf0d6d) (w 0x120c41e477f8efe 0xf9e1f386b68907 0x1ada157c2af0d6d 0x1c9c33b437b86f6)) (q (w 0x4e42a9834a8d6f 0x5be1e4816e8697 0x39c26e8483071d 0xa941448229035e) (w 0x4e42a980ab01be 0x98c041859501c2 0x2ac13080690a3e 0x16602c82a481cf)))))))))) (q (q (q (q (q (w 0x38428f826301ce 0x1f9c19340e78b2a 0x1a3401387fd071e 0x37c3bd85450ae6) (w 0x1a9c20380ab0106 0x58c0ec810f0b56 0xc9e07381690d82 0x1ac0ff80b704f5)) (q (w 0x1654193825d0907 0x39c055808302c6 0x9741318058864f 0x39c0b4832700d2) (w 0x166055859501c2 0x1a0c1ad81630905 0x165402c81bd03ca 0x1ba02cc0ab0106))) (q (q (w 0x1ac1b780b703fe 0x8a414e40b78716 0xa7626e858081cf 0x98c15282290316) (w 0x972193c06904ba 0x1abc1e240b7816e 0x250c0d2851f01fa 0x2dc0f28407085e)) (q (w 0xc9c3fe838b0b8a 0xf42ca80e10ef6 0x20c06f80590896 0x38419340598156) (w 0x179205bc0ab0b2a 0xe44262818b0452 0x16405b84370716 0x19d412c40598106)))) (q (q (q (w 0x77c4608221034a 0x37c070891513a2 0x2ac02c80830b2a 0x2de077861e80b3) (w 0x114a12cc1d109fd 0x1422193c55707f2 0x13f40e788e903e6 0x89c12c41f389b6)) (q (w 0x1a8a1b7c6110cd6 0xe442af445383a2 0x5440f844838cda 0x238c1e584d4898b) (w 0x1db41ee43cb8942 0x157e0e4845087bb 0x12022cac2e112b1 0xcc418d874f118a))) (q (q (w 0x1f4c31345ab8082 0x19d60d989a48b8b 0x4be0848163025d 0x1a3611486f30971) (w 0x47e107811f0419 0x169a107c1190add 0xbfe17f849d00c2 0x120a2afc49f0abd)) (q (w 0x11c408744839222 0x97402d80c088e3 0x1aac115849080b7 0x1422060c07707ba) (w 0xf742508491040e 0x17fc3038613068e 0x169e03b8968840f 0x8ea351c71f080d))))) (q (q (q (w 0x182433185ef044e 0x1c40f646a785d2 0x147c0d2877283db 0x8a414346c18156) (w 0x233c4d785c08de7 0x11f407081af038e 0x10bc0a580ab101a 0x71e20380430356)) (q (w 0xe0414382631095 0x150429c857d0aa6 0x1c4070891b0422 0x207406f80db03b2) (w 0x11f6021866d0156 0x80426683910c15 0x27122a0c5e10f5a 0x1374360854104ee))) (q (q (w 0x1c403080ab024a 0xa8c02180ab01be 0x444151847d0852 0x37a0e3c1c7024a) (w 0x943f483cd05ae 0xb3c150832b0156 0x10b44a282f90826 0x10c11f8407038e)) (w 0xbe6055892c838f 0x1f74340847b127e 0x71e02181c702d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425616602537183590800769030),(2,29233222134314316329596796922178171858345584148490),(9,10551893420373096783894),(11,2028404384168011874736454016098319),(16,72845455256526777952116878),(17,66498447071048940483936400),(18,120410684514446),(22,1288072926217846801),(23,1080977169930641423),(29,193138595101796550231355113478),(37,102816619053134),(39,842273745968218226),(40,120410952958111),(41,1035948325248549047),(42,127005942538415),(44,118210050777247),(45,8117414171977224265882),(54,990894734506721437),(67,3911169165216524091398),(68,111829881547431942942285874),(69,66528171884636),(70,1080990362124509283),(78,122407096840672632358789126),(89,11031603344631304355874),(91,10469253145),(95,1085496717980688557),(96,74961444114485487694438425),(97,1040418382992457758),(100,1360178899908419626),(101,1288047087694594070),(102,1288047087694594062),(103,1288047087694561294),(104,571997215002210520882378014834),(105,16375799922),(106,12349530278),(113,123155771564063),(114,1008893188419747873),(115,4464630030376085225501),(116,9150517408498885935224),(118,10604380193),(120,131953946189999),(121,544998783407841367),(131,14905419600110310195234),(138,255045873673483133110347685898),(139,13208413748962376736809),(143,767611684168065468537604784168),(144,10847144912192706764806),(145,136355885293757),(150,10470162465),(151,8486344547104082747565),(152,1414162722278776874),(155,8782530966338077492384473463119886),(156,413),(158,1441184320109928477),(160,127006882013353),(166,9150666051479267647654),(167,72846340961464289745772680),(175,52174531574135881641439197620817240110),(176,10994736881380184383498),(182,100615985537169),(183,481935193209544730),(184,9150643509288452178040),(186,1035946125621125294),(191,1026919682966642856),(194,16644972664),(195,129206173704365),(196,69823878784447326914224270),(197,2031736),(198,614090803558139179633424580776),(200,6369444173129812637842476311650351),(219,1441182120080048145),(220,1058442131310518414),(222,102815746965618),(225,517946946456313882),(227,38385657300121989000535006739811950679),(229,10604478497),(233,1378133375436881971),(234,34456821090474779031453702),(235,596756014607177867081553363110),(237,68915708536074926610923634),(238,12148170866),(240,15906595021),(241,12282388594),(242,12550824050),(244,1116992773749678110),(246,130872971697813208642543630),(247,788217356300238993),(248,58830449360938),(249,4243233067197262110767),(250,8523229028602338467990),(251,103916131229862),(252,1058466322915647630),(258,481917599413043247),(259,74961444416241506202607640),(263,2170465435547891211119847178305575),(266,1116994974383554617),(267,16106397727),(268,124259512279154),(270,8597025012095827361942),(279,25841274978329),(282,2213861508018545573910),(283,70730646931632093517963423),(284,16644513974),(285,30789479956497),(286,247616118444883924500302872582),(289,2176968032515577339926),(294,123148993552407),(295,517946396431958042),(297,1080983769818849307),(300,517946396499173398),(308,8670987630975357657242),(310,1040450824827379878),(322,4026990640),(326,4243233072146943696927),(327,32039412254177977467748358),(328,1080930438740639800),(329,270246216292581401),(331,14794739153262386675778),(334,249),(338,4026990624),(340,2213820975621899239441),(342,12027664488512367419398),(343,136354609979506),(344,1876193),(349,3959816224),(350,32988570312721),(351,1080966175754780720),(355,8412701699742960402574),(356,8412710711340798935190),(357,119861063303371),(358,8634058129426230091926),(363,15033622586),(364,4464634531228745654297),(365,12175328519691929477130),(371,1053962723422486682),(372,15033565217),(373,355810211233259546),(377,65894058065251029718655002),(380,102816485294239),(381,995409880751382726),(382,130307833036989),(383,1026944974553014386),(384,8744783628215493673102),(385,819742001720664094),(386,96218407903247),(389,123151141232663),(390,12322888959833724805134),(391,1504245711217672206),(392,463901001343385614),(399,55617339480852335115362330),(400,1414180314733232159),(401,1085492868750647503),(402,1026937277300465809),(403,517973337956999210),(404,123155906789409),(405,1053962173465280654),(409,15033679905),(410,1026944424327389329),(411,1085492868750647441),(412,1085496717980590253),(414,8892344068353730928655),(415,8375673092609590755485),(416,123154966388783),(420,1522266157846528083),(421,136351656050720),(422,118211795902578),(423,136351656149024),(424,517972787932479526),(426,8892398125847945208020),(427,120410953375858),(429,14430134386),(430,14698569842),(434,1035951071811723303),(435,32989040082969),(436,1116994968142667834),(437,91812912316438),(438,12618653876854194847775),(439,1080963973845049366),(442,1117024664621293736),(443,11437526324480443850790),(445,74962071826278524663537778),(446,16174530590),(447,1932092624492707862),(448,103372308143959300899389462),(449,1540278906820018198),(450,127005875363897),(451,594281949061138232290790727712),(452,72544035498893655778123818),(457,5030631863957386563715866889134251),(458,136354475982937),(461,118209782366374),(462,16644841592),(463,1053945128820097138),(465,103366643654770),(466,68917073739274662092333259),(467,136903627759817),(470,1441254696504721440),(471,12765664863547799822362),(472,1558296054712582170),(473,7018293144695921463842028973703194),(475,1117016964482875506),(476,131945086574615),(477,109411771653782901061181479),(482,1026924631440031901),(485,63140784256101981316972237160154890268),(490,1026942225773822109),(491,1026944424931295389),(492,8412728729038313152669),(493,1085496714558021798),(494,517963990832963606),(495,1080990366620311591),(496,117659959279639),(497,86441406191725022686732313),(498,517964540790104090),(499,581901642342917683977958031474),(500,1117005965138223182),(501,8523422706478744264861),(502,1062978720179241074),(503,16107307041),(505,571983612963129055019895357466),(509,194620672491619),(510,194621209362531),(511,194621209395299),(512,129208120270962),(513,15705358563),(514,15436898419),(515,15705333875),(520,544999332492271641),(522,136354610241650),(523,8043708259925788049435),(531,134155586650226),(541,10551929453568162258958),(542,1621353597059530792),(543,1621361843598065704),(547,8523422700980246069390),(548,1117024664621220008),(550,17594266599438),(552,134154512908402),(553,4243233054552609906714),(558,7018253511872956500446948706484250),(565,1819514179955556396),(566,3984911101120263831612),(568,8597209658031483486350),(569,130307833036972),(570,131957301805228),(571,134704402956403),(572,129207784546474),(575,1040432681274695830),(577,119309226369078),(584,66528171720760),(586,10551785325185745502233),(587,103366643671154),(588,1017933926604423282),(589,842273746773524594),(590,15167873138),(593,74962071826278524797993074),(595,4464639043075850993704),(596,123155906691105),(597,9187505493678755217522),(598,8892389116448459006066),(599,1058473471284658290),(600,136355885252788),(606,932345739924988058),(607,9187537021627946123378),(608,17594266632206),(609,7600878300365559554063),(610,94015425626186),(612,1292580927314640918),(613,9187519004480523329721),(615,124259109585010),(617,8412728729038447386839),(621,432),(626,1751936541212622854),(627,1666398390298755122),(628,1769950939722104838),(629,1787965338231586822),(630,14315123789751604543522),(631,282280554242613596177798856738),(632,1823994135250550790),(633,1842008533760032774),(634,15089887040847405711394),(635,3449143),(636,69823878784448976383066262),(637,3514655),(638,3547451),(639,30790016974870),(640,13208386729564038815782),(642,7707602883516714553753683089489954),(643,3416349),(644,63779392602162),(645,3547421),(646,3121439),(648,247725469376651278),(649,136354475720761),(650,3547423),(651,32947139636544433371283490),(652,3187043),(653,544983387359035417),(654,1062978720179503218),(655,12617998506),(656,3186983),(657,3186987),(659,14905446625006609326090),(660,66528238829624),(661,355810211233259542),(662,420),(663,136355549462585),(664,3547439),(665,3186995),(668,3383607),(669,8670987641972487307438),(670,416),(671,12617969311018801094687),(673,3547447),(674,428),(675,32989308665882),(676,26391433527334),(677,1040455772025569454),(678,11437499272096421175334),(679,13208332681418425950255),(680,136355885326525),(683,424),(684,15033663549),(685,3547457),(686,3318099),(687,115456573587507),(688,1044962122311065775),(689,16376414322),(690,17594266632214),(691,10551929453568162258970),(693,8412701696994047139994),(695,264949393987766175309473579014),(696,131951999713313),(697,3514703),(698,3959832618),(699,396364600662482975),(700,63779392733266),(701,3449175),(702,3514711),(704,2040048),(705,9150688574425945243852),(706,3514715),(708,932341340871843994),(709,7018293144695921571928420030791706),(710,69823399137573463825432678),(711,1441184320109936669),(714,8670960626971792859293),(715,66528171753532),(716,3449191),(717,11585073225236054728730),(718,1013412731167154326),(719,66524144861216),(721,2040032),(722,3416427),(723,93695994163116321169399833),(724,3481963),(725,596757828733772546724802691217),(726,126037084249176273226006554),(727,1842027227269890082),(728,118761685704818),(729,120410080764018),(730,481918149437308975),(731,3416435),(732,3449203),(734,126457998663854),(736,4026925088),(737,517972787932512298),(738,136349911810081),(740,1053945129088696474),(741,128657021952174),(743,9150404802557564420126),(744,203417369329699),(746,463901001410535438),(747,986391685037899935),(748,32989308600346),(749,409860004838113311),(750,136355885293748),(751,4243215057748501389391),(752,842272098311438490),(753,9150593986733705945148),(754,66527433523256),(755,120960977182834),(757,6715263390866586460175),(758,1080966175754780699),(764,409860003831472150),(766,120960977658043),(770,1035883993079472151),(773,48384350666774),(775,1441218405171912736),(780,12483526717),(781,113260167282749),(782,1080950781651574799),(783,1277980),(784,27808651527870649867649046),(791,8597218666330316988586),(793,10551803340134145040398),(797,1080977170870165519),(801,303),(809,8412692696942356586638),(810,8782530966338483356790589680271374),(811,287),(812,381),(813,1085492866602901679),(815,1117010367546597430),(824,1117010367815032890),(826,487304289940056460222226387314046782455842),(831,8855495628300301713522),(832,1058448728514699406),(833,103366643630194),(836,113254932422687),(838,4464634540573118095392),(840,134153036587122),(842,409860003831472142),(844,1666451723256750181),(846,1117016964818419826),(848,136350046027809),(849,8375664078812863381619),(851,123157517303855),(859,131953878859837),(862,1035926881885814886),(864,846779546028269727),(866,1666398390298886194),(867,131951998803993),(868,644071375254183978),(870,9150602976892477169778),(876,2028404385679575018158957764100102),(878,8671005645374336917646),(879,16107118649),(880,124259244089458),(881,1080990368231252039),(882,3383583),(883,2629919),(884,8412557572458243481754),(885,1040455772025577647),(886,1080959577744703520),(887,10551947470165694996502),(888,12617998487),(889,1441218405239021600),(890,1008908577219534875),(891,1099002568590942322),(892,74961924229779896954830990),(893,1085490669526048784),(894,15100788766),(895,12765664862997775466522),(896,9150638968851158327395),(897,16106594359),(898,1080966172868272179),(899,10552618521906490236959),(900,10603470878),(901,3481959),(902,3652689537967054733318),(903,96723216208173269390852128),(904,1053962723153674399),(905,100615380738099),(906,3758489632),(907,990912328974811250),(908,67707889498576269263241247),(909,30789479899153),(910,8671010171516301705330),(911,1058448728514674830),(912,11142297321521979711530),(913,26599578080260235488075790),(914,846779546565165170),(915,131951864815675),(916,131949516464243),(917,16174923854),(918,120960977617055),(919,63228495937586),(920,842274297670320242),(921,8523287577596651708530),(922,8670811983992618975386),(923,11142315338119512449038),(924,8670996655768945770638),(925,1013397337400287374),(926,1396182408629731366),(927,175925820325936),(928,136355885252793),(929,2629947),(930,11843201539279130247199),(931,11806974655902626807840),(932,1040432130981970062),(933,3383643),(934,3416379),(936,8412728729038447321295),(937,1040455773166624934),(938,3481903),(939,96768767614991),(940,103916131229846),(941,1026944424327389391),(942,986391134678106271),(943,481918149437284378),(944,4243016880121228558358),(945,12618117929806504124441),(946,1098993770350174322),(947,10552618593931683414103),(948,100616052662429),(949,1017916332539568242),(951,1040432131183337622),(952,3416445),(953,846779544954421390),(954,916148173254470455447329333298),(955,986391133402873998),(956,120411020517559),(957,932341340804694166),(958,8523413693780991590574),(959,100616455315570),(960,1058472919582457970),(961,391843406298734618),(962,9150666051479267508390),(963,120408805474463),(964,3416411),(965,1058472920119394418),(966,1085494517078286505),(967,8633787858466026315806),(968,1053968771675218019),(969,1058448728514576535),(970,1008926173767655451),(971,463919145969901590),(972,102816686727318),(973,123159933321309),(974,120960977428594),(975,13873068568092928270392),(976,103366643867802),(977,522468138336845856),(978,522468138068213789),(979,1085494515534741673),(980,1053962723153895598),(981,3357573164031870754841),(982,102816753819802),(983,12322780866295170981919),(984,1040455773099507878),(985,2028404386284037923462673126735878),(986,30239791251481),(987,8634058125577939419334),(988,1116979576859156510),(989,11142315338119445266446),(990,15033376825),(991,26297162157928485549760526),(992,1058472919313989746),(993,1058473471284396146),(994,1053944579131490446),(995,16643465271),(996,8375664084311025746090),(997,123707474739368),(998,990912328639144095),(999,1116979574979878942),(1000,118209849516146),(1002,1040432130981847154),(1003,129208119681138),(1004,127008760971335),(1005,1013406134097330321),(1006,1058448728581857422),(1007,120410617757855),(1008,842269349196808334),(1009,120410953302203),(1010,116009215451293),(1011,1085494518957334697),(1012,120960977617083),(1013,96218677321870),(1014,118208238706845),(1015,123155973890106),(1016,1058466323049865370),(1017,131951059410991),(1018,131953073455153),(1019,1441283832623267872),(1020,1396207697464320022),(1021,1062978719843836079),(1023,8523413693231168676015),(1024,7600842272125008134288),(1025,8634112154473641828406),(1026,8670987648019868377263),(1027,1080993118353318063),(1028,12618117929805699014681),(1029,15033663521),(1030,113811198836895),(1031,120410617782426),(1032,1058470170803527855),(1033,1026944424662982860),(1034,16644513965),(1035,8375664083211111284851),(1036,1026944424931451080),(1037,13872496542762007986201),(1038,1116991675178483832),(1039,1067476269674209448),(1040,1035928531555958934),(1041,1837534625711849512),(1042,47834259308566),(1043,842273747041992818),(1044,846779546565034098),(1045,1058448728514576498),(1046,127008962691278),(1047,119311374598343),(1048,16174530593),(1049,30225580672271335360290833),(1050,124257364795506),(1051,1058466322915647686),(1052,126454307012669),(1055,134702725243050),(1056,16107421729),(1057,3357573164581626568726),(1058,120409074098346),(1059,127007620407462),(1060,175925618802717),(1061,986391685037965471),(1062,1040449725517127830),(1063,8265073678116346609697),(1064,932347937874485393),(1065,1085494518957400233),(1066,120410080772283),(1067,60149335686491133622616095),(1068,1085494518957351078),(1069,1013406134097363089),(1071,14497276083),(1072,87421510402081),(1073,87421510336545),(1074,1116958681976791063),(1075,16174759994),(1077,8634085146068473569306),(1078,11437526291493953937430),(1079,66524480462880),(1080,69823841746828046554751146),(1081,14161477815),(1082,1378133375638200343),(1083,129205234262191),(1084,1000363755031125274863698772038),(1085,11437373169657520209951),(1086,8707921672962785788108),(1087,544983388365463574),(1088,1080993118353596618),(1090,544998783004925981),(1091,2176927492972508094490),(1092,32947139645564276338409478),(1093,131953609859095),(1095,136354476007629),(1101,123698749366295),(1102,427411269541433626037819477481425268195334),(1103,1085496717980950733),(1105,13318999609771288756258),(1106,127008761258150),(1107,136355885252797),(1110,129207382008015),(1111,108202661326189092844003375),(1114,1085496717980852429),(1115,1121521666105204940),(1116,14765744330),(1117,175925820325920),(1121,118210050842790),(1123,86865244250142),(1128,1044962122311327951),(1130,1058466323519676623),(1131,120960977592525),(1132,71335294353922738880110792),(1134,1666395090622799925),(1135,127008090284239),(1136,1040445877025063113),(1138,1026942225639629000),(1139,127006881923177),(1144,70730683825120790760251596),(1145,86441553801713007995387935),(1146,990912328639144093),(1147,131951999811617),(1148,1630397080533745738),(1151,9150666051479267893455),(1152,127008023109787),(1153,1414224295265525810),(1155,1425454),(1156,4464630028177397710880),(1158,100616052662426),(1159,1040432130981044275),(1161,15100985398),(1162,1490998),(1165,16644489273),(1166,12214796342),(1167,1058448728716075162),(1169,175929981050912),(1170,1711543786435682336),(1171,14315123789751940145186),(1172,122407096840658888262115334),(1173,14905419600110645796898),(1174,102816485294234),(1176,16174727222),(1178,1085481321395208337),(1179,1058449279075868826),(1182,124807925784691),(1183,124806650757288),(1184,1085463728604979342),(1185,1044962122311000233),(1187,8670987648019868508330),(1191,1121523315976298665),(1194,13651113095330338922551),(1195,1116992770998689846),(1199,103367622207080622914215958),(1200,1080993118353236138),(1201,120410617364555),(1202,118209849516210),(1203,1040432681274720431),(1204,11437499272096421175318),(1205,1843224),(1211,11437373169657520111647),(1213,15032655903),(1214,1441184869798633497),(1216,126454441230369),(1218,747805852612901954708832616486),(1219,12550840477),(1220,9150666051479267631279),(1222,788217906391629969),(1223,1753174),(1224,1040434330542137503),(1225,117570471193471488694116358),(1227,117570471175457090184601610),(1228,10884029392041627942946),(1229,123323642009937538569273382),(1230,213862125977699),(1231,14942159963120948469775),(1232,1062978718233125037),(1234,59485386955573298366970991795922845730),(1235,842269349196734606),(1238,824254950418817166),(1239,16107405373),(1240,1080983767805583387),(1242,206716307021912),(1245,1117005969499996217),(1246,111829881506892948957519927),(1247,108203104088588605979025455),(1248,9150639005135377129515),(1249,1080992565912002603),(1250,131953476337832),(1252,8670987648569691291822),(1256,118210050850999),(1259,131947234058263),(1261,1035946124346056878),(1262,116010759012502),(1264,1058448729051619482),(1265,1085468127255675049),(1266,8892357580805170086086),(1267,1085481322938507406),(1269,1414189110826254383),(1272,9150688566178265882809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539080,get4 s2539080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c02186f90355 0x14e42a986f28827 0x24543b9821104c6 0x12cc48d84130222) (w 0x1e4c038880d01c2 0x71c02180ab01be 0x1ec20e3c991131e 0x10a60b48413880e)) (q (w 0x138c14d84770999 0x50407b882f0572 0x24fc32d80d90296 0x247c496873500c2) (w 0x1ec420380ab0f92 0x10a40d381c7105a 0xbe40874141838e 0x50409281a5105a))) (q (q (w 0x3841a74141838e 0x98c0d4825501b6 0x6bc48d82848297 0xa920a5c2630296) (w 0xbe648d80ab10c6 0x182a214c6c10e3d 0x1f641c0442d8fb2 0x197c27f81c91096)) (q (w 0x14b42bd891b085a 0xe062148407131e 0x117430d82d50d55 0x3842c5870f0b3e) (w 0x37404780af0142 0x156c29e878901be 0x1c41c0442d89b6 0x6bc214898f085a)))) (q (q (q (w 0x52c17c86c10356 0x52e14e8141038e 0x52c09486a30ffd 0x52e48381c70282) (w 0xc7a0e3c07110c1 0xf4447a42f98442 0xac615886ae863f 0xe0611984df0db5)) (q (w 0x392214c7f50511 0x198a011c0e10046 0x22e2060c2070182 0xac415040e585c2) (w 0xa86158875a840f 0x128a216c2b11025 0xac4087445d8562 0x11de15888b6821f))) (q (q (w 0x111a1eac2b107a9 0xac416344478562 0x11ee15884f8858f 0xcd223ec2b10ca5) (w 0xac43a843358562 0xc8e15883228947 0xb22266c2b111c9 0xac446c42c98562)) (q (w 0x14e6158856a89f3 0xe922a0c2b113c9 0xac40ed43a58562 0x34615880d083b7) (w 0xf622b5c2b11031 0xac41eb43d98562 0xcde158833687af 0xf12255c2b10955))))) (q (q (q (q (w 0xac40bf43c58562 0xc96158832482ff 0x1ba20ebc2b103ad 0xac4180460b8562) (w 0x186e158865a8603 0x1ce20c4c2b10311 0xac438e46538562 0xf9e15883e68cb7)) (q (w 0xdea1f5c2b107d5 0xac417f437b8562 0x134e15884d285ff 0x21b2158c2b108e1) (w 0xd74173447180ee 0x1abe24f84508d47 0x19ea104c2090e29 0x1544228467b89c2))) (q (q (w 0x100445a865a8aa3 0x150646a85408d83 0x1bdc103837107cd 0xf9e20084ad113e) (w 0xb8c46f82b70a81 0x150633d867c895b 0x1fc233dc4010ef9 0x1e2a33ec7d706ba)) (q (w 0x1ba63bd806300c2 0x24fa237c46f1341 0x11be237846313c6 0x1fc237bc1bf0355) (w 0x1c403180cb011e 0xa2c18280ce8df3 0x2782145c55b0a2a 0x69418e43058162)))) (q (q (q (w 0x158c172858308be 0xdd414c829b0cfe 0x51c27084df0892 0x10042a587c1095e) (w 0x78c08683b6828f 0x4a4200883502d6 0x43626f87c1028e 0x158a1bac1e3099d)) (q (w 0xfb423c83550b06 0x51c1ba84df021a 0xb92086c401095e 0x11e43c082070566) (w 0x6320a3c10d0802 0x11d44b081a90212 0x78c172831709c2 0x43423c878107da))) (q (q (w 0x10040a384cf0536 0xb7c103414789be 0xd6c15c418d8566 0xa64172c4df08ba) (w 0x434200818d10fa 0xac44a1418d8a3a 0x7741c9816b021e 0xc5c0f284df03c6)) (q (w 0xa7c267887d09c2 0x100428e818d0536 0x19fa0b5c147021a 0x116414f818d89c2) (w 0x432158c14702d6 0x632086c2b105ca 0x51c0b584590532 0x42c26f84b0831b)))))) (q (q (q (q (q (w 0x69429d88350256 0xc042008563040e 0x5ac22c818d021a 0x12c2095c2b1028e) (w 0x1e12172c10b088a 0x158c21782e50956 0x81c08688b50256 0x5ac0c182b1031a)) (q (w 0x332086c401028e 0x1bda019c0330132 0xcfc0ed412b824a 0x5ae0788676828f) (w 0x5d41ac808508f5 0x60e19a83f482eb 0x43a0c6c3b50591 0x5a434087e1125a))) (q (q (w 0x25dc00a81d48563 0x150c2b3843b0426 0x156200ac5410a2a 0x263a0eac2630746) (w 0xb9615182b70aee 0xb4646f82d111a1 0xfe40f882d31171 0x27c0b68800866b)) (q (w 0x3bc2c7416d8102 0xd561ad838a867f 0x10041ad86e108b9 0x1b6c307867686eb) (w 0xd6c25f43938cd6 0xa921aac37506aa 0x199409b43758a5e 0xe40ce80ff0412)))) (q (q (q (w 0x155c3aa84db0a56 0xee422643ed8a82 0x13b2222c66b0773 0x844106899703d6) (w 0x6cc22281950062 0xdd42cf84f70362 0x19ac32786c30a5a 0xdd62a0852f0db6)) (q (w 0x1902222c071088d 0x18441f780eb10a2 0xd40ca801488eb 0x1f422684db0e2a) (w 0x137c1b686da802b 0x107c16084b686db 0x20406e42c18872 0x72424f84268873))) (q (q (w 0xbe617c82a4884f 0x4240df84730901 0x11ce1fc84c48213 0x184223cc6830a3e) (w 0x59c28f44ab8a22 0x1fd40cd44af84f2 0x1362017c907005e 0x23dc4d780cd0a1a)) (q (w 0xbdc28b44b18c82 0x12c417bc0b5124a 0x1dc428389af0c9e 0x1894424813b0a1e) (w 0x33437285530fee 0x1fdc25881790c82 0x190406686e50aa6 0x5f4278846a82f3))))) (q (q (q (q (w 0x136400382ef0032 0x1dc406583b1016a 0x1554372874b0a0e 0x5f62a083c90aa6) (w 0xbbe1e488890761 0x1d2c28585cd05ed 0xbbe1e482ef0b0e 0x2d41d882f1051d)) (q (w 0x174c2e6850b0e96 0xc41e482ef09b2 0x241c0d88039006a 0x1fdc09d81af0fba) (w 0x5e4013817d1092 0x112c32789af0792 0x2d635486250c82 0xa4a147c6b70549))) (q (q (w 0x64c31942ef8d6e 0x151415f85d909f6 0x1adc31286770c82 0x2b4058808f11ee) (w 0x2082178c907014e 0x19402f82f7831e 0xb8c016868e8763 0x6a40dc81870bea)) (q (w 0x154c3728633004e 0x50c087813d02ca 0x86c10f822103fa 0xb41d88906805b) (w 0x23c10c840308a2 0x1904033806500be 0x23dc31280b10cee 0x18ca016c0a7015a)))) (q (q (q (w 0x73c0b9813b002e 0x176414782bf09f6 0x193c2a285650a8e 0x189433b86410d86) (w 0x5e2a088f70d6e 0x2c4056808f005a 0x1254308402d814e 0x1904047854509f6)) (q (w 0x19ac0538625015a 0xbbc308402d805a 0x23c178876f0cd6 0x1904058806500be) (w 0xb605680a7005a 0x1842053c0f10b91 0x1ad209dc62501de 0xef409d813d87a2))) (q (q (w 0x9ac152802d06ba 0x4ee10186770a5e 0x9ac24f865909ad 0x5961ae81e308a2) (w 0x4ee33585810275 0xef41e181650ced 0x4ee1ae813b005a 0xdc412e8581114d)) (q (w 0xef409d81e508a2 0x10f209dc35d005a 0x221436d41658b42 0x1ad41e8862509be) (w 0x61e33b83bd0786 0x6e609d8069005a 0xef2029c47b00a5 0xb4030880f0592))))))) (q (q (q (q (q (q (w 0x131c0a641cf80d2 0x53623f85610252 0x12aa15fc4790da1 0x19ac3f582ef804e) (w 0xbc64e2877b0c82 0x189418fc31f0d69 0xf0c09d80e706e3 0xc7c47b40e78fd2)) (q (w 0x1b6c4a782be863f 0x2714178825101ce 0xf04169866b0392 0x1fc420386d503b2) (w 0x1dec18f813b03be 0x1a40dc8061005a 0x39c17787e081cf 0x1840e4877b0c82))) (q (q (w 0xb40dc81df0cd6 0xafe4be861081cf 0x88c36c817b0b81 0xc40cb819508aa) (w 0x21ec21d8213006a 0x13dc2ab85a900fa 0x83a0bdc5410a5a 0x6dc0cd819d0446)) (q (w 0xfc2fa87f30476 0x5ec3208777004e 0x151427d86c30c9e 0x155c3aa81390aa6) (w 0x36418f417b8a82 0xb2434d41b781c2 0x39c48381b702f6 0x1840e487f10daa)))) (q (q (q (w 0x77c335880f0fd2 0x1a40dc83c105a6 0x1f422640e7805a 0x83e38182a482f7) (w 0xb26335851f04c6 0x5ee320863b02f5 0x6e40db81df0591 0xb26016806100d2)) (q (w 0x364177c0f90d69 0x155c3aa802f02f6 0xb240a88169120e 0x77c3358061036e) (w 0xb403480e705ce 0xbe0e7869b0372 0x5ee1a8820b0705 0xa8418e81a51149))) (q (q (w 0xe0c10382a30d6a 0x1a6c03e834306a6 0xa8435a41b785ba 0xacc0e7c8370373) (w 0x9bc27e89028593 0x18940f085bb08c2 0xfdc29c82070926 0x4ec33b89c90592)) (q (w 0xb41da83530686 0x9be268845483c3 0x44c08c870d003a 0x1cdc3dd849302ee) (w 0x7cc3aa85a90b6e 0x16d42ab853d0a12 0x78436a89c308a6 0xd0c1da82c7004e))))) (q (q (q (q (w 0x4ec33b81d1005a 0x101c2a54177920e 0xf0418b813b0fe2 0x77c05341f3805a) (w 0x4443dd86770593 0x9c18b81f3086a 0x101c36a83c1120e 0xb43f885570eaa)) (q (w 0x121c26b41f38276 0xf0c1e9861913d6 0x1fd406442f18cee 0xbc41038189114a) (w 0x7c42e687550e9a 0x270c09c85570a7a 0xef4407890703e6 0x101c36a83c105a6))) (q (q (w 0xb43f882c90276 0x5e2f680168193 0x270c48384bd027a 0x1b5436883f903e2) (w 0x4f609d802d0fe2 0x1bac09483170f89 0xef4164813d0192 0x1fc420383c105a6)) (q (w 0x1c9a064c13b005a 0x6e418e413d87aa 0x4f414d81b98566 0x19dc01683bd03e6) (w 0xefc169826e827b 0x4f41a181770a12 0x270c2da85570b52 0x19dc0e8802d0daa)))) (q (q (q (w 0x1fc209ec9070276 0xb409e88ad03c2 0x4f609d867703a2 0xb1a0bbc4310da1) (w 0xb3c0bb41e1876a 0x84c18e83f90222 0x16dc27b82a30926 0x1f429e852d104a)) (q (w 0x19041ac869b0686 0x101c36a80630ef6 0x5de09d802d0ca6 0x53436883f90e5d) (w 0x18c1a181770cd6 0xb432984070daa 0xd4c16e82070276 0x6bc15e803a82ef))) (q (q (w 0x9041a881a90016 0x170c088815102ba 0x5340b586d10f8a 0x63c183864f0592) (w 0x1b54031877b0c82 0x4ec0168653080e 0x1504013817705a6 0x170c0dc86d08077)) (q (w 0x74433b826102a2 0x81c0bb803b0cd6 0x1a41a982d305ba 0xb401386530daa) (w 0x9c0f083bf0276 0x5dc1df403b805a 0x10ea0a6c02d03c2 0x15fc15085150046)))))) (q (q (q (q (q (w 0x62415981b7063a 0x81c0a885c30da2 0xefc46b826105a6 0x1741a981d10cee) (w 0x19041ac869b00d2 0x78401d80630ef6 0xb432984070daa 0xc72011c14d0276)) (q (w 0x3341518571064a 0x44412384fb06a2 0x1b443e283350a8a 0x19ac3b780f102d6) (w 0x78436a814d0046 0x1a41a9813b0ca6 0x18c016877b0c82 0x275c22640238076))) (q (q (w 0xd6434d85710c82 0xec031802d0ef6 0x172a011c0230082 0x8c01680450ca6) (w 0x98c01186ec8077 0x176034803b1096 0x172c3298857106d 0xfc3bb414d8686)) (q (w 0x271440b888082bb 0xb8c42288ad0302 0xb405387a10eb2 0x29e03480630276) (w 0x19040a6847511ed 0x18c016832502ba 0x8c1ac869b06a6 0x172053c0a70cd6)))) (q (q (q (w 0xb4053803b10c2 0x1754368403b80c6 0xec0118907027a 0x9c012861c80bb) (w 0x1cda053c023120e 0x53648386d50c86 0x19ac10f842b039d 0x5344e4805d080a)) (q (w 0x1a41a980630fe6 0xec33b8023120e 0x1eea02ec0a70276 0x16f40888189004e) (w 0x1a41a98063043e 0x19dc36a805d120e 0xec01185570eaa 0x4f40468492814f))) (q (q (w 0x16dc053866b03a2 0x8c1a186d50a7a 0x23609d803b0cee 0x14e447b85ed02f1) (w 0xfc20283c30566 0x27244568837004e 0x23422582e30ca6 0x8c01d805d064a)) (q (w 0x8e09d802d06a6 0x7442ba403b8192 0x241c4e1803b0cd6 0xb401187f10276) (w 0xdac3e2405d8cee 0x1fc43bd804300e2 0x74402e802d0046 0x1d8202ec13b0cee))))) (q (q (q (q (w 0x89c046c07301d6 0x190433b813b0c22 0xec335405d80ba 0x203418f403b80ba) (w 0xa9401d802301c2 0x19ac12e82630e06 0xb401187f10592 0x172202ec0e70076)) (q (w 0x1fc402e803b005e 0x972011c02d0046 0xe2201dc02d005e 0x11ec0ba826102a2) (w 0x63c011868f005a 0x1a6c1f1861080bb 0x1904295807100ba 0x8c347854509f6))) (q (q (w 0xdcc05d806e80bb 0x1ae3e6806b03fe 0x1ac040820f0cd5 0xb401d826300ba) (w 0x1844077837080bb 0x247c173405d80ba 0xb4011805d120e 0x241c383864080bb)) (q (w 0x1741ac869b123e 0x8c347854509f6 0xafc335406b805a 0x98c320806b0592) (w 0xb409c85530076 0x1b8c445882480d7 0x4ec02480f10282 0x8c1ac869b0686)))) (q (q (q (w 0x1d740c0805d004a 0x364177803b00d6 0xb402e806300d6 0xfe436a4025805e) (w 0x14241a181868077 0x1ae278887880bb 0x1c2c04b80370916 0x113441283970732)) (q (w 0x1b8c3cb85570aca 0x1a3c361864f0da2 0x1e7a037c54100ea 0x88414585c709be) (w 0x1a6c03a812912ce 0x1aa053c61101d6 0x1c2c04b8037090a 0x209402e83970732))) (q (q (w 0x1e5c2ab8565089a 0x193c36886e300de 0x8c347802d0d86 0x1d409d80250cee) (w 0x190430880eb0d36 0x14ac48380a70a82 0x1a3c308807501d6 0xbc320813b0046)) (q (w 0x14bc046402f8d36 0xbc308866b09be 0x190409d80250cee 0x3941a98206805f) (w 0x1ad201bc3d5077a 0x214029402f805e 0xbc1ac8023005a 0x1844039836e805f)))))))) (q (q (q (q (q (q (q (w 0x19dc017866b0c82 0x122017c13b004a 0xb406f802305de 0x8e01787870102) (w 0x94147838101f9 0x7bc3c380e10c22 0xbc040802d0046 0xb607b86b48047)) (q (w 0x8e01787870046 0x1a6c312802d00a1 0xdbc113888b067e 0x154c30880230cd6) (w 0x4ec01286770272 0x4a43bf4023805e 0xbe0418354804b 0x137c36d872905b1))) (q (q (w 0x14610183470cd6 0x25419f87130a8d 0x154c11f86250d6e 0x89c19f40538272) (w 0x257c357881a80bb 0x1ad426f86db0456 0x184406c806300c2 0x15f409c85bf013e)) (q (w 0x222c01186a90a8a 0xb410187ed0d36 0x27c01680d880d7 0xb6035866b0102) (w 0xb4308808100a5 0x172029c0230d52 0x189430881390aa6 0xb6029866b005a)))) (q (q (q (w 0x10a2029c11b08e1 0x19ac0b5890d01f2 0x26bc09c83670aa6 0xb433b80ab0c22) (w 0x189430880ef0d6a 0x184402886a880bb 0x20c34d80810cd6 0x19dc35a805d0b3a)) (q (w 0xf7a035c023005a 0x216c483839f021a 0x89c1b3821107de 0x150c035868304c6) (w 0x1c4040866b09b6 0x2ac35a805d0b3a 0x8c308802d0cee 0x3ac1318366805b))) (q (q (w 0x1904052868300bb 0x3ac3d5406b805a 0x8c354806b0cee 0x1ae308802d0c82) (w 0x1be37986e70875 0xd6c4e281fd08a1 0x87c34d8143102a 0x190403880750436)) (q (w 0x1d630881e3005a 0x16c43e889f108a1 0x23626f81e306b6 0x13c2bf85150ecd) (w 0x11441a180670ec6 0xe64294849f01a6 0x1b6c119808d0d36 0x1904011861109be))))) (q (q (q (q (w 0x1ac33581e3005a 0x94c135829280d7 0x94c17c408d8cee 0x19dc011802d0c82) (w 0xdb204ac67704d6 0x1aa41a385450afa 0xb4320806b0046 0x1b603687ca812f)) (q (w 0x1b407d871b0be9 0x49c1f582210c22 0x214461882113a2 0x3c448380970d36) (w 0x190410b809503be 0x17412e406d805a 0xb4320805d90be 0x2424131805a810b))) (q (q (w 0x1a6a02dc39107b2 0x174335405180a2 0x29402d802d0c82 0x14bc36d80eb011a) (w 0x190404b869b09be 0x1b43358023005a 0x21202dc61100d6 0x8c1f8808d014a)) (q (w 0x16c036866b0c22 0x1844028802d0c82 0x1aa4035806d0cd6 0x26c42b240518046) (w 0x8c016864100a2 0x226c016805111ee 0x23fa02dc02d0c82 0x276c20383870996)))) (q (q (q (w 0x3c405a89d1120e 0x23dc01186411362 0xb400b405d805a 0x14402d866b00ba) (w 0xd1c4eb8620802f 0x1aa41e480170d36 0x8c32089b10c4a 0x5e016805111ee)) (q (w 0xa4c11a80750cd5 0x8c32089b10466 0x1b6c01680170396 0x184402889af09be) (w 0x15ba02dc6b500a3 0x1504275405d8a82 0x1b62a084f080d7 0xa5a03ac54109e5))) (q (q (w 0x150427240858a82 0x2562a084e8811b 0x45204bc5411251 0x15044cf40a78a82) (w 0x2ee2a08996816b 0x264a064c5410f65 0x150404e40e58a82 0x39e2a08136813b)) (q (w 0x12077c5410ca9 0x150441940058a82 0xe2a0800281f3 0xf2a07dc5411139) (w 0x157c27f40fd8a82 0x38c38c41158a52 0xa24122819a81c7 0x156c29880cd026f)))))) (q (q (q (q (q (w 0x4ee2a284db09f6 0x4f603e84c90acd 0x241a0a0c3e10ac9 0x1c2c2ab41438f8a) (w 0x884152414d8a02 0x1514244837e82bb 0x8ac03b841109fe 0x5ae16a81f080ef)) (q (w 0x1c54139823109d9 0x4e42a989230b82 0x5de04684ec82eb 0x5e6124801b0495) (w 0x60630886e31011 0x19aa0c3c54309b5 0x53c48341898e0a 0x6de0fa847e829f))) (q (q (w 0x6e62cd87430de5 0x136a0e7c055120d 0x55c06441e181ce 0x13f412585d902a6) (w 0xd9410841ef89b6 0x25604a856883e7 0x6ac0d6814902fd 0x5fe075896a8293)) (q (w 0x1fb20fac6190385 0x2da0fec80b01c2 0x7f44b580e10fda 0x7f649a8906816f) (w 0x241a0ffc041120d 0xf0c2cb42078382 0x1384363896a841f 0x1fb205bc0b70666)))) (q (q (q (w 0x11f41c740f581ea 0x20344834217871a 0x1ac2b682da8463 0x240058350848b) (w 0x6c00e81f08013 0x92e0dd89068017 0x241a0b1c163120d 0x9ac1b342538fc2)) (q (w 0xa3e158890684df 0x51e0a3827903b5 0x13fa14bc00b0199 0x1d1c48342a19236) (w 0xaf640889068563 0xafe11081af0e29 0x57a163c6f50d3d 0x6ec097415f84fa))) (q (q (w 0x16dc0c48774825f 0x57c45d41898a7a 0x1d3409c85530576 0x3fc0cf415f8a7a) (w 0xb1c2b341bb8202 0x263c2a284fb0cc6 0xb3e2b3858a8593 0x24520a4c14908fd)) (q (w 0x266408f42d580fa 0xffc03a8592823f 0xb6e491892685b3 0x1b2a0d4c1a9120d) (w 0x6dc0a442dd936a 0x33403880270252 0x5262a284fb0aca 0xe1445d41b7858e))))) (q (q (q (q (w 0x1ae4307866285df 0x6dc26d855b0ce6 0x241c16382ea85e3 0xd54030869c858f) (w 0x1bac45282b90802 0xbe6200812900aa 0xb1e4bd82f1058d 0x181a178c07107e5)) (q (w 0x138416340eb81d6 0x210c4878320858f 0xc5e377850f0e9a 0xc5a0dcc26b0371) (w 0xbc604d826b05e2 0xc6a18bc0270889 0x263c37f82d30df6 0x1c4013802b088e))) (q (q (w 0x14f42fc86950f12 0xbcc483409b8136 0xb1c06284170292 0x241c04d867285e7) (w 0x26e27082f3036e 0x19bc349860f0cb9 0x19e410a8490836f 0x17e418b8694842b)) (q (w 0x85646f8391042a 0x244c29f88f306d1 0x8544c782c9068e 0x13ec2be855b036e) (w 0xb1c04d854509b6 0x176c17889068137 0x85617d87b6836f 0x6dc32e82930c05)))) (q (q (q (w 0x314337841704d6 0x6dc4334293858e 0x237c44788f0836f 0x21340388842858f) (w 0xb1c191834d1236 0x219c27088df0d82 0x26e0db82930136 0x198c114807d1085)) (q (w 0x6dc4c784e10d72 0x1a7a04dc09b10ce 0xa9204dc09b09c2 0x31441841b784d6) (w 0x842d5409b8136 0x8619880410382 0x1061758149120d 0x7440e1827f09fd))) (q (q (w 0x70603685368293 0xbba04dc09b00b5 0x64c2ec41c38ab6 0x39416d82ba8527) (w 0xe401a86870c92 0x248c2828596858f 0x6cc0d8826b0942 0x156c16381bb026e)) (q (w 0x4e42e684db0a62 0x9ac14982ba826f 0x70c4838137019a 0x136c28a86730d72) (w 0x1dc407e41378896 0x2442aa8363058a 0x183c484868d0f46 0x144c13584a10372))))))) (q (q (q (q (q (q (w 0x19cc35686b90cc6 0x3f604d83ab026e 0x4de090801b033d 0x1020dcc4010431) (w 0x6e404d41c3811e 0x39411689268373 0xbac09d82a500f6 0xa92072c0390a56)) (q (w 0x241c17c813b8a26 0xf9c4c7826b01ca 0x192c33980fd0136 0x1a1435a86b90d5a) (w 0x23c022865281cb 0x241c06285f70552 0x9c1518722808b 0x7e418c83950c26))) (q (q (w 0xb8c02a80450662 0x19e413584ad131e 0x277403287f080ab 0x189a032c1290ede) (w 0x9c159863307aa 0xcc40fc8319115a 0x1b9437c8065008a 0x15411088bb0aa6)) (q (w 0x116171867904d6 0x19cc135820f1171 0x39404d82e3008a 0x1d82022c09b0046) (w 0x144c256898f00fa 0x26c07286730cc6 0x39433e86b5008a 0x1561ce80458136)))) (q (q (q (w 0xf0c1e886190b2d 0x1940e183be80cb 0x8cc11a40658cde 0xe34048896b00e2) (w 0x134c15a861f0c32 0x22e404d856b07a2 0x26c022805500ca 0xb84216877880ab)) (q (w 0x15604d804500aa 0x102072c4e10089 0xf44347861f0122 0x1b6c03288b90136) (w 0x10604d804501ca 0x352032c0e50ced 0x4a422d81a7057e 0x275c29540919312))) (q (q (w 0x1544c78091120e 0x394347804101ca 0x8a444d82588083 0x1b6c03280451226) (w 0x6e4020c04101ca 0x10043eb849880ab 0x244c114824280cb 0xb5427086770db6)) (q (w 0x15420082ff131e 0x106022809b0082 0x22b42b584a311c1 0x26c022804105c6) (w 0x5fc06283330083 0x1c408a40418082 0xd5c1c88229109a 0x342022c8df122a))))) (q (q (q (q (w 0x1561e683cf09a6 0x237c02a83a50e2d 0x114408585dc80ab 0x14fc21983430892) (w 0x25dc088826d05ca 0x13fc2be84f70392 0xe4403e85450a5a 0x26e435869e8123)) (q (w 0x1ae413587bd0549 0xa92062c4e10ce6 0x1b6c33b826b0dbe 0x1702062c0c501a3) (w 0x24ac0ba40d584e6 0x248c01880b5011a 0xa22046c1390aa6 0x7412240e59256))) (q (q (w 0x1ec186830f05da 0x4561e885e681fb 0x5d6207840d09a9 0x3140bf897b0189) (w 0x39a0dcc4dd02ff 0x1ad20e1c5310376 0x137401141b98372 0x8661378610841f)) (q (w 0x106446f83a10b19 0x44447385e4845b 0x1de03b86008467 0x124c24783610691) (w 0x91608282d88487 0x13dc22687570425 0x25415642598a5a 0x149a04ac07d00f2)))) (q (q (q (w 0x175400d817300da 0x31e03c80c70622 0x26f20b9c89b0ac9 0x1ac2043c07f010e) (w 0x8ac2d3426d8622 0x8b2137c6ab0c0e 0x258c0f8422d874e 0x14b42dc84930686)) (q (w 0x1e3c3dc89548513 0x19e2149c62d0c7a 0x1de4c7867100ee 0x1220b4c169120d) (w 0x69c4834049831e 0x6ae0d58906834f 0x241a0dfc1bf120d 0x4a448341ad835a))) (q (q (w 0xf601e89068253 0x241a0d2c1a5120d 0x68c48340438086 0x49609289068347) (w 0x241a0d0c1a1120d 0x1e3448342a98fd6 0xad60c7877c855b 0x241a15dc805120d)) (q (w 0x1dec48342bf8672 0xb263a48906858f 0x241a16ac7db120d 0x1f244834237846e) (w 0xb6e3f3890685b3 0x241a170c9ad120d 0x63c4ed42e5934e 0xbbe4f1890685db)))))) (q (q (q (q (q (w 0x241a178c9e1120d 0x63c2e441db83b6 0xbe60c7839e85e7 0x241a17dc62f120d) (w 0x21dc48342ff931a 0xc3e49b8906861b 0x241a18bc91f120d 0x1624483426984d2)) (q (w 0x3c607889068633 0x1ea218fc7fb120d 0x1e9c4834321831e 0xc964b389068647) (w 0x241a0ebc1d7120d 0x250448343358c36 0xcfe41589068673 0x241a1a9c7d5120d))) (q (q (w 0x1cd44834355900e 0x5c60b8890686af 0x241a1b0c871120d 0xf6c48340e981d2) (w 0x4be097890686c7 0x19ea02cc059120d 0x1ba44834369831e 0xdb6237890686d7)) (q (w 0x241a145c28b120d 0x4ac4834305860a 0x51e0a389068257 0x5b21b7c6dd120d) (w 0x424483416d831e 0x9601289068213 0x241a0c7c259120d 0x2dc4c740218042)))) (q (q (q (w 0x1de05b807684b3 0x1902119c2a30465 0x5fc31b437182fe 0x166412288ae86e7) (w 0x6dc33942458a5a 0x1b2406b41b78452 0x7bc06bc08f048e 0x1cf4108807100fe)) (q (w 0x6cc26d85430236 0xbfa0f7c229050a 0x384174880b013e 0x1ac413581ef048f) (w 0x38412c86730d5a 0xdce35c8373036e 0x8321bfc17f0dfa 0x13841b94381884e))) (q (q (w 0x4e42a983930707 0x38411843858406 0x962118c37f070a 0x15142be83850302) (w 0x6061b984e10462 0x7444b4837909cd 0x136c2a182910cee 0x662118c52d0b72)) (q (w 0x1fcc33b82850482 0x150c08d820d0a62 0xfc39d419989b6 0x55c122868e8483) (w 0x90433b80d7110e 0x844038807f0332 0xdfc1b9811b041a 0x8c426d854301c2))))) (q (q (q (q (w 0x9640c0844b0452 0xdcc27086d1070a 0x123a06bc3830db6 0x57c0abc40f0812) (w 0x19da0afc52d0b72 0xbfc17441818432 0x57e0e8815e8333 0xa2a10cc58101ad)) (q (w 0xce2118c22700e6 0x1194236424183fe 0x916231845f05a6 0x35e06b84dd0431) (w 0xf4405187e50779 0x3fc08f40f781ee 0x15341338265026a 0x136c2a182a50e2a))) (q (q (w 0x74429685b902ae 0x112c0af8676823f 0x35c0208640826b 0x96428d86088433) (w 0x4d433986b903a2 0x99e03b813484cb 0x13fc04fc09f038d 0x272142c1d10452)) (q (w 0x52410988250022 0x26f41fd8591013e 0xa1432886ab068e 0x96420c844b01ee) (w 0x14b42dc84db0a86 0xb54096401183a2 0x74411484ff00e2 0x4d406b80110b8a)))) (q (q (q (w 0x4613382650432 0x4406b804106f9 0x19cc225815e813b 0x4204ec09d048e) (w 0xe4a008c09d09c2 0x27610181390aa6 0x93c140819701dd 0x3fc430808f0a8e)) (q (w 0x16e4038854d02ae 0x136c29684ff0a86 0x1dc04e409f83a2 0x13f40c8873e80ef) (w 0x3be135855b0a86 0x1904114809f00ed 0x27406b80410022 0x84c08c806c80ef))) (q (q (w 0x23c0a981c7020e 0x13f42a3824902f2 0x9fc11282230a86 0x1b2c0e8809f09b6) (w 0x27403b86790ca2 0x4406b80410c82 0x2760db86b880ef 0x3de04e84e100ed)) (q (w 0x3fe03f81190425 0x4d6114809f0c6d 0x88c0bc815302ed 0x27c1358575044a) (w 0x55c09a86450ca2 0x150c27e85b901fe 0x74412c84db0a5a 0x4406b80410ce6))))))))) (q (q (q (q (q (q (q (q (w 0x3bc26d401181ee 0x1dc27080108083 0x6944a387808023 0xdec3d8806301be) (w 0x1f5c20a810f06d6 0x100415f82db005e 0x138c20a810c805f 0x1172017c401005e)) (q (w 0x196086806506ba 0x1de00880d7013a 0x136c29485430701 0x44421b87c281df) (w 0xe5420080ef0bca 0x35c03b80b70452 0x4403286b90022 0x6e4320401181ae))) (q (q (w 0x1de05682c680cb 0x4426f85a30021 0x23c05181f48023 0x1c404781488147) (w 0x2b607080dd01b6 0x71a01dc03b0da1 0xa4c051c9690146 0x150c101817f0a5e)) (q (w 0x19dc29685b909b6 0x1ad426f80110302 0x2dc101818881af 0x35e008818101ae) (w 0x962077c03d05d1 0x113c04340f784de 0x93c0a486ff003e 0x17444de85450b0a)))) (q (q (q (w 0x14b42dc8259068e 0x23c0e382a0803f 0x150c10180f7003e 0x47a00fc1d109b6) (w 0x35c33b84190e06 0x2b207bc841010f 0x7a056c67301de 0x1064101852f0146)) (q (w 0x3dc26d854301ae 0x2b426f8677010e 0x15d200fc08701ee 0x19dc0e886d502b2) (w 0x50a00fc011003e 0x1902043c0710ff2 0x372051c17f005a 0x38400880ef010e))) (q (q (w 0x35e08c8210815b 0xdc206ec2331011 0x21a07bc6b509be 0x3dc35a82d5007a) (w 0xfbc00884db0a86 0x137c0c082030a5e 0x1fc06b40878d6a 0xff400580c900ff)) (q (w 0x6c40d989270a32 0x4c42ba81ef0ebe 0x270c36d826b040a 0xdc429786c30daa) (w 0x38433b801f0406 0x136c32784fd0a86 0x21c008818104b2 0x9fc2da401f8b02))))) (q (q (q (q (w 0x10fa043c09f03a2 0x6c4390409f9146 0xa414b40c982aa 0x19d2014c4db0a2a) (w 0x154c143871504e2 0x35e29685990272 0x7a07fc2251349 0x6cc277411f89c2)) (q (w 0xa1c38a820d04e2 0x136c2a181390aa6 0x2b63e380ac826b 0x47c00f84dd06e5) (w 0x7c270809c823f 0x7c0bf837c813b 0x150c27080ac8287 0x50c00f84db013a))) (q (q (w 0x8ac06e8470815b 0x15142be84db0a86 0x50e2d7816481bb 0xff4005807f01f5) (w 0x40c27a859300ff 0x6c40d9875f02ea 0x81413585750262 0x8a433981590082)) (q (w 0x4e42e6811f0832 0x96426d84fd0a86 0x27400886b3015a 0x1d7c28c807e8083) (w 0x249c14181b10366 0x8141358131010e 0x1b2c32286511382 0x106435980410cf2)))) (q (q (q (w 0x13f42a1817f023e 0x27412c801109b6 0x137400f84e1015a 0x20403b4011803e) (w 0x1060778438803f 0x190203bc0170d69 0x21ca03fc17f06fa 0x202a043c84d0442)) (q (w 0x19204ec0e10ed2 0x137c0684065805a 0x27448a406580ca 0x28c07b84df0022) (w 0x137403f406580ca 0x1da448a407f80ca 0x202c070807f0022 0x1374062806509c2))) (q (q (w 0x19611f801180ca 0x1fe00882e30b65 0x1fa04ec0f10021 0x4417182bd080a) (w 0x28e19f801080ff 0xb9a056c263069d 0x316008826100d2 0x42068c1d90021)) (q (w 0x59c00840ef84ee 0x3de0b4801081e3 0x4207dc1e50021 0x2a400840b18162) (w 0x2be05780108153 0x4208fc2570021 0x2ac00840a18142 0x29605280108157)))))) (q (q (q (q (q (w 0x42098c25b0021 0x974008414984be 0x566130801082a7 0x74a0afc06502c1) (w 0x58c008416180ca 0x596128801082c7 0x420b3c2790021 0x126c008416984aa)) (q (w 0x5fe41f801082f3 0x420c0c7e90021 0x147c0084189837a 0x65e2eb80108323) (w 0x420dbc0650fdd 0x1a4400841b98576 0x71e0328874837b 0x420e8c2530021))) (q (q (w 0x1b3400841d38f5a 0x796378801083b3 0x420f7c7250021 0x215400841f58e62) (w 0x84e0328984840b 0x4210cc7650021 0xb6400842218ed6 0x8ce4c380108457)) (q (w 0x4211fc79d0021 0xbb4008424785ca 0x93e4e880108493 0x42128c7a10021) (w 0xe8c008425385e2 0x95e1d6801084ab 0x420edc1db0021 0xbcc008425b8bc2)))) (q (q (q (w 0x97e17c801084bb 0x42130c8c30021 0x1e640084265904e 0x9ae186801084cf) (w 0x42137c30f0021 0x9a40084277862e 0x9e61e2801084d3 0x4213fc06505ad)) (q (w 0x20a40084281863e 0xa1e1908010850b 0x42145c2b10021 0x12c00842918bfa) (w 0x75e0eb80108097 0x42149c60b0021 0x13c00842978ee6 0x2fe05f8010809f))) (q (q (w 0x42150c7330021 0x2114008421d843a 0xe03280028563 0x4215dc3550021) (w 0x20d400842bd86ae 0x5c60b8801085ab 0x42157c2af0021 0x24b400842d786c2)) (q (w 0x3a6074801085b3 0x42171c75d0021 0x1a0c008412f825e 0x16602c801085cb) (w 0x420a5c14b0021 0xc1400842e98b2a 0x77e0ef801085db 0x420a3c1470021))))) (q (q (q (q (w 0xdbc00842f18fc6 0xa3e147801085e7 0x520eac1d50021 0x12bc008401580ca) (w 0x4624b801085f3 0x4d2063c065018d 0xaa4087406580ca 0x74616c81d1026b)) (q (w 0x54a154c0b102b1 0x255c24642ff815a 0x2c417f43059006 0x18dc03e818e85ff) (w 0xcd40c6898f0cc6 0x3441028181101e 0x724011806100d2 0x59617f8165023e))) (q (q (w 0x63635987910511 0x15a0c7c7010da5 0x15e13d80bd0172 0x15c19b83d30579) (w 0x43c0c081a7028a 0xb640238069066a 0xaa4058828f04de 0x1fc0b28023025e)) (q (w 0xbec189810880af 0x43c09a83c1101e 0xb640ac8069066a 0x8c058812f018a) (w 0x83c199805702ca 0x984149824e80af 0xa403d81c080ff 0x1a5c22682a5038e)))) (q (q (q (w 0x1acc3c8818d0bde 0x6ac01386370c96 0xa6183804b0482 0xa4149827f04cd) (w 0x1fc128826302a2 0x8c17682b102c6 0x7fc170402980ae 0xa419484a904f2)) (q (w 0x1702014c05704a2 0xa40d782070952 0x8c02b825104c6 0x98c0ae88728047) (w 0xa617682e704a2 0x2c402b80230666 0x15e0e481528047 0xa3a03fc59f0c55))) (q (q (w 0x32c067808f004e 0xa2c2a986e5049a 0x18dc26e86630a26 0x7f425440bd8d6a) (w 0x2f607b86b5017a 0xa2a067c4050371 0x137428984db0ab6 0x294051412f8d6a)) (q (w 0x2f4067812f0652 0x15c24740bd8046 0x75405287910942 0x1ae409d82630ab2) (w 0x2f426e852d0b72 0xaea05ec3330d6a 0xd1c34b412f880a 0x207c3cd8965048a))))))) (q (q (q (q (q (q (w 0x4c4131812f05de 0x2f412981df014a 0x1a7c202828101ee 0xb2c1b6412f8046) (w 0x86c10c81fb0e82 0xc1c271805f00ce 0x12c0f1826503de 0x2f401180f7025e)) (q (w 0xf1c233808a825f 0xd140b08535010a 0x248c2bc848f0582 0x136c2ad82030942) (w 0x155c38581390b7e 0x1ab4358852d0b72 0x2163c886b30d3e 0x1e4404280f304b1))) (q (q (w 0x8c097869f0d72 0x4bc20182d5017a 0x137404e4023817a 0xaf2011c0bd0046) (w 0x18439680d90172 0x9a413b826f00d2 0xb4c2394085815e 0x4ec1318205032e)) (q (w 0x101404286b10d66 0xc6438840b98046 0x2bc04280b901c2 0xbca042c023080a) (w 0x8dc05cc0cf0086 0x2f60118059010a 0xa9c044834702f5 0x1ac434f86b30d0a)))) (q (q (q (w 0x14b42bd85b90cc6 0x21405c898f017a 0x28a042c02300b2 0x22604280230156) (w 0x2242018085055d 0x2260708198810b 0x8c057801f0051 0xe541ee401f810a)) (q (w 0x1a5c0db82c700e2 0x164183804b0d3e 0x107c25a85788053 0xfe438583470bbe) (w 0x100c359855705aa 0x1a5c35882a70d3e 0x28c0db82528147 0x7c01486b90d0a))) (q (q (w 0x7e042802300b2 0x21400f80e10081 0x52200fc5a30046 0x14400f4023815a) (w 0x191200fc01f09c2 0x212430a402980fe 0x25da020c6450606 0x1c2b240859236)) (q (w 0x1e2a284fb019a 0x28e11f835d0aa1 0xa42057c05109c5 0x237c16882f1099a) (w 0x2f603786368173 0x33e0d580270316 0x4be37982290e89 0x33c08886370d72))))) (q (q (q (q (w 0x68442c40cf84c6 0x33c3314131803e 0x4c427080cf931e 0x2bc07b84070172) (w 0x6941954131803e 0x4d607b82b70ea6 0x1f411487950469 0xd1c049813c8277)) (q (w 0xa8c09d86ab0c4e 0x33c31b81a30656 0xb6c08782330cc6 0x4d44c7826302c6) (w 0x4c427080f7080e 0x344057801f02a6 0x2bc00f82db021e 0x33e07b840702c6))) (q (q (w 0x1ec435c8111025d 0x98c2e78663080e 0xd64270898f01ee 0x33c057801f05ce) (w 0x13842f140cf81ee 0x98c06780ef0223 0x101c16d810f02a6 0x58c00f80af01ee)) (q (w 0x185c049816e819f 0x18ac334865d0cc2 0xb6c068810e8127 0x58c00f80af080e) (w 0x3aa067c0f7019e 0x8cc08740d1851a 0x33c270832905b6 0x7c07b8163080e)))) (q (q (q (w 0x2f44c740cf815e 0x10ac1c783290cc6 0xbe41b182bf09c2 0x1a40308263021e) (w 0x9dc13782d9004e 0x2bc1918171051e 0x198a034c0cf003e 0x1e8a097c98f0276)) (q (w 0x18d43dc86150792 0x2f4331413183d2 0x9c05c898f09c2 0x5240e880e904c6) (w 0x44205cc407018a 0xb64131810f02ce 0x2bc05c83230292 0x2e603480cf003e))) (q (q (w 0x8434480c501a1 0x1acc19484a90e12 0x2e4070825909c2 0x1a605780cf00d2) (w 0xd6c46f812308a1 0xabc0a380e28173 0x1efc33140bd84c6 0xa7c45384510686)) (q (w 0x9c15183150212 0x2f40958443055a 0x2e44c780f709c2 0xb9407d86370146) (w 0x2bc00f806909c2 0x1a407b86a30147 0x8041ad84508173 0x1204026814e817b)))))) (q (q (q (q (q (w 0x229c14f82fd0472 0x6fc023835b08a2 0x2f4087812b0886 0x54c0b180af003e) (w 0x1ae2026c0f700d2 0x120205ec09310de 0xa6442380c585fa 0x110c0df82ad0572)) (q (w 0x2f4077810f024a 0x54c13180b9009a 0x3dc057801f09c2 0x3aa026c0a302c6) (w 0x1a2435183f702d6 0x3bc3848021076e 0x3840e586b30952 0x3dc07d8153009a))) (q (q (w 0x2bc03484e102a2 0xf92010c0690312 0x187c0a086350792 0x23fc4c780a50162) (w 0x23c07b8407003e 0x2c4010404d8042 0x19040b986b480d3 0x17c033838b0906)) (q (w 0xeca051c021011e 0x1a4051898f059e 0x1342a284fb0b0a 0x13607b8021011e) (w 0x134051c0a50395 0xebc34f404d8042 0x198c2b3850f0f12 0x138431b898f0f36)))) (q (q (q (w 0x23c00f8135014a 0x13407b84070042 0x1e6c04d40af80d2 0x23c27080a50137) (w 0x1a402680f70042 0x29419440af815e 0x8402680af09c2 0x154c0ea86f2809b)) (q (w 0x16b2057c5670dca 0x2bc28786ab04ea 0x7a43d240af8ace 0x263c24f8663015e) (w 0x24040de861f0f36 0x16c27082550162 0x8408f8169011e 0x1902057c01f009a))) (q (q (w 0x2e64c7866b0f06 0x190426d82310125 0xe3c21584e312d6 0x95424e805f00ce) (w 0x3dc01081690162 0x2e402680af003e 0x95205cc021011e 0x26c026802102d2)) (q (w 0x2bc05c84e100d2 0x26e07b8021011e 0x13404d82550395 0xe3a026c02102d2) (w 0x95a04dc05f00ce 0x13426d855b0a5e 0x2e6480801e815f 0x2f6270812f0261))))) (q (q (q (q (w 0x29413580cf84c6 0x8407480b10172 0x11a05cc04d015e 0x24f40d681a7040e) (w 0x62a023c1b90136 0x2941358263017a 0x2bc05c8069008e 0x642023c021009a)) (q (w 0x2bc07480b1019e 0x7c0268901014a 0x98c0c8409b8042 0x62c052809310de) (w 0x26c023804d0042 0x28c010404780d2 0x28c0574047808e 0x1bc33140698042))) (q (q (w 0x10ac1c785cf131e 0x127402f806704c6 0x6a40c880270316 0x7c03484e1034e) (w 0x17e010804d008e 0x7740bf806708a1 0xc8c02f824b021e 0x134023801f00d2)) (q (w 0x8601080a30042 0xae414d88a701a5 0xa140e9810f0542 0x12c18381f502f2) (w 0x4a40f1839b02c6 0x13604e8020808f 0x43c10e81f703c9 0x58c2038853085e)))) (q (q (q (w 0x84026812901ee 0x8ac42c405f803e 0x69c0eb824b064a 0x84026812900be) (w 0xd4c023404d803e 0x78c0e781d905ae 0xa7400f8021009a 0x91a023c0ab0043)) (q (w 0x59c096403d807a 0xb4010404d8292 0x52c0b1802280bf 0xf426e804d00b2) (w 0x7c0a58163008e 0x8e02f802100b2 0xa6442380c50021 0x6fc15680430572))) (q (q (w 0x43c092812b0886 0x1374017805902c6 0x17c010801f0046 0xbc0558188805f) (w 0x76a017c0230042 0x1374017810b015a 0x1384044805f0046 0x84055805f0042)) (q (w 0x94c02184128047 0x52c0b180470592 0x8c094802100b2 0x840118025003e) (w 0xdd4320401f803e 0x25da011c01f0043 0x245432083df0a5e 0x14b427b802304b2)))))))) (q (q (q (q (q (q (w 0x31c0664023803e 0x2cc1094025889a 0x1a9404b8106805f 0x734111820c807b) (w 0x170413982128087 0x1ac05a85251256 0x112c01280350062 0x1d5436186410c9e)) (q (w 0x3fc06b40478aae 0x13601d86d50192 0x1c2c27b8043008e 0x155c29684fb0eaa) (w 0x19ac36883df0a8a 0x12cc00f864f0d86 0x92011c8410046 0x1d542a284fb0376))) (q (q (w 0x41404640258aae 0xa8c21184250816 0x155c3858071042e 0x84401a80270236) (w 0x46c22580251236 0x16600f852d09ee 0x167c49380bb0421 0x26ec34386490086)) (q (w 0xc401c852d09ee 0x164042898e80bf 0x46c29684f700be 0x16600f844b004a) (w 0x2d4386892b01a9 0xcc418e82a3084a 0x1a4c2fb80430266 0x1643658651103a)))) (q (q (q (w 0xd401c80310056 0x7c08d8025004e 0x8c20280bf0896 0x14b427b85570e16) (w 0x16616281428087 0x1bcc09984910972 0x1b4c35e84a10452 0x16fc021864d0d76)) (q (w 0x8c05f81390aa6 0x16425d4043880a 0x154c2df86f30972 0x15c39e40598452) (w 0xa94296826309ee 0x18f432283030236 0x26ea021c01f0086 0x12e433087af0fe2))) (q (q (w 0x106c20e8097003a 0x1994323811d014e 0x6c0af401d8cda 0x123c1a1801d033e) (w 0x148c29981610a12 0x70c0d8892b124e 0x1994323844b019a 0x15142b984fb09b6)) (q (w 0x155c3aa81390b7e 0x23200ec52d0b72 0x248c00e8069806a 0x19b44ab81390aa6) (w 0x191c33286670c56 0x41a00ec01f0086 0x26fc03681170816 0x1e40ad815507f2))))) (q (q (q (q (w 0x11340dd8311004a 0xddc2ab870b0eaa 0x10e29684f70236 0x4fc0ad80751335) (w 0x11342ea831100f2 0x155c385811b0842 0x1be20584b880d7 0x4e42df8229011a)) (q (w 0x40c02180350942 0x14b427b8229041a 0x279c34940438236 0x17dc15180270072) (w 0x1b5c07c854f00d6 0x10c3658651031e 0x162021c5570e16 0x1b4c250859f0366))) (q (q (w 0x4e4021864d0d76 0x640bb406b803e 0xc9c0f8800908d2 0x7a410840098622) (w 0xddc004805d001e 0x1e3c08d81170a9e 0x18e431e86450c7e 0x155c385806b0c52)) (q (w 0x2600f852d09ee 0x165c26a82f50479 0xd4200cc00303d6 0x2c00c811d001e) (w 0x151427d844d019a 0x14b42dc848f0b9a 0x16fc2ab870b0582 0x2449840198272)))) (q (q (q (w 0x1bea00ec023003a 0x7c035c31d067a 0x55404f4079804e 0x2162ea8311027e) (w 0xb0c09f80751045 0xd440a6819d001e 0x8c26e801c80eb 0x11a00ec0231062)) (q (w 0x1b442a284fb0236 0x19ac00f801d03ce 0x11e0a882d88047 0x132044c2c30129) (w 0x84259864f0d86 0x1c2c3aa81e70236 0x8c33586d10aae 0x1522010c01d003e))) (q (q (w 0x1d540cd40238236 0x194c01e404d8aae 0x9c139868b0196 0x13ec08c81130412) (w 0x152402685c107da 0x740f3801f0a8a 0xf631e86bb0c9a 0x33410580970485)) (q (w 0x4640ca844d0876 0x16e42a284fb0aba 0x2d40cf40938a5a 0xfec2ab87550126) (w 0xf449589270a32 0x112c00e81e7003e 0xf631e86bb0c9a 0x1cc3da81930899)))))) (q (q (q (q (q (w 0x18f400f803d0c1a 0x24e26e8020807b 0x89413986cb005d 0x40438a85c10b3e) (w 0x155c3aa811b0046 0x1a4a017c01f0896 0x1094151807900be 0xbc0d981b10e1a)) (q (w 0xe4018802b0126 0x740f38025006a 0x1c2c08d844b0042 0xbe00f803d0aae) (w 0x15a01ac8c70e29 0x1914020873d01de 0x46c00e802f0126 0x14b427b81390aa6))) (q (q (w 0xbe48a801f007a 0xbc01084dd0011 0xb4c47c82d88013 0x130c2f583310636) (w 0x18ac2ab85a9004e 0x255c00c403d8cd2 0xf426e866d060a 0x1994323852d0b72)) (q (w 0x19a4401862b0cce 0x7c010802f0012 0x864188009803a 0x22011c0470045) (w 0x8c48a402f9302 0x76017801f003a 0x245412c828312ed 0x74320852d09ee)))) (q (q (q (w 0x2448a802f0236 0x32a004c01f0042 0x23c260401d8c0a 0x5f407240218012) (w 0x2943118839016a 0x17cc19881f90d4a 0x79c01080270056 0x1a2c35d864d0896)) (q (w 0x24047801f05d6 0x8e25080588043 0x1b4c01186e50039 0x8435e813309ba) (w 0x101405f864d0d76 0x17da00ec009011e 0xac2f485f1011a 0x102404686128043))) (q (q (w 0xc74151854f020a 0x1c26e80210662 0x1c2c2258025004e 0x7c2b280730aae) (w 0x742b280730c06 0x24047801f05d6 0x13e200ec93106fa 0x11dc1d082df0602)) (q (w 0xdd41d380670716 0x334013856500e2 0x151427d8567131e 0x33431d801f011e) (w 0x13ec004808f080a 0x190400f801d0a8a 0x7600e866b003a 0x8604786050ac9))))) (q (q (q (q (w 0xec2a780890841 0x46c2ab870b0c9e 0x8426e8042804b 0x94004801f003a) (w 0x159406680310042 0x13ec004808f05d6 0x8600f801d0a8a 0xc44042811700b9)) (q (w 0xb0c29685b911ba 0x1c2c4df811b06a2 0xcb431b40258aae 0xc0c00782108057) (w 0x18a427b8085004a 0x14b42dc88dd0c72 0x26fc08d83510586 0xc72012c5570e16))) (q (q (w 0x64c01a402b8056 0xac318830908ae 0x1e3c2d48025004e 0x18fc1a882a30aae) (w 0x84320863d0236 0x247200ec01f003a 0x3343328647011a 0x145400e862b000e)) (q (w 0x7c004808f09b6 0x17c0ca859e800f 0x842004c0390d26 0x8240ce401d832a) (w 0xd2c2a1801c8043 0x8a00ec7c709b6 0x9611484a100de 0x18a401481b30045)))) (q (q (q (w 0x8e32281390c72 0xae00f863b0771 0x1132017c05d033d 0x840d9802510ca) (w 0x113409c85bf0832 0x136c298801f0376 0xac26e800909ba 0x1904004c01f000e)) (q (w 0x8426e80228043 0x2400f80070832 0x7c116801c8013 0x8601380070012) (w 0x8e00f858106e9 0xfdc2bc84a10c25 0x13744268343056a 0x1c4039807d131e))) (w 0x24011801f089a 0x25800e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1992482575181083131910),(2,3568508561317665567574710873074544053856681994),(3,1035927980457484320),(4,7600878300369653260320),(5,58830448975883),(8,12617769074),(9,10551893420373096783894),(10,34457595844717575797997599),(11,16107970675),(12,90553546605233253519103581124634417525374320606699534),(14,74960115678673659284865039),(15,46),(16,532369228847195055322155892751),(17,131953609408543),(18,55011954481537115532550158),(20,9150404802556759113758),(22,1966239),(23,6125552649696275702851468731203590),(25,10551947481160811274251),(27,1058466322378367130),(34,69823546725036851175825522),(36,113259362508847),(37,12281856078),(38,26391433527310),(39,100615649935474),(40,1966305),(41,93696215596118192817561625),(42,8523409192380924551282),(44,8356652373256607631698277924356128),(45,240),(50,2312442299751138332531257260654624),(52,36573695603845150777008143),(53,596749668152340649559755718671),(54,222653386407942),(58,411081039993172492321773273191351542988810),(59,1966195),(63,6715326478095076294686),(67,8523364149785433129017),(69,66528171884636),(70,299611714386699475165250707462),(72,41210936219631158473945051550911488031),(80,10671595675),(83,31133529438104465258635274),(84,14698127515),(85,1302683),(86,136352126910496),(88,1794203),(91,1761313),(96,74961665939336812754042967),(97,1040418382992457758),(102,1288047087694594062),(110,8522940745993075220505),(115,1072086298937728802744458010638),(118,10604380193),(120,15772000427),(121,544998783407841367),(122,118208171581585),(126,3724368744993824620565539639631365104503808014),(134,1058472921126355058),(135,12081004712),(138,123709756252274),(144,10847144912192706764806),(155,50184320121860138040179832348880232454),(156,413),(161,31738066351074601834184738),(164,12617859226),(171,203417369485362),(172,11946770586),(175,1342130966025822218),(176,168228903354419),(182,927842139223859247),(186,25502195772),(193,8302025743848803926161),(194,16644972664),(195,311),(199,9150639029324633497699),(221,166029410197518),(227,168229104672791),(229,10604478497),(233,12416622746),(239,1499315),(240,30224916589484681816432654),(241,12282388594),(242,1540247),(246,130872971697813208642543630),(249,767592345856524642559080128534),(266,8634071641874446803142),(272,124257230577778),(279,25841274978329),(281,1482909),(285,30789479956497),(292,126458267099183),(294,123148993552407),(296,12617965722),(300,704545),(301,98967993155738),(302,128654807089199),(303,128653196148783),(310,8486511110462648958990),(323,128657558978607),(329,101716369662106),(331,103364764582030),(334,249),(338,4026990624),(343,16644849778),(344,14698340522),(358,8634058129426230091926),(366,206724829847640),(369,120408470012063),(372,1058466873409642653),(373,355810211233259546),(379,1035928531555762223),(389,123151141232663),(409,15033679905),(416,123154966388783),(420,1522266157846528083),(422,118211795902578),(434,1035951071811723303),(435,32989040082969),(436,71032915266509249379713071),(442,9150666024529219026975),(446,16174530590),(458,136354475982937),(477,109411771653782901061181479),(491,123709890822301),(496,117659959279639),(500,1117005965138223182),(502,6714970653592272502815),(512,129208120270962),(546,1040449725315268631),(550,17594266599438),(584,66528171720760),(588,1017933926604423282),(595,4464639043075850993704),(621,432),(627,1666398390298755122),(637,3514655),(640,13208386729564038815782),(650,3547423),(651,32947139636544433371283490),(656,3186983),(657,3186987),(661,355810211233259542),(662,420),(664,3547439),(665,3186995),(670,416),(673,3547447),(674,428),(684,15033663549),(685,3547457),(686,3318099),(697,3514703),(700,63779392733266),(716,3449191),(722,3416427),(732,3449203),(736,4026925088),(743,9150404802557564420126),(754,66527433523256),(811,287),(813,1058472920589369458),(815,1117010367546597430),(844,1666451723256750181),(848,136350046027809),(851,123157517303855),(866,1666398390298886194),(892,86446867058562757462065183),(917,16174923854),(940,103916131229846),(965,1058472920119394418),(968,1053968771675218019),(983,12322780866295170981919),(999,1116979574979878942),(1007,120410617757855),(1029,15033663521),(1048,16174530593),(1056,16107421729),(1062,1040449725517127830),(1063,8265073678116346609697),(1081,14161477815),(1087,544983388365463574),(1135,127008090284239),(1158,100616052662426),(1162,1490998),(1165,16644489273),(1169,175929981050912),(1171,14315123789751940145186),(1173,14905419600110645796898),(1211,11437373169657520111647),(1216,126454441230369),(1223,1753174),(1230,213862125977699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2400384450041 0x7400f4007804e 0x1c4c7807d09ba 0x1904003c023004a) (w 0x24003837c8013 0x7b42954007922a 0x43a004c03909b6 0x5640e9812701e2)) (q (w 0x15e200ec21b043e 0x48401740198032 0x860d989270a42 0x123a011c4dd00ed) (w 0x248c2508927133a 0x740e481570d72 0x16e4038808f0376 0xbac004855b0a62))) (q (q (w 0x106426d852d0a56 0x4da00ec44b0072 0x24ac493806d0a42 0x7a012c1bb0366) (w 0x113c247401d803a 0x340b087af033e 0x249c0108533001e 0x128435686b3001f)) (q (w 0x106410186b91246 0x16e42ad85450ae6 0x14c40dd852b0a5a 0x74004803909b6) (w 0x760038023003e 0x34010c15f033d 0x249c01285230002 0x138400e40018362)))) (q (q (q (w 0x15cc007400d80ee 0x6ec29685b90a8a 0x3e01c84db0a62 0x1caa00ec0690899) (w 0x2006c077001a 0x1aec36980e71246 0x629881bb0ab6 0x22a015c2a701f9)) (q (w 0xd2414a835f0a2e 0x1574299816109ce 0x6c40d9892b124e 0x248c29881bb01ce) (w 0x9f4004402f8ab6 0xbc20581750972 0x15142b982030056 0x16e409c85cd0b7e))) (q (q (w 0x14c401c81bb0a5a 0x128429582eb09b6 0x29c29180208013 0x6ec07381b1124e) (w 0xaac00140218a62 0x102c2048157083e 0x248c00480330042 0xbac0dd8001030a)) (q (w 0x13ec10180390a56 0x136c298855b0a8a 0x7c29685b90b32 0x106c25b40018896) (w 0x584273848f06f2 0x6c299802f033e 0x39c01089270132 0x14c42a284fb019a))))) (q (q (q (q (w 0x14b42dc81390b7e 0x7426d855b1246 0x1a4c1f480690013 0x434586870c92) (w 0x600f82030896 0x14dc24781c70549 0x29c03684a504e2 0x2c0d88075023a)) (q (w 0x1b5c369818f01ce 0x6ec29685b90d96 0xbac26d85310072 0x3c073401b8a56) (w 0xe40dd86bb0d9e 0x3e29584db0a62 0x6ec00483f90031 0x2625084db0a62))) (q (q (w 0x1404005811d0005 0x102c20486bf02ae 0x1284491800f0012 0xe417581bb0036) (w 0x166426d85310ab6 0x22001c52d0b72 0x1a1c324869300d2 0x3400080030d16)) (q (w 0x1c101801f0046 0xdf403b400180ee 0x77c12e40018002 0x7a001c0b1003e) (w 0x1c4043400b8492 0xe4400f801d0922 0x414362400d91be 0x1ae4006800f8206)))) (q (q (q (w 0x16fc46f839105ba 0x138429685b90272 0x87c0588292801b 0xac40ef80f10436) (w 0x940f040198df2 0x7403d808d019a 0x248c298854509f6 0x3c00dc4db0ab6)) (q (w 0x263c00c86990d72 0x14b427d85b9001a 0x1064101801f0a8a 0x6c34b401989c2) (w 0x14b42dc800f0d32 0x34001818509c2 0x6420c8203003e 0x403b829d000e))) (q (q (w 0x7c37c82f6801b 0x234004401983be 0x74358869700f6 0x1a6410186b9001e) (w 0x64270852d0b72 0x34005854509f6 0x7c0038001053a 0x34005400180ee)) (q (w 0x3cc34b4009800e 0x138435c87910d3e 0x3400080090006 0x614e800700ee) (w 0x6000837d0c82 0x20c400040039082 0x8541fa40018006 0x1e0e284808007)))))) (q (q (q (q (q (w 0x132004c04901b5 0x52414b8151004e 0x202a005c5c104c6 0x3d42ac400d8142) (w 0x3d42ac82a4801f 0x246c04180df0092 0xe5424886b88033 0x7c011891b0032)) (q (w 0xe5406040198002 0x1d6412d401b931e 0x77c128808102da 0x6600c8001003e) (w 0x17ba00ec0ad03c9 0x2c06f81b5007e 0x400f8023003a 0x204000400b8032))) (q (q (w 0x5441a0804c803b 0x77c013803f02b2 0x400f801d01be 0x4055800b0032) (w 0x1104003810e8017 0x116401b82330676 0xb8c40587df01e2 0x7c004806100c6)) (q (w 0x2c07080d900ee 0x2dc00d40078002 0x1c03b84dd0016 0x400580e1121a) (w 0x2041368914800f 0x1c030815902a2 0x36406d8027003e 0x1e000800b01c2)))) (q (q (q (w 0xa1c03b84dd0035 0x7c00580b7000e 0x400580e1121a 0x1e0058001001a) (w 0x2600680e1109d 0x6000800b000e 0x600084e1002d 0x1e0008401055d)) (q (w 0x334038808f009d 0x4025801f0026 0x4025801f0072 0x196c0c1400b8cae) (w 0x2a41e882e90932 0x100407081cb01da 0x192006c001021a 0x88443940138362))) (q (q (w 0x40f184010f16 0x2e0058636802f 0x6634283ed003d 0x7c295824d0cc5) (w 0x1940ca844c8037 0x1924301865d00e6 0x137448d801b0d0e 0x400c81b100b6)) (q (w 0x19200cc333003e 0x18da00dc36704e6 0x138402d40198032 0xccc0058019003b) (w 0x28412f400b803a 0x66000801f1016 0x6a010c02d0015 0x18243318365044e))))) (q (q (q (q (w 0x400f864b0d5a 0x8626e80208037 0x2dc152800f0d4d 0x7c00580211236) (w 0x246c18581f2801f 0x1c26d8543131e 0x245400f8021001e 0x1ae406e8608800f)) (q (w 0x1c00c89150036 0x84007898f072a 0x138402880078016 0x2ac12e4007800e) (w 0x3e00081e3003e 0x78c00b808105ed 0x2c0078001003e 0x11435c4007800e))) (q (q (w 0x426e83070096 0x4003805500b6 0x400a801e8017 0xa941618142801f) (w 0x197c2f2822f10fe 0x191c33285ff0cda 0x2c4c783e1001e 0x12c14e891b003e)) (q (w 0x10640008007060e 0x3e013806a8017 0xb341a684e10751 0x3c2268071109a) (w 0x237c15b823b00b6 0xc1c025801f06d2 0xc4002400f8002 0x197c2a985030a2a)))) (q (q (q (w 0x113432386650bfe 0xf8400a813909b6 0x7c005800f131e 0xc1c025829d1236) (w 0xeea002c001000e 0x169403284d1094e 0x4e429e81b100b2 0x191401485cf045e)) (q (w 0x18e42fd862b0186 0x7c20c80050c52 0xc1c025829d1236 0x6a002c001000e) (w 0x12c00f837509c2 0xa740028001060e 0x4c03f400b800e 0x400f86390c52))) (q (q (w 0x18f4322811b0c56 0x246c002800b0c56 0xc1c025801f053a 0x452002c001000e) (w 0xacc1eb400b8002 0x138404883f50006 0x964070800d0016 0x3b419789150396)) (q (w 0x12c19984df1236 0x140008007060e 0x46c0c389768007 0x96400f80031302) (w 0xccc26f891b122a 0x1c183804b000a 0x61c02940038002 0x17ec3e780dd1302))))))) (q (w 0x245426f86a10006 0x7c00282590666 0x400383070096 0xa9413180108007) (w 0xc1c025891b0002 0x1c001829d0002 0x400e80088003 0x70006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h62 h67 h69 h73 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539080 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1332 82),Z2525,(R Z3924 u76 76)⟩,⟨(R u73 Z550 73),(R u32 Z1620 32),(R Z2908 u119 119),Z4103⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3385,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R Z2195 u59 59),Z3733,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1394,(R (R Z2616 u55 55) u59 59),Z3954⟩,⟨Z647,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2966 62),Z4125⟩,⟨Z941,Z2039,Z3498,Z941⟩,⟨Z1156,Z2252,Z3800,Z1156⟩⟩,⟨⟨Z336,Z1452,Z2679,(R Z3977 u56 56)⟩,⟨Z720,(R u34 Z1801 34),(R u128 Z3110 128),Z4144⟩,⟨(R u82 Z997 82),Z2063,Z3578,(R u82 Z997 82)⟩,⟨Z1218,(R (R Z2328 u111 111) u125 125),Z3859,Z1218⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4040⟩,⟨Z777,Z1886,(R u128 (R u127 Z3298 127) 128),Z777⟩,⟨Z1048,(R u34 Z2125 34),Z3635,Z1048⟩,⟨Z1274,(R u63 Z2398 63),Z3886,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1349,(R u34 (R u18 Z2551 18) 34),(R (R Z3931 u48 48) u76 76)⟩,⟨Z568,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2922,Z4107⟩,⟨(R u82 Z906 82),Z1971,Z3456,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3745,(R u82 Z1119 82)⟩⟩,⟨⟨Z302,(R u32 Z1401 32),Z2630,Z3961⟩,⟨Z654,Z1764,Z2994,(R Z4129 u56 56)⟩,⟨Z961,Z2043,Z3536,Z961⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2275 u76 76),Z3806,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1469 u31 31) u61 61),Z2699,Z3993⟩,⟨(R Z745 u31 31),(R u98 Z1827 98),(R u128 Z3116 128),Z4148⟩,⟨(R u82 Z1007 82),(R Z2086 u9 9),Z3593,(R u82 Z1007 82)⟩,⟨Z1235,(R u62 Z2339 62),Z3866,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1503 32),(R u62 Z2762 62),Z4045⟩,⟨Z782,(R (R Z1903 u69 69) u97 97),Z3319,Z782⟩,⟨Z1064,(R u98 Z2151 98),Z3644,Z1064⟩,⟨(R u18 Z1290 18),(R u128 Z2473 128),Z3898,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),(R (R Z3936 u56 56) u76 76)⟩,⟨Z621,(R u34 (R u1 Z1668 1) 34),(R (R Z2935 u59 59) u61 61),Z4111⟩,⟨Z917,Z1985,Z3463,Z917⟩,⟨Z1130,Z2223,Z3773,Z1130⟩⟩,⟨⟨Z314,(R u32 Z1412 32),(R Z2643 u119 119),Z3969⟩,⟨(R u73 Z663 73),Z1777,(R Z3017 u126 126),(R Z4135 u48 48)⟩,⟨(R (R Z969 u67 67) u81 81),Z2047,Z3543,(R (R Z969 u67 67) u81 81)⟩,⟨(R u32 Z1184 32),(R Z2300 u61 61),Z3823,(R u32 Z1184 32)⟩⟩,⟨⟨Z399,Z1478,(R (R Z2721 u55 55) u61 61),Z4013⟩,⟨Z751,(R u98 Z1839 98),(R u62 Z3195 62),(R Z4154 u56 56)⟩,⟨Z1023,Z2096,Z3613,Z1023⟩,⟨Z1248,Z2359,Z3875,Z1248⟩⟩,⟨⟨Z512,(R u62 (R u32 Z1513 32) 62),Z2789,Z4054⟩,⟨(R u32 Z791 32),(R u34 Z1912 34),Z3325,(R u32 Z791 32)⟩,⟨Z1076,(R u98 Z2160 98),Z3684,Z1076⟩,⟨(R u18 Z1305 18),(R u128 Z2480 128),Z3910,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),Z2594,Z3945⟩,⟨Z633,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4116⟩,⟨Z934,(R (R Z2005 u111 111) u119 119),Z3491,Z934⟩,⟨(R (R Z1151 u31 31) u55 55),Z2233,Z3787,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R (R Z1443 u76 76) u96 96),Z2655,Z3973⟩,⟨Z713,(R (R Z1794 u67 67) u97 97),(R (R Z3093 u59 59) u64 64),(R Z4139 u48 48)⟩,⟨(R u18 Z974 18),Z2055,Z3572,(R u18 Z974 18)⟩,⟨Z1211,(R (R Z2323 u111 111) u125 125),Z3837,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1494 u95 95),Z2736,Z4032⟩,⟨(R (R Z773 u95 95) u111 111),Z1875,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4162 u56 56)⟩,⟨Z1038,(R u73 Z2103 73),Z3617,Z1038⟩,⟨(R u73 Z1267 73),Z2370,Z3882,(R u73 Z1267 73)⟩⟩,⟨⟨Z529,Z1534,(R u128 Z2899 128),Z4063⟩,⟨Z812,(R u98 Z1932 98),Z3335,Z812⟩,⟨(R u18 Z1089 18),Z2174,Z3716,(R u18 Z1089 18)⟩,⟨(R u82 Z1323 82),Z2499,(R Z3918 u76 76),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1341,(R (R Z2537 u81 81) u97 97),(R Z3928 u76 76)⟩,⟨(R u73 Z551 73),(R u32 Z1623 32),Z2912,Z4104⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3432,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R Z2196 u59 59),Z3735,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u32 Z1395 32),(R (R Z2619 u55 55) u59 59),Z3955⟩,⟨Z648,Z1746,(R u62 Z2971 62),Z4126⟩,⟨Z948,Z2040,Z3517,Z948⟩,⟨Z1158,Z2254,Z3801,Z1158⟩⟩,⟨⟨Z346,Z1453,Z2680,Z3978⟩,⟨Z722,(R u34 Z1802 34),Z3112,(R Z4145 u56 56)⟩,⟨(R u82 Z998 82),Z2064,Z3579,(R u82 Z998 82)⟩,⟨Z1224,Z2329,Z3860,Z1224⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1500,(R (R Z2752 u119 119) u125 125),(R Z4041 u48 48)⟩,⟨Z778,Z1892,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z778⟩,⟨Z1051,(R u34 Z2128 34),Z3637,Z1051⟩,⟨(R u73 Z1277 73),(R u63 Z2399 63),(R Z3895 u76 76),(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1355,(R u34 (R u18 Z2557 18) 34),(R Z3933 u76 76)⟩,⟨Z588,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2932,Z4108⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),Z3458,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3756,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,Z1404,Z2636,Z3964⟩,⟨(R u73 Z656 73),Z1765,Z2995,Z4131⟩,⟨(R (R Z964 u67 67) u81 81),Z2044,Z3538,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,Z3809,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z383,(R (R Z1470 u31 31) u61 61),Z2700,(R Z3999 u48 48)⟩,⟨(R Z747 u31 31),(R u98 Z1828 98),Z3117,Z4149⟩,⟨(R u82 Z1009 82),Z2091,Z3594,(R u82 Z1009 82)⟩,⟨Z1236,(R Z2351 u48 48),Z3868,Z1236⟩⟩,⟨⟨(R u73 Z455 73),(R u62 (R u32 Z1504 32) 62),(R Z2776 u56 56),(R Z4046 u56 56)⟩,⟨(R u32 Z783 32),Z1905,Z3321,(R u32 Z783 32)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2154 98),Z3661,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),(R u128 Z2475 128),Z3901,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),(R Z3938 u76 76)⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),(R (R Z2938 u59 59) u61 61),Z4112⟩,⟨Z922,Z1988,Z3465,Z922⟩,⟨Z1132,Z2226,Z3774,Z1132⟩⟩,⟨⟨Z315,(R u32 Z1413 32),(R (R Z2645 u119 119) u123 123),Z3970⟩,⟨Z694,Z1778,Z3071,(R Z4136 u48 48)⟩,⟨Z970,Z2051,Z3553,Z970⟩,⟨(R u32 Z1187 32),(R Z2302 u61 61),Z3830,(R u32 Z1187 32)⟩⟩,⟨⟨Z402,Z1479,(R (R Z2722 u55 55) u61 61),(R Z4025 u48 48)⟩,⟨Z752,Z1852,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4156⟩,⟨Z1025,(R u73 Z2097 73),Z3614,Z1025⟩,⟨(R Z1256 u9 9),Z2362,Z3879,(R Z1256 u9 9)⟩⟩,⟨⟨Z518,(R u62 (R u32 Z1515 32) 62),(R Z2804 u126 126),(R Z4056 u48 48)⟩,⟨(R u32 Z794 32),(R u34 Z1917 34),Z3327,(R u32 Z794 32)⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3686,(R u18 Z1077 18)⟩,⟨(R u18 Z1306 18),(R u128 Z2481 128),Z3912,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),Z2598,Z3949⟩,⟨Z634,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),(R Z4120 u56 56)⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),Z3493,Z935⟩,⟨(R (R Z1153 u31 31) u55 55),Z2239,Z3789,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z323,(R (R Z1445 u76 76) u96 96),Z2656,Z3974⟩,⟨Z716,(R (R Z1795 u67 67) u97 97),(R (R Z3094 u59 59) u64 64),Z4141⟩,⟨(R u18 Z981 18),Z2056,Z3574,(R u18 Z981 18)⟩,⟨Z1212,(R Z2324 u111 111),Z3841,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1495 u95 95) u125 125),Z2745,Z4034⟩,⟨(R (R Z774 u95 95) u111 111),Z1877,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4163 u56 56)⟩,⟨Z1039,(R u73 Z2106 73),Z3619,Z1039⟩,⟨Z1268,(R Z2381 u126 126),Z3883,Z1268⟩⟩,⟨⟨Z530,(R (R Z1552 u96 96) u126 126),(R u128 Z2900 128),(R Z4085 u48 48)⟩,⟨Z818,(R u98 Z1936 98),Z3337,Z818⟩,⟨(R u18 Z1094 18),Z2185,Z3719,(R u18 Z1094 18)⟩,⟨(R u82 Z1325 82),Z2511,(R Z3919 u76 76),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1343,(R (R Z2538 u81 81) u97 97),(R Z3929 u76 76)⟩,⟨(R u73 Z554 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2920,(R Z4105 u48 48)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3437,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),Z2198,Z3739,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1399 32),(R (R Z2620 u55 55) u59 59),(R Z3957 u56 56)⟩,⟨(R u73 Z650 73),Z1751,(R u62 Z2972 62),Z4127⟩,⟨Z950,Z2041,Z3521,Z950⟩,⟨Z1167,Z2255,Z3803,Z1167⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1455,Z2682,Z3979⟩,⟨Z724,(R u34 Z1813 34),(R u128 Z3114 128),(R Z4146 u56 56)⟩,⟨(R u82 Z999 82),Z2070,Z3589,(R u82 Z999 82)⟩,⟨Z1227,(R u62 Z2335 62),Z3861,Z1227⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1501 32),Z2753,Z4042⟩,⟨Z779,(R (R Z1900 u69 69) u97 97),Z3317,Z779⟩,⟨Z1053,(R u98 Z2145 98),Z3639,Z1053⟩,⟨(R u73 Z1280 73),(R u63 Z2401 63),Z3896,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),(R Z3934 u76 76)⟩,⟨Z590,(R u34 (R u1 Z1663 1) 34),(R (R Z2933 u59 59) u61 61),Z4109⟩,⟨(R u82 Z910 82),(R Z1983 u55 55),Z3460,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3763,(R u82 Z1121 82)⟩⟩,⟨⟨Z309,(R u32 Z1407 32),(R (R Z2641 u119 119) u123 123),Z3965⟩,⟨(R u73 Z657 73),Z1768,Z3001,(R Z4133 u48 48)⟩,⟨(R (R Z966 u67 67) u81 81),Z2045,Z3540,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2297 u61 61),Z3813,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z386,(R (R Z1471 u31 31) u61 61),Z2707,Z4005⟩,⟨(R Z748 u31 31),(R u98 Z1836 98),(R Z3121 u123 123),Z4150⟩,⟨(R u82 Z1011 82),Z2093,Z3595,(R u82 Z1011 82)⟩,⟨Z1239,Z2356,Z3873,Z1239⟩⟩,⟨⟨(R u73 Z491 73),(R u62 Z1507 62),Z2782,Z4048⟩,⟨(R u32 Z785 32),(R u34 Z1906 34),Z3323,(R u32 Z785 32)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2157 98),Z3665,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),(R u128 Z2477 128),Z3906,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1370,(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨Z628,(R u34 Z1723 34),Z2948,Z4114⟩,⟨Z924,Z1991,Z3467,Z924⟩,⟨Z1135,Z2231,Z3784,Z1135⟩⟩,⟨⟨Z317,Z1424,(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨Z695,Z1780,Z3085,(R (R Z4137 u48 48) u56 56)⟩,⟨(R u18 Z971 18),Z2052,Z3559,(R u18 Z971 18)⟩,⟨(R u32 Z1190 32),Z2307,Z3833,(R u32 Z1190 32)⟩⟩,⟨⟨Z403,Z1481,(R (R Z2724 u55 55) u61 61),(R Z4030 u56 56)⟩,⟨Z755,Z1866,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z4158 u56 56)⟩,⟨Z1027,(R u73 Z2100 73),Z3615,Z1027⟩,⟨(R Z1260 u9 9),Z2364,Z3880,(R Z1260 u9 9)⟩⟩,⟨⟨Z519,(R u62 (R u32 Z1516 32) 62),(R Z2805 u126 126),Z4059⟩,⟨Z805,(R u34 Z1922 34),Z3328,Z805⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3697,(R u18 Z1081 18)⟩,⟨(R u82 Z1316 82),(R Z2483 u111 111),(R Z3914 u56 56),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1392 u95 95) u123 123),Z2610,Z3951⟩,⟨Z638,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4122⟩,⟨Z936,(R (R Z2009 u111 111) u119 119),Z3495,Z936⟩,⟨(R (R Z1154 u31 31) u55 55),Z2243,Z3792,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z334,(R (R Z1446 u76 76) u96 96),(R Z2670 u56 56),Z3975⟩,⟨Z717,(R (R Z1796 u67 67) u97 97),(R (R Z3096 u59 59) u64 64),Z4142⟩,⟨(R u18 Z982 18),Z2057,Z3575,(R u18 Z982 18)⟩,⟨Z1214,(R (R Z2325 u111 111) u125 125),Z3854,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z4038⟩,⟨(R (R Z775 u95 95) u111 111),Z1880,(R u128 (R u127 Z3295 127) 128),(R (R Z775 u95 95) u111 111)⟩,⟨Z1043,(R u73 Z2109 73),Z3620,Z1043⟩,⟨(R u73 Z1271 73),(R u63 Z2394 63),Z3884,(R u73 Z1271 73)⟩⟩,⟨⟨Z531,(R u32 Z1617 32),(R u128 Z2903 128),(R Z4095 u56 56)⟩,⟨(R (R Z829 u76 76) u96 96),(R u98 Z1937 98),Z3339,(R (R Z829 u76 76) u96 96)⟩,⟨(R u18 Z1095 18),(R Z2191 u59 59),Z3722,(R u18 Z1095 18)⟩,⟨(R u82 Z1329 82),Z2512,(R Z3922 u76 76),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1344,(R (R Z2539 u81 81) u97 97),(R Z3930 u76 76)⟩,⟨Z557,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2921,Z4106⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,Z3452,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),Z2205,Z3741,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R u32 Z1400 32),Z2624,Z3959⟩,⟨(R u73 Z651 73),Z1763,(R u62 Z2978 62),Z4128⟩,⟨Z952,Z2042,Z3524,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),Z2257,Z3805,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1464,Z2697,Z3983⟩,⟨Z735,(R u98 Z1826 98),(R u128 Z3115 128),Z4147⟩,⟨(R u82 Z1000 82),Z2076,Z3591,(R u82 Z1000 82)⟩,⟨(R Z1234 u96 96),(R u62 Z2337 62),Z3864,(R Z1234 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1502 32),(R u62 Z2761 62),Z4044⟩,⟨(R u32 Z780 32),(R (R Z1901 u69 69) u97 97),Z3318,(R u32 Z780 32)⟩,⟨Z1058,(R u98 Z2148 98),Z3642,Z1058⟩,⟨Z1288,(R u63 Z2402 63),Z3897,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z3935 u76 76)⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4110 u56 56)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1984 u55 55),Z3462,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3765,Z1129⟩⟩,⟨⟨Z310,(R u32 Z1411 32),(R (R Z2642 u119 119) u123 123),Z3967⟩,⟨Z660,Z1770,(R Z3016 u126 126),(R Z4134 u48 48)⟩,⟨(R (R Z967 u67 67) u81 81),Z2046,Z3542,(R (R Z967 u67 67) u81 81)⟩,⟨Z1182,(R Z2299 u61 61),Z3816,Z1182⟩⟩,⟨⟨Z388,(R (R Z1473 u31 31) u61 61),Z2719,(R Z4009 u56 56)⟩,⟨(R Z749 u31 31),(R u98 Z1837 98),(R u62 Z3194 62),Z4153⟩,⟨Z1021,(R u73 Z2094 73),Z3596,Z1021⟩,⟨Z1242,Z2357,Z3874,Z1242⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R u62 Z1510 62),Z2783,Z4053⟩,⟨(R u32 Z789 32),(R u34 Z1911 34),Z3324,(R u32 Z789 32)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2158 98),Z3670,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1303 18),Z2479,(R Z3909 u48 48),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1375,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),(R Z4115 u48 48)⟩,⟨Z926,Z1997,Z3488,Z926⟩,⟨Z1141,Z2232,Z3786,Z1141⟩⟩,⟨⟨Z318,Z1429,Z2647,(R Z3972 u48 48)⟩,⟨Z709,Z1789,(R (R Z3092 u59 59) u64 64),(R Z4138 u48 48)⟩,⟨(R u18 Z972 18),Z2053,Z3560,(R u18 Z972 18)⟩,⟨(R u32 Z1199 32),Z2311,Z3835,(R u32 Z1199 32)⟩⟩,⟨⟨Z405,Z1490,(R (R Z2726 u55 55) u61 61),Z4031⟩,⟨(R Z772 u111 111),Z1872,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4160⟩,⟨Z1037,Z2102,Z3616,Z1037⟩,⟨Z1262,Z2368,Z3881,Z1262⟩⟩,⟨⟨Z522,Z1532,(R u128 Z2896 128),(R Z4061 u56 56)⟩,⟨Z807,(R u34 Z1924 34),Z3333,Z807⟩,⟨(R u18 Z1087 18),Z2170,Z3704,(R u18 Z1087 18)⟩,⟨(R u82 Z1319 82),Z2488,Z3916,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R Z3952 u48 48)⟩,⟨(R u73 Z645 73),(R u98 Z1739 98),Z2965,(R Z4124 u48 48)⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),Z3496,Z940⟩,⟨(R (R Z1155 u31 31) u55 55),Z2250,Z3799,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z335,Z1447,(R Z2673 u56 56),Z3976⟩,⟨Z719,(R u34 Z1800 34),(R u128 Z3109 128),Z4143⟩,⟨(R u18 Z983 18),Z2059,Z3577,(R u18 Z983 18)⟩,⟨Z1215,(R (R Z2326 u111 111) u125 125),Z3858,Z1215⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,(R u128 (R u127 Z3296 127) 128),(R (R Z776 u95 95) u111 111)⟩,⟨Z1046,(R u34 Z2122 34),Z3632,Z1046⟩,⟨(R u73 Z1273 73),(R u63 Z2396 63),Z3885,(R u73 Z1273 73)⟩⟩,⟨⟨Z532,(R u32 Z1618 32),(R u128 Z2905 128),Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3341,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),Z3724,(R u82 Z1103 82)⟩,⟨(R u82 Z1331 82),Z2513,(R Z3923 u76 76),(R u82 Z1331 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
