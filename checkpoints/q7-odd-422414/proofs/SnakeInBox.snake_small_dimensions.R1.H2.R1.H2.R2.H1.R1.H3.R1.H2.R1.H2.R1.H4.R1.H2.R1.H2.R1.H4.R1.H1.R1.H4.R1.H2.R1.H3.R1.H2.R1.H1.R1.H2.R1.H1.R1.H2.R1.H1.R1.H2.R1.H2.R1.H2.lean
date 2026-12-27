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
private def s2539080 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351925076026) (lf 90119) (lf 90119)) (lf 11215841098488869093392) (lf 6241820755) (lf 3490073)) (node (lf 30238650343447) (lf 3825655849) (lf 120960977551514) (lf 3293509)) (node (lf 18144022470681) (lf 598083) (lf 1612345298024710182) (lf 3424633)) (node (lf 12416524425) (lf 7315529805) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 15944059559947) (lf 133054732320846) (lf 15944059559947) (lf 15944059559947)) (lf 11289920815357093109794) (lf 16443416725) (lf 3260709)) (node (lf 1269787) (lf 1531963) (lf 121510733389981) (lf 3277139)) (node (lf 270353) (lf 56630687883271) (lf 132506789404873) (lf 3441023)) (node (lf 129205167038635) (lf 12322848423588720623686) (lf 1117027413064843444) (lf 136350046027806))) (node (node (node (lf 25840603750407) (lf 15435874405) (lf 25840603750407) (lf 25840603750407)) (lf 3825639445) (lf 118761685827734) (lf 3522863)) (node (lf 12550660251) (lf 103366643761306) (lf 6241787937) (lf 3440993)) (node (lf 56628003282983) (lf 7047094345) (lf 130307900334251) (lf 126453501706256)) (node (lf 12684992683) (lf 5436448785) (lf 7852630109) (lf 113261375242286))) (node (node (node (lf 7674638247921714299016) (lf 16644964472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772698647) (lf 136903762043093) (lf 3440955)) (node (lf 18144022421519) (lf 4094009373) (lf 827491) (lf 3342697)) (node (lf 126456052433063) (lf 58829174300683) (lf 1080994217999302828) (lf 15435874328)) (node (lf 1360113478899384334) (lf 63228026216531) (lf 3285391) (lf 15369420854)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 132503030849705) (lf 5973385237) (lf 3391773)) (node (lf 47830836371463) (lf 66524279136281) (lf 6241869901) (lf 3342663)) (node (lf 2214846489) (lf 11953940565911115726914) (lf 127008828350631) (lf 3187075)) (node (lf 32438747504683) (lf 14027432139) (lf 8121131123) (lf 100066161770526))) (node (node (node (lf 112161730035853) (lf 15369683030) (lf 112161730035853) (lf 112161730035853)) (lf 12550840499) (lf 48934106488855) (lf 3211559)) (node (lf 32437673615371) (lf 32439015923739) (lf 778327) (lf 3408215)) (node (lf 319523) (lf 118211393167559) (lf 132506789159081) (lf 9663873040)) (node (lf 128655344107691) (lf 114912858300615) (lf 1693419988130267192) (lf 548899))) (node (node (node (lf 81605370651179753903570950) (lf 1966181) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7852171285) (lf 66526426882133) (lf 3277107)) (node (lf 1286173) (lf 4094124085) (lf 1585318752055590944) (lf 3162467)) (node (lf 56628003266567) (lf 99135754527527676485877768) (lf 129758144512170) (lf 10469212184)) (node (lf 15906250925) (lf 114912858316945) (lf 208914994790492) (lf 15369355310))) (node (node (lf 1269911) (lf 1396146674501730326) (lf 51133398278219) (lf 3350935)) (node (lf 10551960966121102950414) (lf 4094107697) (lf 1876195) (lf 3244397)) (node (lf 2751782921) (lf 120410416455883) (lf 16175145137) (lf 16643981336)) (node (lf 96218744414351) (lf 120410953392339) (lf 3449251) (lf 133053121708086)))) (node (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 1080961228892078224) (lf 14564368595) (lf 3408159)) (node (lf 10256777044238889312262) (lf 8120639529) (lf 6241869901) (lf 3293515)) (node (lf 270367) (lf 1745101) (lf 127558852591782) (lf 3416479)) (node (lf 58827831894059) (lf 15906513101) (lf 7852679221) (lf 117658348077086))) (node (node (node (lf 17043571204103) (lf 133055269191766) (lf 17043571204103) (lf 17043571204103)) (lf 133603213631667) (lf 12617996333166656798742) (lf 3244331)) (node (lf 10404368998033204142090) (lf 1414162721943142426) (lf 6376087631) (lf 3359067)) (node (lf 10773348927599370633250) (lf 117661570236615) (lf 59930565173291) (lf 95667175669776)) (node (lf 7315234859) (lf 114363102478534) (lf 16712114361) (lf 15435874339))) (node (node (node (lf 113811198713999) (lf 16644874360) (lf 113811198713999) (lf 113811198713999)) (lf 12685090997) (lf 66526426882121) (lf 3408183)) (node (lf 103914654638229) (lf 4094124085) (lf 63229100089443) (lf 3408231)) (node (lf 88859811120682653817520134) (lf 13490512009) (lf 1941613) (lf 12214255640)) (node (lf 8707709976289488486540) (lf 132505178579089) (lf 3129438) (lf 133052584837166))) (node (node (lf 1728667) (lf 828762948696850582) (lf 12765570287955624935450) (lf 3473729)) (node (lf 88521357582479) (lf 175925887434800) (lf 1892455) (lf 3359091)) (node (lf 7046832169) (lf 119860593524939) (lf 64329148424243) (lf 102265050841116)) (node (lf 96768768655502) (lf 14698586323) (lf 3383707) (lf 117660227125306)))) (node (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 63225878454323) (lf 16443449557) (lf 3522847)) (node (lf 118209782210711) (lf 136901614297257) (lf 761933) (lf 3490127)) (node (lf 270365) (lf 56630687899719) (lf 66527500754985) (lf 3539325)) (node (lf 90068884478223274941366282) (lf 44535523139655) (lf 136905641320661) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 128657491050586) (lf 43432789811215) (lf 43432789811215)) (lf 3825639475) (lf 118211661586583) (lf 3359023)) (node (lf 120407194837147) (lf 102816351084699) (lf 6375989279) (lf 3539291)) (node (lf 1876149) (lf 5436416071) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 7315365933) (lf 1712209) (lf 16712016057) (lf 16643981347))) (node (node (node (lf 113261375783055) (lf 16108044394) (lf 113261375783055) (lf 113261375783055)) (lf 16443220149) (lf 8120901705) (lf 3522871)) (node (lf 8117288054694580748428) (lf 499765) (lf 133606435250403) (lf 3539303)) (node (lf 127005875364007) (lf 1663051) (lf 132507057873101) (lf 14362001432)) (node (lf 26941189316623) (lf 1728595) (lf 3187075) (lf 113261912113206))) (node (node (lf 12147990677) (lf 100617260679318) (lf 120410684874907) (lf 3178821)) (node (lf 87971601793166) (lf 581699) (lf 56631493189671) (lf 3309941)) (node (lf 11342766217) (lf 5436448843) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 3288719401) (lf 16309215443) (lf 3277077) (lf 126456320278586))))) (node (node (node (node (node (lf 1161964990027087878) (lf 13825065027) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 97318524526737) (lf 7852433491) (lf 3522841)) (node (lf 47830836387863) (lf 3825655833) (lf 120410617757850) (lf 3342661)) (node (lf 2214846493) (lf 630857) (lf 128108608643271) (lf 3449251)) (node (lf 15637881001) (lf 5436448781) (lf 134156727763122) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 102816619602099) (lf 1761367) (lf 3309861)) (node (lf 32437673631771) (lf 33539064487979) (lf 121510666338508) (lf 3293523)) (node (lf 88521357631633) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3473791)) (node (lf 129205167055019) (lf 12322848423588720623630) (lf 2039929) (lf 11677319203))) (node (node (node (lf 43432789794823) (lf 15436914790) (lf 43432789794823) (lf 43432789794823)) (lf 7852204085) (lf 118211594469526) (lf 3211569)) (node (lf 14698143899) (lf 846779546229620890) (lf 5973352481) (lf 3490145)) (node (lf 56628540153895) (lf 5436416009) (lf 130307900137643) (lf 16107307024)) (node (lf 11611234445) (lf 5436416017) (lf 7852630077) (lf 117659421818926))) (node (node (node (lf 7674638256168252850316) (lf 136355683172466) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239992635415) (lf 136903762043081) (lf 3473723)) (node (lf 17044242358287) (lf 103916399665309) (lf 860261) (lf 3359083)) (node (lf 1384489) (lf 58829979607051) (lf 16175177961) (lf 15704342552)) (node (lf 1360112928808026126) (lf 12470404365078758056002) (lf 3293443) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 132503030849681) (lf 7852499029) (lf 3490077)) (node (lf 47832447049751) (lf 3825639449) (lf 761947) (lf 3424585)) (node (lf 2214846489) (lf 1679561) (lf 127558852821190) (lf 3219847)) (node (lf 58827026571307) (lf 14832738507) (lf 66528306159701) (lf 102265185058846))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 133603213615283) (lf 47834326425623) (lf 3260711)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 778319) (lf 3424599)) (node (lf 352291) (lf 127007486189767) (lf 9150634525732254580904) (lf 85771570872336)) (node (lf 1417261) (lf 114912858300559) (lf 1693419988130136120) (lf 13825064995))) (node (node (node (lf 81605370723237347941498886) (lf 1966309) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12416622771) (lf 5973401673) (lf 3309875)) (node (lf 33537319477275) (lf 4094124077) (lf 1585318751787155488) (lf 3228003)) (node (lf 56628540137479) (lf 14027399367) (lf 1062978719843958954) (lf 10603446296)) (node (lf 12684992653) (lf 132505178595529) (lf 208914994790460) (lf 126455514972206))) (node (node (lf 1466519) (lf 1396146124410372118) (lf 51133398278171) (lf 3375425)) (node (lf 10551960965571011592206) (lf 4094107681) (lf 1908965) (lf 3309933)) (node (lf 7046766631) (lf 129206509478091) (lf 1085497268139327664) (lf 86871887822876)) (node (lf 792729753094504590) (lf 133605092925651) (lf 3482023) (lf 136351656640566)))) (node (node (node (node (lf 13423149193) (lf 117661569302606) (lf 13423149193) (lf 13423149193)) (lf 1466419) (lf 14832804051) (lf 3440927)) (node (lf 12282224791) (lf 8120639513) (lf 6241869853) (lf 3342667)) (node (lf 2214830105) (lf 125358554317000) (lf 127008761233574) (lf 3441021)) (node (lf 58827026554891) (lf 15906611405) (lf 8121131093) (lf 119857371365406))) (node (node (node (lf 25839664226311) (lf 136353804124246) (lf 25839664226311) (lf 25839664226311)) (lf 16308953267) (lf 12617996332616565440534) (lf 3309867)) (node (lf 10404369013426366930954) (lf 103916399648939) (lf 6376087583) (lf 3391835)) (node (lf 1417385) (lf 126457663258823) (lf 58830516477995) (lf 100065222246416)) (node (lf 4094042157) (lf 114363102478478) (lf 136905641238745) (lf 15704342563))) (node (node (node (lf 113811198828687) (lf 128658296356966) (lf 113811198828687) (lf 113811198828687)) (lf 12416622741) (lf 66526426882073) (lf 3424567)) (node (lf 121508719763613) (lf 4094124077) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 100617059377319) (lf 14564335817) (lf 7315742797) (lf 12482723864)) (node (lf 1433647) (lf 132505178546321) (lf 2040049) (lf 136351119769646))) (node (node (lf 1728691) (lf 101167352135846) (lf 12765570287405265141786) (lf 3506497)) (node (lf 87421577519247) (lf 175925887434784) (lf 57731273482311) (lf 3391859)) (node (lf 7046897705) (lf 128656686547147) (lf 1666395641519816786) (lf 10469531676)) (node (lf 96218677297294) (lf 16309199059) (lf 3211535) (lf 119859250413626)))) (node (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 14564368533) (lf 3178789)) (node (lf 31338296188951) (lf 136351858475188) (lf 6241755165) (lf 3539279)) (node (lf 2214797329) (lf 56630687948871) (lf 13282128667113555558440) (lf 3359103)) (node (lf 90068884532266470469812234) (lf 44535523139599) (lf 136905641320629) (lf 128653464518686))) (node (node (node (lf 25840603750411) (lf 16107913306) (lf 25840603750411) (lf 25840603750411)) (lf 4094074931) (lf 118761685926086) (lf 3408175)) (node (lf 12550643867) (lf 846779546229620890) (lf 6376104025) (lf 3318163)) (node (lf 125356406571176) (lf 5973286983) (lf 13355929156955920744490) (lf 117657408552976)) (node (lf 7315234829) (lf 5436465229) (lf 16711884985) (lf 100067235512366))) (node (node (node (lf 1187857) (lf 133056611369066) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 5973286937) (lf 3211577)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 128658297356515) (lf 3178857)) (node (lf 100067236446375) (lf 50033081294923) (lf 132507057873069) (lf 14630469656)) (node (lf 25841409253391) (lf 50033618231379) (lf 3195139) (lf 117659958689846))) (node (node (lf 116560313417877) (lf 1515577) (lf 120960977617098) (lf 3195205)) (node (lf 87971601760398) (lf 614467) (lf 1612345848116297798) (lf 3252619)) (node (lf 15637749927) (lf 6241755211) (lf 134706483585203) (lf 126454307012636)) (node (lf 3288719377) (lf 16309248211) (lf 3211543) (lf 128655343566906))))) (node (node (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 132503030849709) (lf 5704933397) (lf 3244315)) (node (lf 47832447000599) (lf 8120639543) (lf 1810525) (lf 3162439)) (node (lf 2214846493) (lf 696397) (lf 128108608643239) (lf 3506553)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 133605831098546) (lf 10603487262))) (node (node (node (lf 95118293082253) (lf 119861129461846) (lf 95118293082253) (lf 95118293082253)) (lf 12282405043) (lf 48934106587207) (lf 3326245)) (node (lf 50029859676187) (lf 33539064487963) (lf 121510263619740) (lf 3342675)) (node (lf 10805821584) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3506559)) (node (lf 102266259734699) (lf 12322848423588720590862) (lf 66528305946681) (lf 12214255651))) (node (node (node (lf 43433863536647) (lf 15704342629) (lf 43433863536647) (lf 43433863536647)) (lf 4094074901) (lf 1777753) (lf 3244337)) (node (lf 120409073901723) (lf 102816283967642) (lf 1585318752055656528) (lf 3514795)) (node (lf 30239724199943) (lf 7047159881) (lf 129207851638955) (lf 133050571571216)) (node (lf 15906218155) (lf 12396576851988690042896) (lf 7852499005) (lf 119858445107246))) (node (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 136354006204616) (lf 3506491)) (node (lf 10551960966121102983190) (lf 103916399599773) (lf 893029) (lf 3391851)) (node (lf 3288670247) (lf 99740291179273090748661770) (lf 16175177937) (lf 1966104)) (node (lf 97318524510375) (lf 12470512451469814947906) (lf 3326211) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 1966147) (lf 4764852231) (lf 4764852231)) (lf 132503030833297) (lf 6241820693) (lf 3522845)) (node (lf 47832446984199) (lf 8120639541) (lf 6241869853) (lf 3162443)) (node (lf 2214846481) (lf 1745097) (lf 127558852821158) (lf 3375485)) (node (lf 58827831877675) (lf 15906480331) (lf 66528306159669) (lf 10603749406))) (node (node (node (lf 17043571204107) (lf 128657222615126) (lf 17043571204107) (lf 17043571204107)) (lf 16308936883) (lf 12617996333166656897094) (lf 3309863)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 778271) (lf 3490135)) (node (lf 417827) (lf 127008023060679) (lf 9150666052578913616040) (lf 86871082516496)) (node (lf 3288703019) (lf 114912858267791) (lf 1693419987324829752) (lf 14362001443))) (node (node (node (lf 96217938927759) (lf 16241279077) (lf 96217938927759) (lf 96217938927759)) (lf 12685058227) (lf 8120901719) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 1585317652275527712) (lf 3309923)) (node (lf 88858040197222780681601030) (lf 14564270279) (lf 129758144315562) (lf 286744)) (node (lf 15906349229) (lf 114912858284177) (lf 208914994659388) (lf 128654538260526))) (node (node (lf 1728663) (lf 101717107957911) (lf 12765570287955625001034) (lf 3408193)) (node (lf 88521357615255) (lf 4094042145) (lf 1941733) (lf 3285391)) (node (lf 3825606697) (lf 129207314784459) (lf 1990771) (lf 95667980976156)) (node (lf 96768768688294) (lf 14430150867) (lf 3514795) (lf 12482797626)))) (node (node (node (node (lf 1006739467) (lf 119860592590926) (lf 1006739467) (lf 1006739467)) (lf 32439284441139) (lf 16443416787) (lf 3473695)) (node (lf 14429708439) (lf 94300641405253634983526424) (lf 761941) (lf 3359055)) (node (lf 2214830105) (lf 1630279) (lf 1908841) (lf 3473789)) (node (lf 58827831861259) (lf 15906480269) (lf 8121131061) (lf 10604027934))) (node (node (node (lf 43431850270727) (lf 14630559834) (lf 43431850270727) (lf 43431850270727)) (lf 16308986035) (lf 119311441748167) (lf 3326251)) (node (lf 10671595675) (lf 103916399648923) (lf 6376054863) (lf 3440987)) (node (lf 1482921) (lf 126458200129735) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 3288702989) (lf 114363102445710) (lf 136905641238713) (lf 1966115))) (node (node (node (lf 95668115996815) (lf 16108011622) (lf 95668115996815) (lf 95668115996815)) (lf 16443187381) (lf 8120901717) (lf 3473719)) (node (lf 121508719730837) (lf 4094124061) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 127005338443943) (lf 15638077641) (lf 7315742765) (lf 548888)) (node (lf 26941189349415) (lf 941365585509941392) (lf 2031856) (lf 102266795671606))) (node (node (lf 945853788618670228) (lf 101167352135830) (lf 121510733439179) (lf 3522881)) (node (lf 720663361889681550) (lf 175925887369248) (lf 57731273482279) (lf 3424627)) (node (lf 11879653543) (lf 128657491853515) (lf 1666395641519816754) (lf 113260167282716)) (node (lf 1450033) (lf 133605361377491) (lf 3244303) (lf 12483076154)))) (node (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 11289668611578937106466) (lf 16443482325) (lf 3195173)) (node (lf 84628054252200188107210772) (lf 136351858475176) (lf 761885) (lf 3260753)) (node (lf 2214797329) (lf 47834057990151) (lf 13282196222757233557544) (lf 3383707)) (node (lf 102816082665643) (lf 44535523106831) (lf 134706483601589) (lf 16107421726))) (node (node (node (lf 43432789794827) (lf 133055537627226) (lf 43432789794827) (lf 43432789794827)) (lf 7852171315) (lf 118761685926038) (lf 3457327)) (node (lf 14698127515) (lf 103366643826858) (lf 6241853521) (lf 3375457)) (node (lf 1368103) (lf 7047028807) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 90673421238059478307651596) (lf 5436465225) (lf 136904835801273) (lf 102266258800686))) (node (node (node (lf 44532435656719) (lf 136355146301546) (lf 44532435656719) (lf 44532435656719)) (lf 31339772796967) (lf 8120901657) (lf 3359035)) (node (lf 8117414155484147122316) (lf 499757) (lf 133056343867619) (lf 3211625)) (node (lf 126455515512999) (lf 58829979639883) (lf 130307900154029) (lf 827416)) (node (lf 1360113478899417126) (lf 63227757764691) (lf 3227907) (lf 119858981978166))) (node (node (lf 1237015) (lf 3825655861) (lf 990912328639266970) (lf 3227973)) (node (lf 87421510402190) (lf 680003) (lf 1612345848116297766) (lf 3375481)) (node (lf 12416589993) (lf 7315497035) (lf 133605898215603) (lf 128653330300956)) (node (lf 3288702993) (lf 1744981) (lf 3293463) (lf 16107651130))))) (node (node (node (node (node (lf 2617319431) (lf 14630469699) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 7852466261) (lf 3293467)) (node (lf 30238650327047) (lf 66524279136297) (lf 6241869909) (lf 3211591)) (node (lf 18144022437905) (lf 827477) (lf 128108608413863) (lf 3539321)) (node (lf 1400875) (lf 7315496973) (lf 2007157) (lf 95668115193886))) (node (node (node (lf 112161729937549) (lf 14362124374) (lf 112161729937549) (lf 112161729937549)) (lf 133602945179827) (lf 48934106587159) (lf 3162407)) (node (lf 50031738724379) (lf 33539064422427) (lf 778331) (lf 3359063)) (node (lf 10805805200) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3539327)) (node (lf 128654538801323) (lf 12322848423038629232654) (lf 1693419988130267224) (lf 12482723875))) (node (node (node (lf 43433863667727) (lf 15705350250) (lf 43433863667727) (lf 43433863667727)) (lf 7852236853) (lf 5973401685) (lf 3162419)) (node (lf 14698373275) (lf 1548349) (lf 1585318752055656480) (lf 3539297)) (node (lf 56628540203047) (lf 7047028745) (lf 129758144512202) (lf 136349106503696)) (node (lf 12685025453) (lf 132505178595533) (lf 7315628093) (lf 11677769774))) (node (node (lf 1728661) (lf 1396146674501828630) (lf 1794139) (lf 3522875)) (node (lf 10551960966121102983182) (lf 103915929829532) (lf 958565) (lf 3457387)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 16175177905) (lf 16241279000)) (node (lf 97318524510351) (lf 12470512453668838203458) (lf 3350935) (lf 16107618358)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 132503030800529) (lf 7852433429) (lf 3359007)) (node (lf 10256632915856673923078) (lf 3825541145) (lf 6241869909) (lf 3244363)) (node (lf 2214846481) (lf 1876169) (lf 1044962122311188646) (lf 3391869)) (node (lf 32438747488267) (lf 14832771277) (lf 7852679253) (lf 113260301500446))) (node (node (node (lf 25839664226315) (lf 16107880534) (lf 25839664226315) (lf 25839664226315)) (lf 12550856883) (lf 12617996333166656897046) (lf 3162411)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 6376087639) (lf 3539287)) (node (lf 811043) (lf 127008023109831) (lf 1925227) (lf 9663963152)) (node (lf 4094009387) (lf 113813078204559) (lf 16712114393) (lf 14630469667))) (node (node (node (lf 113810124972175) (lf 16643981413) (lf 113810124972175) (lf 113810124972175)) (lf 16443154611) (lf 5973401625) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 499771) (lf 1859683) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 129207784521898) (lf 11677319192)) (node (lf 15906218125) (lf 132505178595473) (lf 208914457788476) (lf 16107552814))) (node (node (lf 1466523) (lf 101717107859607) (lf 12765570287955625000986) (lf 3440961)) (node (lf 88521357615247) (lf 3825606689) (lf 2007269) (lf 3482023)) (node (lf 3288670217) (lf 129207314800843) (lf 64329148555315) (lf 100066027552796)) (node (lf 96768768688270) (lf 133605361361107) (lf 3547567) (lf 113262180548666)))) (node (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 63225610018867) (lf 14832836821) (lf 3490079)) (node (lf 14429905047) (lf 136901614297269) (lf 6241820701) (lf 3457359)) (node (lf 2214830097) (lf 47834058006599) (lf 66527500755017) (lf 3506557)) (node (lf 90067113590792198824411146) (lf 1695823) (lf 112434528969722038816768052) (lf 15369224222))) (node (node (node (lf 25840603766799) (lf 126458467762266) (lf 25840603766799) (lf 25840603766799)) (lf 1482805) (lf 119311441649815) (lf 3457325)) (node (lf 102815008792731) (lf 103916399583387) (lf 6376054815) (lf 3490139)) (node (lf 1482925) (lf 1646665) (lf 1630362445917470762) (lf 9664225296)) (node (lf 7315267629) (lf 113813011087502) (lf 16712016089) (lf 16241279011))) (node (node (node (lf 113260302041231) (lf 136354877866086) (lf 113260302041231) (lf 113260302041231)) (lf 12685058197) (lf 5973385241) (lf 3506487)) (node (lf 121508719730829) (lf 4094074909) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 127005875314855) (lf 15638143177) (lf 13429720636300764741676) (lf 13825064984)) (node (lf 26941189349391) (lf 1080978823225868432) (lf 3162371) (lf 12214362166))) (node (node (lf 1243039680132513813) (lf 101167352037526) (lf 121510733373595) (lf 3547567)) (node (lf 87971601793174) (lf 175925618933792) (lf 57731273252903) (lf 3539315)) (node (lf 12416524455) (lf 1679437) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 3288719405) (lf 14698602707) (lf 3178773) (lf 15369453626)))) (node (node (node (node (lf 5033385995) (lf 16107814990) (lf 5033385995) (lf 5033385995)) (lf 11289920813158069854242) (lf 14832803989) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 136351858458792) (lf 121510733455517) (lf 3162451)) (node (lf 270361) (lf 56630151012359) (lf 136905372803303) (lf 3408255)) (node (lf 129204361732267) (lf 43435743043599) (lf 1103514964915290292) (lf 133051511095326))) (node (node (node (lf 43433863536651) (lf 136354072559706) (lf 43433863536651) (lf 43433863536651)) (lf 4094107701) (lf 972895731106496662) (lf 3506479)) (node (lf 120409073885339) (lf 103366643826842) (lf 6241853473) (lf 3408225)) (node (lf 30239724216359) (lf 5973352521) (lf 130307900334283) (lf 9664503824)) (node (lf 11879686315) (lf 5436465169) (lf 1121530463204868280) (lf 11677491246))) (node (node (node (lf 114908697059465) (lf 16242311282) (lf 114908697059465) (lf 114908697059465)) (lf 31339772796951) (lf 66526426767385) (lf 3391803)) (node (lf 1302559) (lf 499741) (lf 133056612303075) (lf 3309929)) (node (lf 126456052383911) (lf 50033081278475) (lf 1067481769849749676) (lf 1875992)) (node (lf 1360113478899417102) (lf 63228026200147) (lf 3260675) (lf 12214640694))) (node (node (lf 17044108140551) (lf 66524279136309) (lf 120960977617050) (lf 3260741)) (node (lf 1318945) (lf 811075) (lf 1612345848116068390) (lf 3408249)) (node (lf 15637815465) (lf 6241787981) (lf 134156727894226) (lf 16107405340)) (node (lf 3288670225) (lf 5973385299) (lf 3375385) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a432c3f50875 0xd2c1d9486786a6 0x1c743074869876e 0x394436c66b10d7) (w 0x21c622e876090df 0xbd2439c71d0cd5 0x11743b2487590da 0x2b4072487790c2)) (q (w 0x21ee03482be90f3 0x215a33ac5ef0ce9 0x17b4339487190e2 0x1c0243ec61705ee) (w 0x2206337887f8e06 0x18e2441c4d90a15 0x1c0c36048858e3a 0x222626588878e02))) (q (q (w 0x12b4265488b8b56 0x21ac35e488d8222 0x224639285d0911f 0x225630b88938bda) (w 0x1c6c2e8489781d2 0x226e37e88998be2 0x223244ec71d0df9 0x1c7438d489f911e)) (q (w 0x132c450c5d10d7a 0x197638e865c9147 0x1404452c5eb0da9 0x22a60bb8274914f) (w 0x18e244fc89f01c9 0x2274327463990e6 0x22ae22e8758913b 0x9d2456c36f08f5)))) (q (q (q (w 0x5ec29648af84f6 0x22ce1fa847a9163 0xed445ac38910cd 0xf241e68312916f) (w 0x161428482788793 0x1bc2c248b98466 0xedc43483349177 0x22fe2f78618917b)) (q (w 0x772460c1a303e5 0x8c413a48c3828e 0x231e11882bc918b 0x232641d848d0efd) (w 0x1dfa44dc89b0b55 0x20c3ad48cb859a 0x3ec03480f8919b 0x8d406082be919f))) (q (q (w 0x140409e827891a3 0x235602981f091a7 0x235e25384a91049 0x39a46cc0c308fd) (w 0x237608888db815a 0x9ca45bc8b7076d 0x237e0ab85110306 0x238625384ad0f25)) (q (w 0x191a471c19103bd 0x87c30d86478e12 0x26407e48e58262 0x23a6142826491cf) (w 0x14ae1a785070a55 0x1682475c2cf05e1 0xd4c22048ed84aa 0x20407448ef8696))))) (q (q (q (q (w 0x197433548f18216 0xb3c17982ab11e7 0x104445a48f58222 0x23de0ac850c916b) (w 0x23e638787110d7d 0x1f6247dc05301f1 0x1c3247ec7bb00a6 0x1b1436148ff8be2)) (q (w 0x1a5a481c6731203 0x1b1434c49058dde 0x194e2f486528d33 0x1322307c8ff0c1d) (w 0x1c443364907911e 0x12bc3c949098e1e 0x243638e86b09217 0x17b4332490f8d7a))) (q (q (w 0x244e388865e9223 0x244435b49158c22 0x2ec05e87f29223 0x2466486870c922f) (w 0x189418485e70d05 0x247619783b09237 0x205248fc7210ba1 0x18f2490c7c500a6)) (q (w 0x19c40f089238bd6 0x204c02987c28ce3 0x12a43e149258952 0x1e3c25b8812924f) (w 0x12e425a87909253 0x1c7432749299252 0x24ae44085aa8c9f 0x195a496c64f0cd5)))) (q (q (q (w 0x1c0c355492f8bda 0x10c4499c6131263 0x24de38e86a6926b 0x194c30949398dfa) (w 0x185c497826a9277 0x18f43778722925f 0x24f60f0863d8ba2 0x20ca320c5ef0c81)) (q (w 0x9e249fc7db050a 0x11343f5494182b2 0x24dc35e49438fb6 0x251e388870e928b) (w 0x18722f6c5ed0c2d 0x185e098865b0e16 0x192232dc05303dd 0x178631082210bc2))) (q (q (w 0xc22310c8290275 0x179c31249498cf2 0x90434185e78262 0x1bc15e42418612) (w 0x13bc2c046258582 0xbd24a6c4e91297 0x31407e494f9206 0x254e25487f092a3)) (q (w 0x15324aac3f70879 0x14c07e49578346 0x256e26c854892b3 0x3da4aec67105e9) (w 0x2586049895f8186 0x1af434ac71d0d29 0x1aca4b2c3a512c7 0x13642c249678e22)))))) (q (q (q (q (q (w 0x1856482861492d3 0x25ae0aa85230a21 0x1e4249ac93501d1 0x12cc412490b9216) (w 0x7ca485c90b096e 0x21cc38d496d82b2 0xb7c439c5d105ea 0x25c643e80e892df)) (q (w 0xa5642786170529 0x185e25484ad0f21 0x1e6a4b9c4ad0f31 0x12b43cf897589a2) (w 0x25e6256879692ef 0x25ee27484ef0afd 0xdac0cf855d0a95 0x25f61f6843c8a97))) (q (q (w 0x9d2392c6c50e49 0x11343e9497f845e 0x7342a649818f86 0x1c7437149838382) (w 0xb540c882ae8dc7 0xa7409a829a930b 0xa760fd82f68537 0x19c60fd867105ed)) (q (w 0xdd237ac7030de9 0x1c7437849878712 0x120c1c583729313 0x2636029898b88fe) (w 0x1cf24c7c22f057d 0x248402781470ce2 0xac25584a7102a 0x264648482f29243)))) (q (q (q (w 0x265616f89938b9a 0x51c3384997893a 0x265e08c89969333 0x266e37987110ca1) (w 0x15d42e688ff0de1 0x16b2378c21b05aa 0x197437e48ff8dfa 0x17342f48712933b)) (q (w 0xee41da45e98e02 0x157e276855e933f 0x26861258251057d 0xab24d1c66b05e5) (w 0x1d624d2c2f311e6 0x48433849a7823e 0x26ae16287f09353 0x186c4d6c7090bad))) (q (q (w 0x64c4d7c1310006 0x14542d449b18316 0x26d62c585aa9367 0x1fbc3c5804f0e69) (w 0x26e622e85aa936f 0x1bca4ddc5890f41 0x6440f146f38e22 0x26fe1418758937b)) (q (w 0x18e60ef863905e9 0xa4e0c1fb059e 0x15da2ebc5d90bae 0x6fc0d445d98b12) (w 0x271614987589387 0x271e14182850ed1 0xbcc4e4c8f3055d 0x20040c887d29397))))) (q (q (q (q (w 0x273e14287ba939b 0x11fa4e8c4ab0fb1 0x12ac40a49d3818a 0xa243a549d5894e) (w 0x27661e5831293af 0x17322f7c5ef0ccd 0x26e2333c49d05aa 0x51c28049b98512)) (q (w 0x137627484dc93b7 0x19524eec65d0e19 0x12a440945eb8bd6 0x12ac46b836f0cab) (w 0x278614282f693bf 0x1e3a4d4c2851351 0xdbc4f1c4ab095a 0x68c0f749e591c2))) (q (q (w 0x27a6256874a93cf 0x120a4f5c4ad0f11 0x12ac32a49ed8186 0x31c1fb84828cab) (w 0x27c603680f693df 0x27ce179892d04cd 0x11fa4fac4ad0f0d 0x12b43cd49f7818e)) (q (w 0x1b9e37786e693f3 0x27ee0e081c703dd 0x1b524fec17503dd 0x17ae28082650bd6) (w 0x1b9236ac21b0559 0x134429e46e58e22 0x28062f782aa93ff 0x304501c4a70fe5)))) (q (q (q (w 0x129c41b4a058186 0x28262538838940f 0x19e434fc7090d3d 0x1a36384868c9417) (w 0x120a506c0c3107d 0xd3c0c24a0f86de 0x7ec3a14a1186a2 0x9a250ac7cf1427)) (q (w 0xd341994a17827a 0xa7a50cc443087a 0xfd42414a1b84aa 0x287e38186d2943b) (w 0xeda454c8a902b9 0x105c1894a21865e 0x289602983b29447 0x11fa513c34d0879))) (q (q (w 0x30c07e4a298716 0x22d645a84409457 0x16aa516c133053d 0x56c2864a2f88a6) (w 0x28ce02983b69463 0x9e251ac17702b9 0x3dc0378a379152 0x173a51dc0931473)) (q (w 0x19e22f8c5f10e1a 0x26b61848003135a 0x168251ec215135d 0x8c413c4a3f84b2) (w 0x290e11882c49483 0x1f0a48dc91b0261 0x1f12522c7c1096a 0x136a523c7c3095e))))))) (q (q (q (q (q (q (w 0x12ac3e044db89d2 0x292e1a683309493 0x10f24a7c94f098d 0x10742bf4a4d87ea) (w 0x29461f7847f149f 0x110a529c36f0761 0xdc3994a27944e 0x17862f0813094ab)) (q (w 0x160c21e84190b41 0x296644784c694af 0x392514ca290905 0x161252dc4b70106) (w 0x142426e4a5d8462 0x2986388861094bf 0x434156891501cd 0x162444d4a63859e))) (q (q (w 0x299e45084c694cb 0x11b4534c9670e3d 0x129c2458a6b8ba2 0xd6c1af89ac94db) (w 0xd541a5851094df 0x29ce1b9847a94e3 0x29d6133893b01d1 0xbca53bc2df05e5)) (q (w 0x31415f492b9256 0x11b42f886b094f3 0x14542c385a68be3 0xb1253dc50b0afe) (w 0xd440094a7d8a8a 0x298435941818302 0x29861ed89ac86a3 0x29fe1ae80a508e1)))) (q (q (q (w 0x2a0612782590579 0xefc073888f0995 0x28c0724a838072 0x2a1e1978442950b) (w 0x7ca544c48b08e1 0x243c26349fd93fa 0x19a43494a8b88de 0x2a3600183650bca)) (q (w 0x3e2547c2310b01 0x2a460278123016e 0x2a4e26589630741 0x2a560ab85230a19) (w 0x299a54bc3bd0995 0x1c943564a998916 0x2a6e21887258ba2 0x174254ec89510f1))) (q (q (w 0x12745334a9f8e3e 0x1e1c54e87bc9543 0x2a9622e874e9547 0x2a9e38787110e3d) (w 0x2aae2e48aa98ba2 0x1d3a341c6830611 0x16ac26384310136 0x1c4437f86bf0d52)) (q (w 0x161c24585c90e1e 0x1aa608f874e8137 0x2a8a556c4530e9d 0x2a8e3c384b30216) (w 0x1064557c0970879 0x224e44986b69563 0x160a551caa30e9d 0x10f2558cab10466))))) (q (q (q (q (w 0x2ad62c18ab380d6 0x1d3a55bc59908c2 0x1c4437f8ab99372 0x154424585c90e1e) (w 0x173a55dc5870f76 0xb3c08f82f31212 0x154424582350f7a 0x160c3dd874f0512)) (q (w 0x1c8c2e849099576 0x2adc48487d29577 0x225a484c7c51562 0x13c3c3808b0222) (w 0xc4401585d307ae 0x160c11987bb0f86 0xcd41d883b70b32 0x2ade47c85c89563))) (q (q (w 0x2af62c3848b098a 0x2a8a55fc2cf0f79 0x2a8e3c3808b046a 0x2a8c027856507ad) (w 0x160c11987c30f76 0xee44c08abd0622 0xcd41d883b70aa2 0x1f144848a471562)) (q (w 0x242608f8a9887af 0x10ec222874f0962 0x2ac607f80f69547 0x1d3a55ec5d30f9d) (w 0x1b143564ac1889e 0x2a6e0458a9a9587 0x3dc53780a11511 0x131403e808d077a)))) (q (q (q (w 0x1ab435b86c30862 0x224454c86c501fe 0x1efc3dd8a9b0f0e 0x122c25887c70f46) (w 0x2a9c2e746ad8636 0x8c43de82cf0ba2 0xff42c1848b0d5a 0x1544258831b0136)) (q (w 0x2af43e987c31302 0xf5c3e083331546 0x1c9a1ebc7cb0f8a 0xac62e882b10bde) (w 0x11ec20e806f0b05 0x9aa1ebc3d70906 0x1eec04d84f70856 0x1ac411985a708da))) (q (q (w 0x1c4438e86ff0ca2 0x122c2e4870f0e1a 0x84c2c383590aa2 0x15fc2cc87d30b0a) (w 0x2ab43e287cb0a7e 0x15fc2cc87d3148e 0x11fa04dc7c30a7e 0x1074559809b00de)) (q (w 0x14fc2bf85850832 0x19d453b409b87ae 0x3fc07c43d78d8e 0x194633b865889ef) (w 0x19662e882670e4e 0x299a356c0850512 0x2b043e146b1823e 0x2a8e3888a9e948f)))))) (q (q (q (q (q (w 0x1b0c36287170b9d 0x2ab616a82ac954f 0x14340ab8ab90f75 0x1f3c2ad813b0a46) (w 0x172438787110dfe 0x161c2a887c90916 0x15fc2cc87d30b3a 0x9aa37fc09b09b2)) (q (w 0x1bfc3e2470f8ca2 0x2ae60378a508dff 0x26c26c85850dfe 0x1bfe199843a8137) (w 0x1cc6398804f0f0d 0x1f3a560c3350761 0x1f2404d83130ab2 0x9cc09a815c8137))) (q (q (w 0x32c06d876c82bb 0x32e07f82c70142 0x1d3a562c08b01c9 0x1c2433c4ac78526) (w 0x10ba33cc3090d92 0x9d2564c6c11262 0x19f41844acb80da 0x2b36198850a8cfb)) (q (w 0x22c628588b10a25 0xabc32fcaa30cbd 0x2b3e12c82be9547 0x1f3c2ac83f30625) (w 0x11c204dc09b0f92 0x2b4653780f70142 0xc22569c4650879 0x93c2d046818d02)))) (q (q (q (w 0x1bfa56ac57f0b0a 0x5ac28e4ad788ca 0x1cc20b5c4fb0a02 0x295a398c1110242) (w 0x8d403a876d00f2 0x1ef405080a500fa 0x1f2446e80e701d2 0x2545694ad9894e)) (q (w 0x19dc30c8ad90f0e 0x1cc455284c70d8e 0xf1c56083b30056 0x1f3c3e4831306d6) (w 0x122c2538abd0fa6 0x1f40078ad08c33 0x10c428083bd07b6 0x1aac36984c5085a))) (q (q (w 0x1c0c3c386bd0d66 0x3fc088871d0e22 0x299c38d871f0e42 0x1f1c3d187bf0ba2) (w 0x1f0c4c0831b094e 0x122c30c87c115ae 0x2af456a84cf0f96 0x4dc52b46198f92)) (q (w 0x31c0378069034a 0x26c2a68a290ba6 0x1f24189836d0f9e 0xc22359c6190f8a) (w 0x282e1f3871f9416 0x3342168517080a 0x1b5c30686a709f6 0x1af436286770e3a))))) (q (q (q (q (w 0x131c18d86c30d8e 0x2b0452289810f82 0xb7c08c86b30f86 0x1214250838f0eda) (w 0x1efc514847b0142 0x133c1bb856d0f8e 0x174c3e9836d0a8e 0xc4c3e786190f8a)) (q (w 0x10163e5809b0f92 0x1ada306c9650995 0xac43de46198d8a 0x61c05086a78572) (w 0x1ace109854d0906 0x131a35bc08b04cd 0x24243a743d787ae 0x1b5e55e89810d87))) (q (q (w 0x1732484c3710a8d 0x1c4c2638a890196 0x32e24586c10d6a 0x1b0a32fc65f0559) (w 0x1b0e36b8ab5088a 0xd641dc87310765 0x1b0406584c5098e 0x2b1c2d587010e06)) (q (w 0x108420e86ff154a 0x122c36185870832 0x1b5c55e87d3080a 0x1b5e44082f28d87) (w 0xe8428b83bb1415 0x1b4c34b842d09f6 0x1c8c38186ef0d56 0x1a5e2e8831b0e42)))) (q (q (q (w 0x1f1c3df86b306b2 0x1aae3e283fd0ada 0x1f04359c36f0d65 0x160c26789810d56) (w 0x1f4c202809b0afe 0x1b0c3e287cb157a 0x1efc34b46ab8f86 0x10141fe856d0f8e)) (q (w 0x1f2c1ac8abd0fa6 0x61c35343fd8d86 0x133c2c285490426 0x2843e0898107fa) (w 0x107423d847f115a 0x2af4202809b0d56 0xff63e186c30f8a 0xbca34bc8ad0dfd))) (q (q (w 0x1db433580bf157e 0x299c38d849d0e3a 0x1d3c149811f0ba2 0x1bfc222841708fe) (w 0x1f4c04d85830d66 0x1b0c3e283fd157a 0x107434b46a7880a 0x1f141fe86a70832)) (q (w 0x27b21fec4050d86 0x27d425387c506de 0x11ba1fec3fd1492 0x692202c5d114d2) (w 0x161234bc2b30382 0x1a9e18883711572 0x1c042d58233139d 0x16144c080cb0e06)))))))) (q (q (q (q (q (q (q (w 0x129c3e9857f0b0e 0x1aae197843a8197 0x1a9c1b787c50196 0x1064210841d0b32) (w 0x13642a383590afe 0x2b52065c3fd0136 0x1f2406587cf0ba6 0x39a065c3fd09b2)) (q (w 0xc541d243fd8072 0x4e0bc80128d4f 0x14aa2cfc4ef0b3d 0x13bc476452b89d6) (w 0x168627785a08d67 0x1582296c4eb0a59 0x107451f44ed89da 0x66609581988ac3))) (q (q (w 0xc9a28dc4e30a35 0xbec1b3432785f2 0xd9617d836486cf 0x14720cdc12b0335) (w 0x139c2cb451d89c6 0x88609682208b2f 0x87210fc12d043d 0x4a40a6421d825a)) (q (w 0x155e2728556829b 0xf8a1f3c2fd07cd 0xbf41f243e385fa 0x65e095819687cb) (w 0x53a0a8c12902a1 0xbe4192414f8252 0xc8e17c8322864b 0x134a26ac12f09a9)))) (q (q (q (w 0x4bc26b44d3825e 0x1b0e25688f089af 0x21e2369c9250c2d 0x129c54447018966) (w 0x1c6e25688dc8e27 0xa5238ec12d11c9 0xbec54642958f72 0x1c8e49088e08e43)) (q (w 0x29ba398c12b1361 0x12ac549487985f6 0x237625c8a829103 0x2982472c4a71531) (w 0x12b444f48ed85fa 0x23c62538a8a913f 0xa2f1c5e30005 0x176c00145e58bca))) (q (q (w 0x17762ee80028bb7 0x4c2001c5df0005 0x187409845df8c36 0x187630f81308c37) (w 0x6f2098c6230261 0x19ec18441bd8c6e 0xc2633f83088c3f 0x17421a4c68b0691)) (q (w 0x1c4430445d18e4e 0xd2638183488c13 0x18020dec6ef0379 0x1b1430546018d8a) (w 0x180e33b86028c17 0x1a12311c7090d91 0x1c2431346378e12 0x18be384862e8c4f))))) (q (q (q (q (w 0x186a2edc70b0bb5 0x1c2c30f461b8e16 0x19de37d86ca8c3f 0x18722eec6fb0bb9) (w 0x1bec33e461d8df6 0x18ae376862a8cf7 0xa33ec6ed0d39 0x1bb418440038dda)) (q (w 0x17f635d85fc8613 0x1a42303c6bb0c0d 0x1aec351467f8d76 0x178e35d85e28d0b) (w 0x18d2340c6bb0d01 0x19a432646358cd2 0x179633485e48c9b 0x134a26ac2ff09a9))) (q (q (w 0xbfc26b44d385fe 0x135627084d489af 0x135a269c4e109a5 0x13a426f44d789c2) (w 0x14ae0bd852a89bf 0x1b4a2b0c4ef0ac1 0x12dc56246698956 0x1a4608788dc8d17)) (q (w 0xe9a34ec4b71535 0x2414239843301c6 0x247c55d89671262 0x29c55646a3953e) (w 0x1b1616682f28d77 0x246a364c35d14d5 0x146448d46cb867e 0x28d413c46d38a2e)))) (q (q (q (w 0x1bbe0368a368ddb 0xafc37dc1c1034d 0x1c260388703858a 0x192a385c8990cd5) (w 0x24e421747118bc6 0x29434547278b56 0x24862098a4e91bb 0x24962c084150b09)) (q (w 0x18561d3861501cd 0xec249cc0e70f0d 0x2242f2496586ea 0xb742f349b181d2) (w 0x173c48c84709417 0x246616a8493014e 0x28d618e83171359 0x1a9251fc70b05ed))) (q (q (w 0x1f407a4a458bca 0x225644a80e49493 0x9d24eec9dd055d 0x22ba527c2330126) (w 0x2e43c34a578426 0x29a61ec847e94c3 0x110a535c42f0142 0x251c2e64a6f87f2)) (q (w 0xd418f83a49507 0x1b464a386d0806b 0x1c9a544c67505e5 0x1c2c1794727810a) (w 0x2a362b885cc9517 0x153c549c1c509d9 0x2a6e03e84409533 0x1c9a556c085085d)))))) (q (q (q (q (q (w 0x17a42d547278512 0x155c34086ea8bd3 0x146a55cc1b9156b 0x120255fc61b0dba) (w 0x1a421e4ac586de 0x2b4603e80fa958f 0x24aa56bc2130ae9 0x1a241924ad9859e)) (q (w 0x2842404adb8bca 0x2b7e1ac847a95bb 0x10f2570c0a10d15 0xb3c4394ae387b2) (w 0x1bbe03986ee95cb 0x4ea573c3150885 0x1c7c1f24ae98f92 0x2bae0b9851a87cb))) (q (q (w 0x1192576c89b0b4e 0x47c1794aef8622 0x2bce35484ca95e3 0x2bd6220806d0875) (w 0x142a57bc6e90aad 0x1f4a57cc32d0a42 0x136457c4afb954a 0x2bfe16e813095fb)) (q (w 0x2bec580c6a914cd 0x2c1626c8ad49607 0xc742188009074d 0x2c2626c8546960f) (w 0x532581c48b1605 0x16b40b4800504c2 0x145c1a483a509fe 0x1f1c3158309077a)))) (q (q (q (w 0x53643f8a1f0f7e 0x145c11f868115fd 0x29942d385cb02e6 0x53435083e70b12) (w 0x1efc3e385510932 0x2a7c4a3887f0f46 0x10c420088910d32 0xc6c48f8931085a)) (q (w 0xdfc1bd83a082d3 0x6c00485e48693 0xbd2315c3a50742 0x15ac0fa828d15fe) (w 0x1a0c31583b90982 0x5cc28a85170d02 0xf9c2c48a650b4e 0x5a41a4814d0d42))) (q (q (w 0x1a6421684310802 0x224433a893110fe 0x1f1c18d85d1123e 0x2c0c3e987a30f7e) (w 0x10b20a6c9810f86 0x2e407a416987ce 0x1a92070c0e10f0e 0x10b421883e70c56)) (q (w 0x1f3456f85348c57 0x21fc1ec8a7b09b2 0x1f1454f86e5123e 0x220a352c3150fa2) (w 0x1f3204dc09b0a42 0xc541cc809b0a6a 0x1b3434f84d502d2 0x1f1c1de86811292))))) (q (q (q (q (w 0x1f442a887cb0f7e 0x12041c6837294f7 0x1e1c18a80b90136 0x1f4453d888d0c56) (w 0x1f141cb87a30f7e 0xef4340409b8f96 0xbac16e84cb0262 0x29942e58291051a)) (q (w 0x12543b6809b0b12 0x1f1c2a8849d0932 0x2c0c3e987a30f7e 0x5344c087c3090a) (w 0x251c372891f1262 0x22444808699153e 0xef418b862a8137 0x11fc44b8a60911b))) (q (q (w 0x2bb2530c3d90856 0x2ba253dc91f10fe 0x9d429181ab044e 0x9ec4e7856b0262) (w 0xbd417981f502da 0x1f453d85950b8a 0x13041ce8a61085e 0x12143d187c70772)) (q (w 0x247c49885d10cea 0x89e24e876d0f96 0x1f407f802b01c1 0x1f341b085e481c3) (w 0x3841d183591612 0x29ec2e086a5085e 0x1db418e82270996 0x1a7c24e84d502d2)))) (q (q (q (w 0x1a0c4a486dd0d9a 0x12143e3861f0d02 0x1f143e889010f96 0x24c44488699111a) (w 0x12643df87a3123e 0x187c36e8a7a844f 0x10c407083a486c3 0xd841de83170996)) (q (w 0x127424c85890eda 0x1f4c3df87c7044e 0x26043e18b030f8a 0x1a6448f8931029a) (w 0x125404d88911202 0x169c57585aa8137 0x53612f821c81c3 0x89e30f86dd01c1))) (q (q (w 0x84c12f82750f75 0x187e13d807d0aee 0x15ca04dc09b0f9d 0x2bf406546a587c6) (w 0xdb42a340cb87ea 0xef4579488d8ab2 0x1efc3e3858906c2 0xd8627888911202)) (q (w 0xc2c1888465158d 0xfd40658a7308fe 0x1f4c1cb83610fa2 0x2c0c3e2809b090a) (w 0xbd2065c4950932 0x4c416e85cb036e 0x1e8c3e384c1051a 0xe8400d836686c3))))))) (q (q (q (q (q (q (w 0x13cc26889cf874a 0x1a3c34f83610d4a 0x145c33d86811292 0x29942c485a70a32) (w 0x174433a87bf0f8e 0x251c48f887f0dea 0x12644488699153e 0x2f423f4361892a)) (q (w 0x1db424283f509e7 0xd843e5467b893a 0x1f4421187d30196 0x2c0c3e2809b0cf6) (w 0xd34232409b8f9e 0xe141bd85348197 0x1f4c552809a86c3 0x187e30f842e8137))) (q (q (w 0x2c0233dc5e70dc1 0x23e4263409b8136 0x131a530c5cd11f3 0x1a9253dc2f31206) (w 0x2a9404d4adf8e3e 0xd3c286409b8fa6 0x2b242634ae98a26 0x2bae12c85a09593)) (q (w 0x392576c30b15dd 0x8d41624907920e 0x2bce33582f695df 0x9d257fc0710901) (w 0x2aa42e64b0180de 0x2c2e04484329607 0x21e2586c2cf0b95 0xc6c2164b0f8112)))) (q (q (q (w 0x2c4e2d285cc9623 0x173258ac0730e11 0x1f45714b17858e 0x1c41b984809633) (w 0x8c4139437394e6 0x2c6e13d82f294e7 0x2c76250849f0625 0x151c2a783931525)) (q (w 0x187431881989527 0x2c8645084c8963f 0xd642b985c10a69 0x2e423f848107b2) (w 0x1a9a591c49d0eda 0x1a9e07e84410056 0xc4a592c5590a8d 0x692593c46308c2))) (q (q (w 0x2ca62a3854f0aba 0x219a292c5250a15 0x11ea433c417071e 0xb3c1794b2b95fe) (w 0x2cbe16782f4965b 0x15ca598c02900c1 0x9e2599c91f0dea 0x2cde04b8b35845e)) (q (w 0x11ca59cc2590b3d 0x141413b4b3b86b2 0xf8458845bd8b7a 0xfec2c247258e4a) (w 0x2cf604080e49623 0x2cfe1c9838d08f5 0x2b721c7c38f0625 0x8c415f4add890a))))) (q (q (q (q (w 0x166c11585829683 0x26e55e809a9687 0x16025a2c67909ad 0x2d262bf8b4780e6) (w 0x2d2e26b86230bbd 0x2d36027812301f1 0x142a5a7ca931655 0x13c07c4b51865e)) (q (w 0x2d5620888ac96a7 0xc4a5abc3691655 0xc0c1924b5986d6 0x7c2f287210d12) (w 0x10b4236846f0022 0x30c49c4721885e 0x10b41ec84830142 0xec41d983150056))) (q (q (w 0x25f604a897c9273 0x246a5adc1c50349 0x186c3214b5d82ca 0x1a341b246438402) (w 0x113c55643659292 0x2ab600f83648d1b 0x2d3a5afc3b91641 0x2c742404b4f86de)) (q (w 0x164410b857496c3 0x10b4008832496c7 0x1b42204325885e 0x1c825b2c6ab065e) (w 0xca457a472187c2 0x2d5620b8b5496cf 0x24043548aa5098d 0xdac5924aa59122)))) (q (q (q (w 0xdbc57f88ac964b 0xfa404b8a8695ff 0xd5c1b4831302b6 0x5ec3e48b65123a) (w 0x2dae2c485cc96d3 0x13f25b6c887098d 0x3a25b7c5190286 0x8e438e4b718116)) (q (w 0x2dd61ac83b296e7 0x165e34086f90b2d 0x165a37cc38b1445 0x2aba5bbc247080e) (w 0x16642bf4aaf87f2 0x173c5bb85c896f3 0xfec063848296ef 0x2c5e2c38b1696f7))) (q (q (w 0x27625bec36b0761 0xfe421e43c7878e 0x2af655e87d293b3 0x15aa5bfc3751239) (w 0xca44b24b818aa2 0x2e0e16785cc92cb 0x1c82552caa51579 0x131c35e8937121a)) (q (w 0x2af6324821c8e43 0x160a5c2c1870a79 0x2d4258bc2bf162e 0xebc23e451f8a3e) (w 0xee44444b878886 0xc544cf48898b4e 0x2e262428afe933f 0x1f124c0c5d31301)))))) (q (q (q (q (q (w 0x1f04552848b1712 0x16244444b8b8136 0x144c28a87d316d2 0x22261978b510a3e) (w 0x169c35283410e3d 0x132c2e987d30b12 0x2a7c35e86fd0de6 0x22243e584d11132)) (q (w 0x126424a87bf0f8e 0x1f34552848b0f8a 0x1c7e04d87c10f86 0x2b7a444c51f15f5) (w 0x174c3e9858908b2 0x1f2c2688a9f0de6 0x1f1c3e1871f1112 0x122c24c84950f7e))) (q (q (w 0x1f3404d87c1154a 0x169c1a082268e3f 0x89e35e86fd0996 0x187c444c3d909e5) (w 0xfc423f461f8b56 0xac18980e70142 0x1f2428583b50a42 0xc54444842c8f93)) (q (w 0xee449c83690f92 0x187c38289010996 0x1f1424e876d090a 0x21ac04d87c10916) (w 0x16241138989126e 0x2a9424a849909e2 0x174c3e987c70f7e 0x1f3c5c584df0e3e)))) (q (q (q (w 0xd044a4461f8fa2 0x10ac00c84fb0bae 0x28444a80e70112 0x17042b983d908fe) (w 0x24e41ac853d0a6a 0x1bcc50f84cb0772 0x1af42f68ac30dca 0x22644488a9f123e)) (q (w 0x1f1c30f87cb09a2 0x125424287a30f7e 0x2a9424587c50932 0x1c7c3e6809b0f82) (w 0x1f443e78b8b09be 0x137c38f84231302 0x187e3e887cf1716 0x1e1c05c83f708fd))) (q (q (w 0x121424e876d0c3e 0x1c7e552848b0f8a 0x1c241498ad90f79 0x26242bb82130e9e) (w 0x174c3e98589044e 0x1f3c3df87c709e2 0x12041b7847f07b2 0x1f043e284850172)) (q (w 0x1f4430f87870136 0x125424c849d0eda 0x2c8a113caa50916 0x134454f86e50de6) (w 0x2e4240836f0f9a 0x1f14242849d0eda 0x26c3e08aa50916 0x1f2c52382268137))))) (q (q (q (q (w 0x187c3c3871f0136 0xfec279409b8fa2 0x12743b6809b044f 0x2a94242848b0f8a) (w 0x1c40348a868137 0x142c1ab88b08c3f 0x149619585248e13 0x10ba1c8c3910625)) (q (w 0x1aa404d471f87c2 0x1aa61f0842c8137 0x10ea3b6c5891255 0xafa3c3c32907f2) (w 0x24c07b47a3846a 0x1f0610982728f7b 0x1f1e10e864d0d05 0x9a23e4c08114e9))) (q (q (w 0x16242f447cb8ca2 0x1f3622787508bd3 0x299a3e7c11f0ea1 0x1f7423f87d1890a) (w 0x1f6c3a8844f11ca 0x13c4e8806d012a 0x1f52444c7cf01e6 0x1d42458c2c70582)) (q (w 0x174c49cc7eb08ba 0x102412049818fce 0x3340b681b50706 0x2cbc45841b5819e) (w 0x174c3f3424185ea 0x9040c381de8813 0x9062e886750c82 0x1f3c25481fb0056)))) (q (q (q (w 0x291e16688729163 0x2d4060876f0faa 0x7ec25487cf1162 0x250c3e788e49163) (w 0x30c3ee87e70ba6 0x12741eb4a758846 0x1d443b7829307af 0x1f3c44480f70246)) (q (w 0x108c2e989430fd6 0x1f9c02787d9096a 0x2226458873314ea 0x22c616f849d129d) (w 0x12d41df87cf1145 0x13439988fd0f9a 0x1f523e6c8890f76 0x222616382cf057e))) (q (q (w 0x23943ee80c30481 0x1dba120c1fb0056 0x3fc08b80f7016a 0x110c1d7848294eb) (w 0x1f740618aa587ee 0x16453a8241094e 0x1f6c04a81d300b6 0xa4c3f542418f9a)) (q (w 0x1f9c53b85d315b3 0x127426386c70cea 0x48c56fc7510ede 0x3dc05a8ade95f7) (w 0x13c4e887cf15f6 0x1f6c04a82410e66 0x10243f542418f9a 0x90256fc45d13a3))))))))) (q (q (q (q (q (q (q (q (w 0xc5430642419302 0x12ac21e8443088a 0x2bee0d182c48c1b 0x90447e84ab1141) (w 0x228424584c89143 0x29d430683f70fba 0x23f401584ab077e 0x1eec04a804d0e66)) (q (w 0x9063e687db0482 0x16c120812701f5 0x1fac22e88e48c1b 0x1d443f385d30f9b) (w 0x3fc30680b90fba 0x153a306c24101f6 0x1c2c47548a189b2 0xbcc14989d091fb))) (q (q (w 0xb343a880ff0cea 0x3ec091876f0faa 0x29d6399824100d2 0x29d43638adf098d) (w 0x1f7425384930182 0x1dbc3a880ff0186 0x90403480fb0246 0x233c076860d0e66)) (q (w 0x2543ed460d8482 0x23643ee48cf8952 0x3f403684850916 0x1f5253ac2410c1a) (w 0x160c58b85871706 0x18344444adf8c1a 0x1d4422787da9113 0x233c07e4b17812a)))) (q (q (q (w 0x1fa2467c2410c1a 0x1fac14985e915be 0x1afc4a387e70ba6 0x1d4453a8889098e) (w 0x3f4036806b162e 0x90430680f901fe 0x117453345e9919e 0x11741498a7a8c1b)) (q (w 0x222605485e48fd3 0x233e14682d905e5 0xb6417982430b99 0x7dc0fc85de94eb) (w 0x27264e48b2e94f7 0x2ac2f14adf859e 0xb2414582f2962f 0x7dc0fc81309647))) (q (q (w 0xb0412682c496d3 0x2e2e2c485729707 0x2e3620c84110afd 0x7ba5c7c0830ea1) (w 0x68c1604b918416 0x2e5626c8b8c9727 0x7ca5cbc20503dd 0x1e225ccc9fd02be)) (q (w 0x15b452f4b9b8bd2 0x7c44e181f2973b 0x24d604189349387 0x14325cfc20b03e1) (w 0x14c1da4ba182aa 0x131c487846c9747 0x15241c68370921f 0x57a5d3c54f174b))))) (q (q (q (q (w 0x136454c4ba982f6 0x166c2c04a999612 0x5540f64bab8456 0x36c0e58026975b) (w 0xcac18940d981b2 0x17340c389dc81b7 0x51c4e189f48397 0xc541d785eb027a)) (q (w 0x278c30b80690886 0x27e426888e108f2 0xa2410d82a113ca 0xda44f48b270f42) (w 0x25e430b88e113c6 0x27dc3c545eb895a 0x238423c84770bd6 0x22ec3cf45eb895a))) (q (q (w 0x279427884db0bd6 0x17ae25688e108f2 0x185c2f5861f0f31 0x185a2f5c4ad13c6) (w 0x1daa45dc9e30c3e 0xf3c3ce49dd822e 0x1a423e4baf93c6 0x2ece23d88e09763)) (q (w 0x15aa5dac48311c1 0x77c27d81f50a2a 0x161449188a512ee 0x6444c284db0cc6) (w 0x199a5dbc9730a5e 0xabc2c3865d0e1a 0x153426e81870b06 0x2edc4fc8b290ccf)))) (q (q (q (w 0x11ec20b83130726 0x10f43c5876b05aa 0x1a4063806f017a 0x1444fa8bb50142) (w 0xecc18a83290056 0x25e41fb879d0762 0x2ebc4f1891d11c2 0x9ec4cb49f98c2e)) (q (w 0x1e7c4f589bb04ea 0x1dac594cb270bd6 0x1bc05e843d0b0a 0xcbc26d83f700d2) (w 0x25e41b483b513ca 0x23844fc8617175e 0xa244cb4bb593c6 0x27ac2e987a11376))) (q (q (w 0x105c3b5843d012e 0x1e7c4f4847f163a 0x136c1b4831314a2 0xca45da832f13ca) (w 0x27e45d783f7076a 0x25e4470861713c6 0xc4c20b847e932f 0x16825dac369175f)) (q (w 0x137c0ad8583026a 0x26e25dbc50b0a22 0x193c4dd8bb98dfa 0x51c2c282690f3e) (w 0xd5c5db897309b6 0x27d44f28bb5061a 0x1ac034807d00a2 0x10ec59387a10512)))))) (q (q (q (q (q (w 0x27ac4bc836913d2 0x265c1d78443012e 0x23844fc861707ee 0x4f40f0497393c6) (w 0x27d604b8616932f 0x10ec22185eb13d6 0x25cc3ce45eb8c2e 0x27e616f876a92e7)) (q (w 0xb1c16782bf0f15 0x17ac2c2879f0eda 0x2c9c3d0844509b6 0x185c21d89e9023a) (w 0xec44b9872d12f2 0x27d44f5828900d6 0x2c9c3d089e90886 0x278c4bc86170876))) (q (q (w 0x2ec65d888e0976b 0x219c5d885eb08fd 0x110c27888e1176a 0x2ed64bc86170876) (w 0xda41d888671761 0x25e421d8443176a 0x2ec647089e30c2e 0x1bc43b688af13d5)) (q (w 0x1e742e987a11376 0x161416a879f12ee 0x136c063806f0f16 0x1dac08b848509e2) (w 0x278c5d88329163a 0x1cb44bc88e10c2e 0x10dc5d9848312e6 0x185c5d888e1088a)))) (q (q (q (w 0x10f40348482822f 0x45e30b88e1022e 0x1e844dd82891329 0x27d44f5879d0ba6) (w 0x24843b5843d0f3e 0x136c2428b1d082e 0xc4c4f4811d09e2 0x45c4bc832906d2)) (q (w 0x278c30b8bb111c2 0x2ca221bc9730e5a 0x1bc3b5843d124a 0x10dc23f80bd00d2) (w 0xda418984f109b6 0x238408b89790652 0x45e4f186171762 0x45a1e5c3cb0761))) (q (q (w 0x45e30b88e107ee 0x185a21bc641132d 0x10ea378c8e107ee 0x10ee4568a5310ce) (w 0xc4c59f86670a8d 0x10f43c5841705aa 0x1dac03480c700de 0x28421d8329163a)) (q (w 0x279437888ad0906 0x278c30b8979022e 0x1c2208bc4f111c2 0x137c593831315f2) (w 0xcbc4bc89e506d2 0xfd44f181170f32 0x10ee470861707d2 0x27ac38382890f95))))) (q (q (q (q (w 0x27a403e89f50b4e 0x2c9c54387a11376 0x4f457a84450876 0x137c28585130a2a) (w 0x1e6419789790f3e 0xda44f28617022e 0x2ee221dc9e311c2 0x9a42c1864f0b0e)) (q (w 0xd5c288813d00d6 0x105c4f583130512 0x1f44fa87a113d2 0x2a1c2f58b2708fe) (w 0xda421d83f510ca 0x1e6419788e112f2 0x10ee30b89e3022e 0x2bd443383f708f9))) (q (q (w 0xcbc48e88e112f2 0x10ec45d89e30c2e 0x160a08bc1170f32 0x2acc492443b80d6) (w 0x12b408b45eb971a 0x185e0ea8536822f 0x2eba333c64103bd 0x10f41a686f19452)) (q (w 0x25451548bb8886 0x61c16689c891c3 0x3fc0f881f303ea 0x25de14189f292e7) (w 0x71c4bcc24d05cd 0x27261678992932f 0x3f44f1c06b057d 0x1204209838e93cb)))) (q (q (q (w 0x27a61a5838f8906 0x2e640af81330351 0x261c1da49eb9386 0xed24f9ca33130f) (w 0x15542e548b5916a 0x28ae470811693eb 0x2544af4a3393aa 0x19544ea81171567)) (q (w 0x2ca61fb8a1895eb 0x26ba59fc3f50b09 0x28ac4094b8d835e 0x28ae4ea84a90956) (w 0x27540938b1d08fd 0x10f41a684ab1032 0x3bc07883f70886 0x204c08b8a2b009a))) (q (q (w 0x2bd44ea84a90956 0x2ebe0ac82769457 0x14c5d8c09301f9 0x2ed608b8a2b1767) (w 0xb1c16782bf0fe1 0x20b42b7853c976f 0x61c0d183590b9a 0x27dc1628483090a)) (q (w 0x19b43f886e3128e 0x25dc179821b0cd6 0x3e407f89bf176e 0x1ac5da87db00fa) (w 0x14c07e875900da 0x12a441881171456 0x26fc5db899292ef 0x160c23f8587090a))))))) (q (q (q (q (q (q (w 0x1f6c035806d12ee 0x3e407f80fd0952 0x2ed408b8a2b00a6 0x45c515805311c2) (w 0x20ea4bbc1170186 0x3ec0f781270416 0x3f42538977016a 0x26fe08b8a2b00a6)) (q (w 0x49c18881371661 0x16ec0c08465053e 0x20ea0c0c27502a6 0x27ac5d485430ad6) (w 0x25cc4df81e50302 0x3043f980a101f6 0x2d43bc861f00de 0x10f422183290752))) (q (q (w 0x28ac02980fd00e2 0x129c4bb8825022e 0xf3c41d41818952 0x60451280fb024e) (w 0x28ac02980fd016a 0x2544bb84a7022e 0x12a42538977104a 0x187c07b4181822e)) (q (w 0x235c4ea8117012a 0x144c0bd815a92e7 0xa0c3ad415b8a16 0x26fe08f875a92ef) (w 0x26fc391809501f5 0x281c46b811712ee 0x26451c472392e6 0x25cc46b8181022e)))) (q (q (q (w 0x25cc39187dc92e7 0x133c29e4723894e 0x25de04a80f692e7 0x26fe2a78b5b0a8d) (w 0x1ef24f5c0950eb1 0x144a512c11701e6 0x6444d54a2b865e 0x19ac44281df030e)) (q (w 0x7ec1b782f7105a 0x1b4334873b0906 0x12a408f8283012a 0x3cc035804f0056) (w 0x2bd451285e90e46 0x45c25489eb022e 0x45c4af872281e7 0xb344e540f381e6))) (q (q (w 0x28406289530322 0x27a41d94669822e 0xcb4189495f876e 0x3cc06180f89357) (w 0x56a079c723022e 0xdbc2a74723865e 0x27a62b2854c9397 0x27ae0a48141135d)) (q (w 0x161c28086d10b99 0x1b462c28583099e 0x6ec1a081731235 0x173c124840f0706) (w 0x33c26682650b9a 0x194c38684ff019a 0x1974452860b1202 0xab433186650cc2))))) (q (q (q (q (w 0xb54368883d0436 0x3cc05080ff093a 0x51c40387af106a 0x1f740c084a70f8a) (w 0xc5422284a70ef2 0x281c51b8443087a 0x281405a806f00e2 0x3b40c080c30c3e)) (q (w 0x45a076c0f3022e 0x177a076c0ed01fa 0x1bcc2bb42498c5e 0x198632081dc899b) (w 0x1d6a331c4a70e79 0x129c3e246d1894e 0x289610d8264940b 0x13a42758b511085))) (q (q (w 0x2bd625387dc9473 0x2a1a502c1811409 0x22d61978a21116a 0x10d62088435116d) (w 0x1b42510c4a71079 0x13844d746d18506 0xcbc2884b3185fe 0x45c04a80ec96b7)) (q (w 0x2ed6255881881db 0x2ee61ab834f0881 0x2ca2076c0ed1465 0x3b4079811701e2) (w 0x7342764a3393aa 0x10f419686f09777 0x2ef61fb86f18886 0x28cc5da80f101de)))) (q (q (q (w 0x45c07980ed13aa 0x2ee42db846493ab 0x61c16386389467 0x2ee61fc84de976b) (w 0x3cc07880ef1549 0x2efe08b80ed13aa 0x26625e0c1fb1409 0x3cc01580ff0da2)) (q (w 0x27540278663140a 0x1b465df811701da 0x137422183af137d 0x28dc117823300e6) (w 0x60450386d10482 0x45c4ea80f301e2 0x28ca5e1c0ed177e 0x2a1c5b285110822))) (q (q (w 0x45c0788bc3065e 0x28ce07689d501e6 0xcbc5438bb90a25 0x280c0c889c09773) (w 0x1b441208a37045e 0x28cc5048bb9140e 0x6045df8a050cc6 0x3cc078802b01fe)) (q (w 0x45c07689d5009e 0xc2c47789648483 0x23be0fd8b2e8da3 0x3b40278bc10cc5) (w 0xafa4b2c9d5022e 0x86c50182c5176a 0x96c0ad84cf0af2 0xcbc07780ff0302)))))) (q (q (q (q (q (w 0xfe4510807307b2 0x45c07889d5150e 0x78431d86f301e6 0x2814120813d12ca) (w 0x19c231dc0ed0056 0x18ec57a827504f6 0xac07f8a8700e6 0x3cc0788241027a)) (q (w 0x27540278663140a 0x282231dc11701da 0x4f428084d1137e 0x288426e822f140e) (w 0x110c1d783150466 0x18ec0b08a3700e6 0x45c07882410302 0x58607689d501e6))) (q (q (w 0x1b643208bc103c1 0xac502866302c2 0x2754120813d009e 0x2754552811701da) (w 0x45c07680ef01e2 0x60449340ed81e6 0x1b407e40f181da 0x277c4af41618186)) (q (w 0x61c31c42418caa 0x3b412088d68c77 0x198e1dc8b748483 0x9dc338c06b04e5) (w 0x18ee31d82c48db3 0x1bee06286fb0589 0x249e07684a9105d 0x249c4ef89e90765)))) (q (q (q (w 0x1cea4b2c0ed0caa 0x61c1e78adf03f6 0x3fc4ef89650766 0x195449384a901e2) (w 0x254c07980ef0142 0x3b446b8117018a 0x20b44e2866881df 0x45c05c877701de)) (q (w 0x235c07880f301fe 0x3b42e984a91066 0x1b42c140ef924e 0x1ac2c388310cd3) (w 0x117424e89930eda 0x3f43ac87770526 0x20cc07f804f0246 0x8542ef49658ba6))) (q (q (w 0x15543ed85d7027e 0x77415585391762 0x221432e86e306b2 0xbc019866b12be) (w 0x7ec4e088ef0056 0xb3c0c889650e76 0x20143d6882901fe 0x1bec15f402f904e)) (q (w 0x19ac32782670426 0x1f43ed893f05ee 0xce07f80fd1762 0x137c0ef818715dd) (w 0x20ac3358513110a 0x26a44cc82f7027a 0x7ec41987db127e 0x8bc5db863a8df7))))) (q (q (q (q (w 0xcc01583af0df6 0x120a31dc1fb01fe 0xb7c3bb46fb962a 0xca4b2c12312ca) (w 0x22140ef802b0482 0x1d6414982f70cd6 0xb3c3f882c1030e 0x20a407f8181058e)) (q (w 0x1cec0fd85d31066 0x3cc46b80ef12ca 0x195449384a9022e 0x1bea019c0f101da) (w 0x277c5bd42418c76 0x174c07881810482 0x249c07789650e76 0x45c079865511ae))) (q (q (w 0x120a0c0c0ed0952 0xbc41689df07f6 0x3cc08b818112a6 0x249c07888d70caa) (w 0xbe07780ed0952 0x2dac25d89c51255 0x251c01788310b12 0x7ec01982f50cda)) (q (w 0x20cc07789650e76 0x3fc08b85d30952 0x195449380f101e6 0x4f40ee402f81da) (w 0x85416882aa8067 0x3be1a7833481db 0x26ba078c5871255 0x153a010c0210046)))) (q (q (q (w 0xe92011c549071a 0x11c44b40f38636 0x606045842e822f 0x1fbc3c780a30ee9) (w 0x1e74051877e8483 0x156c2a442d18ffa 0x215418d83a68977 0x2eec160463b903e)) (q (w 0x174232ac0230a92 0x20a616786fb9402 0x235e0cb85e30c65 0x4ea493c0c50589) (w 0x249435949538f2e 0x2db42d549658b02 0x26a657483309333 0xaf24e0c4d90a19))) (q (q (w 0x1c42c149d584a2 0x5f40bb81ec93bf 0x280618a851293d3 0x280e0ce89fb0581) (w 0x207a4eac24b13a9 0x145c5a24a05877e 0x1e0c22e8748940f 0x20fc22e875a9413)) (q (w 0x28ce24687709443 0x2a962f386cf09a9 0x286256fc0b512ed 0x3044bb4af587f2) (w 0xfdc4c688e092ef 0x3f2470c1a3018a 0x314160498d812a 0x2db602c80fc968b)))))))) (q (q (q (q (q (q (q (w 0x2dd6245849d0ef1 0x1d12410c5891041 0x13443f147458b12 0xd7c1ad88ec976b) (w 0x2e9e0d18ba6976f 0x2b325dcc1a30a9d 0xc3e274830f09d6 0xafa4f8c9f11315)) (q (w 0x2b36063848300e6 0x254a4efc9df0f45 0x12ea5ddc209040a 0x11743a54bbf833e) (w 0xf5618883d49783 0x2f0e09981a913d1 0xe8a0a6c2390299 0x12c41ae88910d32))) (q (q (w 0x2f1e01581ee978b 0x2d725e4c2830e95 0x47c3a54b5d86f2 0x2f361ae84709797) (w 0x11fa5e7c3d30625 0x64429b4bd1817e 0x2f56245879297a7 0x2f5e3b581150e95)) (q (w 0x2f661ab834d1105 0x254c5edc155137d 0x15fc2c2859b046a 0x2c943ce4bdd89b2) (w 0x13643cb85990626 0x2d1e19584d9168e 0x254c5efc5270a19 0xdac584855d17ba)))) (q (q (q (w 0x15fc2cc859b0626 0xcac26c8797168e 0x11242288aac8abb 0x2434216846d08de) (w 0x124c2e4870d126e 0x1e4c48580dd0ed6 0x1e543c683fb00e2 0x168412c83d90f22)) (q (w 0x2b540338b490b0e 0x2c242a88393072a 0x1e5c188837706d6 0x1e841cb84d90a5e) (w 0x148c5ed850c872b 0x2a640e2823512a6 0x71626c8b090a9e 0x145435d899d0b4d))) (q (q (w 0x70c06e8a310ed6 0x84c0d286970266 0x148c2b541c38f16 0x70c5df8bbb12a6) (w 0x4f447441c38a86 0x1c6428686510893 0x15444a985c90a46 0x11340e185490976)) (q (w 0x70e3c482130916 0x73c0e680dd0ed5 0x73e2a884ed1232 0x4cc0cf852d1461) (w 0x14340bf81f088a3 0x11444a981a502aa 0x1e2c0e181cf12b6 0xea411a823300de))))) (q (q (q (q (w 0x242c0e28359075e 0x161c2ce84210f26 0x24941f9857f115a 0x1e841ca83131242) (w 0xcbc19587910aba 0x70e18a84d90f2e 0x226437e89d70b51 0x161c0e1878f0962)) (q (w 0x73e3d084d90afe 0xcc40e786f10f25 0x5542868ae90a2a 0x13643cb8953034a) (w 0xc4456a41a58386 0xd3c19886f106e2 0x694099819f1462 0x8cc037806b0f12))) (q (q (w 0x13643cb8073045a 0x24220d2c2350386 0xfe4198830b07f6 0x13642a181a50b0a) (w 0xfec1b841a58386 0x70c3cb830d15aa 0x73e26c81a50046 0x1bc03586f10661)) (q (w 0xc4c49281c307de 0x1e5c0d28023039e 0x694011837109b2 0x7120d2c1c309b2) (w 0x24941f5857f0b3a 0x9d20e2c4d90622 0x71456a41cf92ca 0x69426c879707f2)))) (q (q (q (w 0x1c9a0d2c1c30662 0xe563a581c588a6 0x114c39382750f11 0xf64039806d0e96) (w 0x2d242c38ad50d66 0xc3419687911252 0x13643cb87a1034a 0x174c3ce41a58386)) (q (w 0xc441b841a5834a 0xea62cd8b488387 0xe521f7c27502b5 0xfec1fc87911216) (w 0xf6403682750f12 0x1674127825515aa 0xea45a487a10b0e 0xfba127c4d90f2e))) (q (q (w 0x10542bd85a10b6a 0x5ec1278953033e 0x694289806d1106 0x1364039858109b2) (w 0xea6119815a872b 0x67c1d483950b09 0x144c0bd824f12a6 0x93e0d2888309b2)) (q (w 0x69444185630f39 0x69626c824f0a92 0x28fa127c36f0765 0x2aea1cac11f0506) (w 0x1d4a1d4c4d1114e 0x1da21f7c80108a6 0x20ca20ac44d089e 0x204a210c4151156)))))) (q (q (q (q (q (w 0x1d8a228c757089e 0x136c2c2455d889e 0x15ee0d2879e8ac7 0x7c22ccc0850e95) (w 0x21a20bdc17f02f6 0x2cf22dac30b06ea 0x30407e46978202 0x121423f8b748d77)) (q (w 0x444090872c8e4f 0x226c1758a828f2f 0x229e24588e5153e 0x1f6a455c0470fb1) (w 0x12dc0c04909971e 0x1c7e257871e8303 0x29fa485c19f172d 0x12e41fe49198962))) (q (q (w 0x236e25988da87fb 0x2242490c4b716e1 0x4bc5984929895a 0x25ee4bd8ad492a7) (w 0x165a1f2c2fd07c9 0xbec1b2459789ce 0x1c96258872486cb 0x22c246bc12b11ad)) (q (w 0x30c4f848b18232 0x27c625a8b06933b 0x1b4a4f5c12913d5 0x12dc49a46d389c6) (w 0x12de25b89b0926b 0x1c82351c4b90d45 0x12a43464721894e 0x12be25786a88953)))) (q (q (q (w 0x277a346c46316cd 0x12c436446a9846a 0x1fa608f87e88d93 0x12a4d8c05313e5) (w 0xdd2025c5dd0bea 0x16842c045f588ee 0x2043a945a1924a 0x11fa4f9c7d513bf)) (q (w 0x134427e4a7f890a 0x2a661b7895e9507 0x1dd2556c5071751 0x9d256ac72b077e) (w 0x2d43de4b07849a 0x24c11982789663 0x2d1e2da8334967b 0x2ba429649b19362))) (q (q (w 0x2c043de452d8a1a 0x8c2764b678126 0x214409d4b718a92 0x26a64d48512971f) (w 0x24c4ac80931601 0x2e5e2c488309603 0x18925ddc35d0a79 0x67c0f64bdb8346)) (q (w 0x2f861c6855e97bb 0xed2030c05100c1 0x2592295c1f10a56 0xf842b94be38462) (w 0x2f9e229874a97cb 0x4ea5f4c4e90275 0x162442f4beb8446 0x1e0c249883e97db))))) (q (q (q (q (w 0x2fc62c487ea97df 0x17925f9c3f50afd 0xb945f54bf580fe 0xb125fbc2c50582) (w 0xd345114bf980d2 0x9e2511c43d0886 0x15225fdc15900d2 0x9d25fecb710392)) (q (w 0x5641394bff812e 0x29fe1ec8a7e9803 0x9d413b815717d5 0x2aa65548b6a9807) (w 0x18aa602ca7f0aed 0x6943cd462b8636 0x2645d741a58f3e 0x301e10d82668f3f))) (q (q (w 0x27564ea89e917d1 0xe9a4f4cacf151d 0x160a567c8910d32 0x206409d4c09962a) (w 0x22c04087589033 0xbc30687529817 0x242660589088c1b 0x51c605c0810ec1)) (q (w 0x210e421813a981b 0x215a330c6610ba1 0x22ea607c7eb028e 0xd5c43248bb87ea) (w 0xd4c432434f869e 0x107421d434b8696 0x28a445d834f0626 0x18521a7c3f508fe)))) (q (q (q (w 0x11c1d343538972 0x22c134443b8636 0x77400c8b8c8c2b 0x22c4974c1183c2) (w 0x2f8c2d88a8e925f 0x30562d885829827 0x77260bc4190d65 0x15aa60cc2c1030e)) (q (w 0x4241794c1b879e 0x159c5fe4c1d8506 0x19a413a45678a92 0x1ac3344c1f8466) (w 0x1d8408487988cd3 0x28fe1428a3e9843 0x28b2611c2310b05 0xbc44c4137826e))) (q (q (w 0x168411b8952945b 0x84c0fc81f70036 0x23a40ee81e30012 0x1f6c49f814704d2) (w 0x1682612c5a3099e 0x1fc20aec96502ba 0x57410982311052 0x17443208651184a)) (q (w 0x14cc26785a3005e 0x134441884f103a6 0x170c2d28a8a82bb 0x1bae3758556984b) (w 0x1ac601786b10eb1 0x188c2d3858909ad 0x226a613c5df0da6 0x1254613828d0b2a))))))) (q (q (q (q (q (q (w 0x21fc21086b10932 0x20140fc81f7123e 0xbc41987ad104e 0x14ac2a18c1a8d63) (w 0xf3c02881ef0766 0x2e5c54787f08a57 0xbcc2d482cf0b0e 0x174448f867510fe)) (q (w 0x16045cb4c29805e 0x23a42d482130b0e 0x174448f865110fe 0x16545a54c2b805e) (w 0x2f6c3f84b4b8b12 0x2d2a616c2c7059e 0x30be2e685cf036e 0x2bc2618c1b70b95))) (q (q (w 0x16b43ac87070cea 0x30b441985190522 0x30ce24a86808e0f 0x281a61ac29315e1) (w 0x19e2503c5ad14ca 0x162440984d7077a 0x6dc39d85cb0a56 0xbbc61388a303fa)) (q (w 0x126424a8a07051a 0x247c4a3887f185e 0x209c4028707153e 0x30b401788330f5a) (w 0x20b40fa86b10f86 0x1e42295c82f0842 0x24fc07f811116ce 0x19d417882f504f6)))) (q (q (q (w 0x20b40178c2d0ba2 0x231c5cb46798a56 0xbc42d48187058e 0x21fc3ed87f103ba) (w 0x30ac47e89230cea 0xbc55d85d1123e 0x133c0a085190522 0x19e43e1852b1066)) (q (w 0x1ac616c8a0a8283 0x20cc383cc350eb1 0x13d405f8c188e77 0x2d2c45385a7104a) (w 0xb1c16782dd0fe2 0x108445887770e76 0x247c491867510fe 0x1f0c0a08abb0ba2))) (q (q (w 0x20cc3d688270cf2 0x3da0a0c52b005e 0x1892295c0b713c6 0x68c2a48b71039a) (w 0x161c5478b968cf3 0x23f613287da914f 0x4643c8852b0eed 0xbdc16380ff0222)) (q (w 0x271447587f105e2 0xb3c383452b9066 0x2c845ae8c2a938b 0x30942e287db0a72) (w 0x16a4614845508b2 0x1eb441388050b5a 0x247c43f8abb0dce 0x19d417981b3119e))))) (q (q (q (q (w 0x15aa503c02f0ba2 0xbc2a885c716be 0x115424c86d28b8f 0x2b02505c8a31642) (w 0x15ac409855f0616 0xd6450583b9077e 0x191410085c70a72 0x281c28a85190c3a)) (q (w 0x6cc3128187033a 0x269c46782f3058e 0x1eb4413880503a6 0x2aec373852f09e2) (w 0x19d44e287f103ea 0x281e417802f0ba2 0x229c3ed81471855 0xbc48f887f0b52))) (q (q (w 0x231c10988fc8fb7 0x57429c8187057a 0x1c1c16382ed0b8e 0x1f0c3ed851509ea) (w 0x20cc4e287f1140e 0x7d43288abb0dce 0xbc2e886750a56 0x5042688831105e)) (q (w 0x1c74414415d899e 0x802383c531036e 0x191434081910786 0x20a40d6861d0262) (w 0x12642c084cb0426 0x173c2c385930b4a 0x240426787070b96 0xa1454f89471122)))) (q (q (q (w 0xbbc14682e90522 0x19160368a5c8403 0x24fc10087f1118a 0x19d4295815d04f6) (w 0x209c402802f0ba2 0x20c441984cf0f5a 0x23120a0c14109a2 0x640cd415d80da)) (q (w 0x126424a86828403 0x1f6e2e9882e8e0f 0x8040f041418282 0x116454b420183ba) (w 0x231624c8c32914f 0x146a47eca2d0cd5 0x1cea4e2c5a908b2 0x281e167873b8fb6))) (q (q (w 0x282e2c485951549 0x281e47e8a070fe1 0x14aa39dc8fd0e75 0x2e82295c8fd0fb6) (w 0x8a415f4a978a46 0x2a5c3108aa58176 0x20ac2678625033a 0x1b844e246218282)) (q (w 0x282c2f386fd1136 0x18843e181f91132 0x14ac174882f005e 0xb743bb87db1066) (w 0x1cec16382d905be 0x5043d68827140e 0x53e007814e8283 0x179a310c9090f21)))))) (q (q (q (q (q (w 0x2eba13fc28704fe 0x14b40c186718ce2 0x2b123edc8f702b2 0x12744128777017e) (w 0x273a4e2c4850916 0x271438388130676 0x132c264848b0932 0x1a4c4168827100a)) (q (w 0x273e1fd89f68d27 0x6a2560c04d01f1 0x1b9c29b41a9826e 0x56413d87c0958b) (w 0x1c345898a668f83 0x179c3838b4b9132 0x1af446782f3114e 0x2d2c4d14b5d9132))) (q (q (w 0x19ac5ae49a39132 0x5745e84b4b9132 0x20943bb827b127e 0x1214245849d05e6) (w 0xbc44c89a30cd6 0x281c4d385d31066 0x1084533415d905e 0x269c2e9802f138a)) (q (w 0x299a49fc82f140e 0xeec462868108aa 0x1a4c49f8813114e 0x226455d86bd120a) (w 0x174c419802f100a 0x179c5b48a07134e 0x20b461687c303f2 0x1eb416e88270a56)))) (q (q (q (w 0x1a4e417815d05b2 0x1bf42e189b30b8d 0x18922e3c02f1132 0x1b9c2e38537030e) (w 0xb1c17486931576 0x20cc017814102ba 0x269c29581f50ba6 0x4c20a0c82f140e)) (q (w 0x2aac46285a902e2 0x22642e384590dfa 0xb6416e82e91136 0x269c0a08b970e76) (w 0x209c402852b03ea 0x174c419802f0f5a 0x24c59a4141905e 0x8bc162415d82b2))) (q (q (w 0x175a2e3c1870a57 0x5545ef46938152 0x2bda3e1c4d90e77 0x444545461d8c3a) (w 0xdb42a6493f895a 0xac0f845598ab2 0x7ae09e81ea9347 0x26b24d3c0870bad)) (q (w 0x542078009067e 0x131c26485cd0706 0x33c06680e701ca 0x182c2f689010e1a) (w 0x127415686650cba 0x5625682d50146 0x13f4280833d0a39 0xe0e34985de819b))))) (q (q (w 0x1bea32ec4590989 0xac52446fb8322 0x134c2c685749367 0x178a4e2c6cd0262) (w 0x772503c0410076 0x23145b441dd8312 0x2bde0cf854c9493 0x7260df81c90a99)) (q (w 0xaaa1e8c3d1179d 0x2dcc1554b5d8322 0x2d9e03e870096bf 0x19c2031c02500c5) (w 0x1b9429e467182b2 0x5e7c4d1153e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(9,13423141001),(10,247607957310040695734148522013),(16,2028404384167864260245419238465542),(17,129207784546474),(23,95),(25,1360178899908419626),(26,100949106390483070995275783),(37,193138595101796550231355113478),(48,62871780364736984255660168),(49,62870636653085369849487502),(77,11677712430),(101,136354006204615),(102,108816532174561988472799270),(108,66498447071048940483936400),(109,8523422699330979070151),(112,113652309244507546731610184),(118,1414162722278776874),(119,128108541427911),(120,9039449580055130734624),(121,100949106390486919353589774),(139,3468343696068628963350),(152,14905419600110310195234),(155,16644513965),(160,1753174),(166,1378133375638200343),(167,10847144907794660253719),(168,10847144912192706764806),(173,1040455772025569454),(174,1040434330542137503),(176,120410684514446),(180,6937420966373282454330931436748870),(181,891425031574011810672575840326),(189,128104850071694),(192,12617969311018801094687),(203,10994520702001000833034),(204,10994736874783114616842),(205,10994736881380184383498),(210,1040418382992457758),(212,1117021362932097195),(218,212523165492200682788326650029407069528578917757329434),(222,128452353101016640017219596),(225,119861063303371),(226,36574286111353832382849049),(228,129206173704365),(229,6309308941347003523098),(231,9150679559526484951190),(238,11142099159290017587238),(245,792729753094307879),(256,747805852612901954708832616486),(270,1378133375436881971),(271,1378164161762459699),(272,1378164162030895155),(275,133605428519069),(288,7600896314770914394139),(292,11031603344631304355874),(295,1058466322915647630),(319,123617129618052973334986786),(330,614054529363309102598229131288),(333,16644513974),(334,1441182670238515217),(344,423370803921633306),(360,1080966175754780699),(388,14794739153262386675778),(391,127008962691278),(401,12027664488512367419398),(402,6937391252185562137352696987500616),(403,12027736550504451858438),(420,12322848430735546228806),(421,1094495120404390089),(423,8966167083895043580058),(424,2842911),(425,23879015370781403396653070),(432,1630361895557636173),(434,262473514573395310948597170186),(435,12175328519691929477130),(441,1053963273782280396),(449,16616688732437931716369072554770653190),(455,8412701700842472407194),(456,1067478470241165512),(458,51680737886233),(468,4243233078744483151910),(483,1085492868750647503),(484,1026937277300465809),(485,1085481323207401670),(488,1085492868750647441),(490,959381633421082768),(491,423386747242807325),(497,1522266157846528083),(498,34458075595187426402336840),(499,1522279352254496851),(503,1116994968142667834),(510,10551893412126692425745),(514,423388948615282714),(516,16711598134),(522,16643727447),(528,16644751449),(538,8412692696942356586638),(539,1950150451093954574),(541,826975079550868842794516340767),(548,1396207701826396210),(552,117661569327182),(596,1540278906819895321),(599,12618090910408166268998),(603,8296213655892576140887563882840074),(605,1085496717980573866),(614,1878064824006098994),(617,194620672491619),(618,194621209362531),(619,194621209395299),(621,15705358563),(622,16242229475),(623,16242262243),(630,131957301805228),(633,120960977617053),(635,87421510336545),(653,1621353597059530792),(654,1621361843598065704),(655,9187564043226314367183),(658,1121523315976560841),(661,102816619511962),(662,9150666051479267508390),(677,8670987641972487217325),(683,1639370194860736556),(684,1085496717511073962),(686,128649974718551),(687,130307833036972),(688,136355885326525),(689,1094503367748239538),(691,129207784317098),(701,1058472916629209118),(715,297140974714950986839901093940),(716,711616573571579927),(719,134706416484532),(720,1117026313418735794),(730,1053962173465305230),(734,75264229494205337832972438),(739,102816619380779),(744,3539038),(747,1751936541212622854),(748,1666398390298755122),(749,1769950939722104838),(750,1787965338231586822),(751,14315123789751604543522),(752,282280554242613596177798856738),(753,1823994135250550790),(754,1842008533760032774),(755,15089887040847405711394),(756,12215115830),(757,1094498968695120082),(758,3514655),(759,3547451),(760,32644465531862044113453116),(762,1053963822531436699),(766,3318039),(768,3514649),(769,3547417),(771,3318043),(772,3416349),(773,3514653),(774,837736057318883360),(775,3121439),(778,11437373169657520111647),(779,109411771653782901061181479),(780,3514715),(781,14499591230488700059682),(782,269902968788123804504984715298),(783,127008023109787),(784,963870386419318807),(785,3187043),(786,12617998506),(787,3186983),(789,31243321877582079523831428445331070963849705832482),(791,3186987),(794,3350827),(795,3187015),(796,2213825487468602064910),(797,827016490278240968495615000590),(798,2482270),(800,3547439),(801,247603725700719154157431570448),(802,1094498966815826071),(803,3186995),(806,3350835),(807,3383607),(808,3547447),(809,3449143),(810,8855495625550381531290),(812,423369154989801494),(813,932341891634380959),(814,12987052815129657344073),(815,423371354281492506),(816,423364756406353958),(817,113808983597131),(819,1950085030084952078),(820,16376553623),(824,127005942538415),(826,3547457),(827,3252579),(828,1080993118353318063),(829,13318999609771288756258),(830,3285329),(831,3318091),(832,14942313105852063088706),(833,15052993570294320398402),(834,3318099),(837,10551929453568162258970),(838,136903627759817),(840,396360199998488593),(841,117570471193471488694116358),(842,3383631),(843,86441664338046867269173273),(844,3514703),(846,396364600662482975),(847,3187027),(849,27506272499040244306853919),(850,916177787583101432530488442964),(851,6774859662702258768415708425093199),(852,134156727582907),(853,1040450275608510671),(854,4464535452035131523097),(856,1842027227269890082),(857,136355885252793),(859,11437373169657520209951),(861,102815008735374),(865,1288059732078305294),(866,1441184320109936669),(868,481935743771099215),(869,16617155289764583561958767352223170594),(872,8634058129426230091926),(873,2454431560583041301546289728946210),(874,11585073225236054728730),(875,207261968826400),(876,12349530278),(881,3383659),(882,3416427),(883,3481963),(885,1819514179955556396),(886,8486335540454718029974),(887,126457998663854),(888,69823878784448976383066262),(889,3416435),(890,3449203),(892,1026942225639629000),(893,3948026603128125538351),(895,8486475169637500305608),(896,10551947470165694996502),(897,1053945129088696474),(899,1837523629790265410),(900,74962256293719262833090758),(901,2629726),(903,1950088878576943126),(904,1382641371768242182),(905,190221619118106),(909,1288079525166702606),(910,34458075451054643992690728),(911,12618090910408166268950),(912,156547503123609431374476603121202731696160),(913,8523413693780991590574),(914,4243215057748501389391),(915,115459191160925),(920,264949393987766175309473579014),(925,1121523315976298665),(930,1089950282781990928),(950,4464630028177397710880),(963,1094493471136932041),(971,10604380193),(975,8523364137141049614495),(977,133603280773274),(990,100616052662426),(992,1040432130981044275),(993,9187573052624927580329),(995,2028448957264014187374941544284211),(996,232749654376493142173167067150),(997,1950089428668301334),(998,9150404765723522236441),(999,12214255649),(1000,121502343823392),(1005,9150666051479267631279),(1012,544987238132842521),(1036,927840490828922958),(1040,1089984367642452046),(1044,51681006338090),(1057,1035926881885814886),(1074,1094495120471548102),(1075,125359158403281),(1076,113813011112078),(1077,3383583),(1078,2629919),(1079,11843233051280771596310),(1080,136354877718617),(1081,51681073430560),(1082,157783945510944),(1083,16644964441),(1084,247615514018881117783834509318),(1085,103366643826839),(1086,157783677075488),(1087,3449209),(1088,3246987288378746650656),(1089,1094503917638443206),(1090,3383599),(1091,3088737),(1092,123615100291544634567647238),(1093,36574286111354382004453408),(1094,1085496717980950733),(1095,2892063),(1096,3506270),(1097,2842718),(1098,423355959239458838),(1099,423355959239426062),(1100,3383390),(1101,544999332895195192),(1102,3088695),(1103,3246987262537337356310),(1104,1094503917571096746),(1105,51682952740896),(1106,3481959),(1107,12987052815128784871456),(1108,8486326530506415726742),(1109,7600878243190485016591),(1110,1058466873409683663),(1111,100617260548153),(1112,51682952478749),(1113,1094495670428688586),(1114,8523422700980246069390),(1115,8412692695292820635790),(1116,8966158066798841749654),(1117,8966144560948835467414),(1118,1035945575932575886),(1119,3547423),(1120,1058448728514674830),(1121,11142297321521979711530),(1122,1824012830908153922),(1123,1094478076094898346),(1124,131956026343517),(1125,131951864815675),(1126,981834202628743191),(1127,175929981050912),(1128,133603280773279),(1129,108205613165563492789141574),(1130,932341891634348191),(1131,19949416053143706691256326),(1132,120960977617055),(1133,10551947470165694996494),(1134,86441553801710807428620317),(1135,1040440377856114857),(1136,8080642281020750913695),(1137,11142315338119512449038),(1138,6107627552),(1139,968374535870169230),(1140,1396182408629731366),(1141,175925820325936),(1142,2028466291749516060052333485178886),(1143,1441184319505956881),(1144,3394610785512663023642),(1145,2629947),(1146,265743167696224287),(1147,1044962122311065775),(1148,1715923141249400864),(1149,932341340871843994),(1150,321),(1151,1855549573910167608),(1152,3514721),(1153,2892097),(1154,3481935),(1155,28413151322158912619364374),(1156,117659958239255),(1157,1085496714558021774),(1158,3383643),(1159,28413151371729298268962848),(1160,2842939),(1161,3416379),(1162,2580767),(1163,86322065391674),(1164,104576031414278396255133725),(1165,2028448957264014187371642338213922),(1166,1040449725382910154),(1167,3440734),(1168,10551929453568162258958),(1169,3481903),(1170,133605831123122),(1171,986391134678106271),(1172,3506207),(1173,4464634531777025081376),(1174,2629943),(1175,10588822941716789379103),(1176,3449175),(1177,2810143),(1178,26599578080260235488075790),(1179,3383639),(1180,136351656386614),(1181,2547999),(1182,423364756406321166),(1183,4026990623),(1184,1040432131183337622),(1185,1117010367546597430),(1186,2892119),(1187,3416445),(1188,14315123807345938333762),(1189,133606032556210),(1190,16309330098),(1191,3468402265405652336672),(1192,986391133402873998),(1193,3652689537967054733318),(1194,120411020517526),(1195,1062978718233223343),(1196,932341340804694166),(1197,1094504467595583658),(1198,2213825487468333629454),(1199,8412701699742960402574),(1200,120408805474463),(1201,2892111),(1202,1117026313418776754),(1203,3416411),(1204,1094503917571162290),(1205,1085494517078286505),(1206,1040432130981970062),(1207,51680267993117),(1208,28411823012470417455759374),(1209,1630427866859126826),(1210,8633787858466026315806),(1211,118210050654367),(1212,103915862720668),(1213,1117026313418997970),(1214,118761685950623),(1215,102816686727318),(1216,12214542390),(1217,129206173802669),(1218,11585037195888474431514),(1219,8634058125027915120782),(1220,3383667),(1221,1053962723422486682),(1222,118208171557006),(1223,103366643867802),(1224,209460992081952),(1225,522468138336845856),(1226,522468138068213789),(1227,103915862761628),(1228,36574286111356581564579872),(1229,3039543),(1230,1053962723153674399),(1231,113808983597127),(1232,102816753819802),(1233,96768768655375),(1234,2213875032012842336282),(1235,117570471175457090184601610),(1236,1040455773099507878),(1237,8523422700980582056135),(1238,247613398103517356855681695750),(1239,247607957051759260403119505414),(1240,579425459663930110099156361358),(1241,720663361888641039),(1242,13872496542212319518776),(1243,6862832853051513225232),(1244,1693419988129865753),(1245,1116979576859156510),(1246,11142315338119445266446),(1247,1058470170803519662),(1248,1094503917638443174),(1249,1053944579131490446),(1250,549957784193497929607120731413282958934050),(1251,16643465271),(1252,522468138269736992),(1253,1058470171944542378),(1254,9150422825756194070571),(1255,133605428519099),(1256,12214796342),(1257,990912328639144095),(1258,8375664084311025746090),(1259,711635265403674654),(1260,133605160050838),(1261,13208332681418425950255),(1262,711654505246343185),(1263,837701420219359255),(1264,1441218404903419936),(1265,103366643630231),(1266,846779544954421390),(1267,1058448728581857422),(1268,73450582312183786861117594),(1269,255045873673483133110347685898),(1270,120410617757855),(1271,120410953302203),(1272,103375480398456633684475911),(1273,837769590141607959),(1274,1711431637256339501),(1275,120960977617083),(1276,86871888076830),(1277,103915594293390),(1278,96218677321870),(1279,13355960682153647882282),(1280,127008760971335),(1281,842269349196808334),(1282,131955220422673),(1283,14942159963120948469775),(1284,136349911556124),(1285,299616854350871959857212489762),(1286,1116980129165148250),(1287,1058466323049865370),(1288,7416487435123968778406),(1289,131951059410991),(1290,131953073455153),(1291,1396207697464320022),(1292,1035946125889749142),(1293,136355885031592),(1294,1094495120404332698),(1295,3449191),(1296,136354072313945),(1297,8412710711340798935190),(1298,11437499272096421175334),(1299,118211594494102),(1300,120410617782426),(1301,1040455773166624934),(1302,413),(1303,13872496542762007986201),(1304,8560329705972183711912),(1305,837755298839748666),(1306,2028456387322359838346025126608906),(1307,1035928531555958934),(1308,125908511481958),(1309,1035928531287408799),(1310,16616688732438838669006218255830958086),(1311,544987235649716256),(1312,1094477526070509718),(1313,1094477526070542490),(1314,1526756559844098054),(1315,423370803787333661),(1316,247616118039010507888309690402),(1317,119311374598343),(1318,1094495120471548054),(1319,133603012305055),(1320,1094498968963555482),(1321,1058466322915647686),(1322,6715263390866586460175),(1323,100615380738099),(1324,1292584776276574240),(1325,10551929440923711389721),(1326,1094498968359362743),(1327,133056142303399),(1328,4280068014049029750816),(1329,28411933701941508876410894),(1330,544998783139381304),(1331,51683221241888),(1332,120960977158227),(1333,846817485871376203669716557846),(1334,6107578442),(1335,133605092802710),(1336,127007620407462),(1337,1094477526137757862),(1338,1711543786435682336),(1339,175925618802717),(1340,986391685037965471),(1341,14315123789751940145186),(1342,8670992143371883397274),(1343,120406858768467),(1344,134702725243050),(1345,13208386729564038815782),(1346,86441664356061815668711446),(1347,1040449725517127830),(1348,238048294404128),(1349,51681073496096),(1350,14020043460559512240179),(1351,1099011914909311159),(1352,932347937874485393),(1353,1080993118353596618),(1354,1085494518957400233),(1355,1085494518957334697),(1356,8670996655768945770638),(1357,118761685827607),(1358,3468397745861227175958),(1359,3407966),(1360,51682952347677),(1361,423371354281426970),(1362,103366643851421),(1363,194071050813500),(1364,544998783139414076),(1365,63778922938460),(1366,128106460790951),(1367,133605160050871),(1368,87421510402081),(1369,120410952958111),(1370,269902968788159846498022473772),(1371,194071587815516),(1372,269902968788159846498022473789),(1373,3473502),(1374,1801471740409708595),(1375,259998239548003133278107533346),(1376,788217906391629969),(1377,3514711),(1378,1914089222441812010),(1379,118761685926043),(1380,28413151358217949630693398),(1381,116010826260658),(1382,120410080772283),(1383,423381800648753166),(1384,87971601694743),(1385,9150553451042149302422),(1386,927827294809628700),(1387,1666430276203339874),(1388,1116992766971658265),(1389,252563344724350999822212349958),(1390,120410079993883),(1391,118208238706845),(1392,10552235715936553009183),(1393,118761685434451),(1394,51681006321696),(1395,118211594076231),(1396,127008761258150),(1397,136355885252797),(1398,16644776141),(1399,133603213525146),(1400,175925887434777),(1401,226503153811488),(1402,1094501167718318230),(1403,1062978718233125037),(1404,1085494518957662409),(1405,1058448728716075162),(1406,8966203116541158547657),(1407,129207382008015),(1408,932346290217803935),(1409,63777983397948),(1410,74962366992199753001500882),(1411,851281496925184150),(1412,1094504467595583690),(1413,103366625956794904088928263),(1414,208914994790459),(1415,16617195862012337906097615701350277143),(1416,133605831172274),(1417,14020070482157679116345),(1418,128657021952174),(1419,122407096840658888262115334),(1420,118761684885527),(1421,175934276075552),(1422,1026942225773822109),(1423,2150183021712667094620374800023562),(1424,51683221176352),(1425,1441184319908610073),(1426,1085496717980852429),(1427,1121521666105204940),(1428,1035948325248549014),(1429,14765744330),(1430,175925820325920),(1431,175925820260384),(1432,100616052662429),(1433,522480785271013458),(1434,102816619479190),(1435,118210050842790),(1436,134706416484541),(1437,12766061181414520012826),(1438,133602945056927),(1439,1094498968963571890),(1440,1094478076094898330),(1441,1121529911972421813),(1442,986391685037899935),(1443,70730646931632093518160014),(1444,16376553698),(1445,20106601909963823850541815018348101664),(1446,932332544577454225),(1447,1080993118353580239),(1448,1044962122311327951),(1449,932333094467485841),(1450,1058466323519676623),(1451,120960977592525),(1452,8670996651920655474888),(1453,1044962121573064870),(1454,11585037196439035723823),(1455,52174511276858908223245567086349860904),(1456,8412701696994047139994),(1457,1666395090622799925),(1458,127008090284239),(1459,10552217703737335218207),(1460,14905419600110645796898),(1461,1711434386572542012),(1462,7600842272125008134288),(1463,13208413748962376736809),(1464,1080993118353195178),(1465,34458075464566542386429992),(1466,14631010397),(1467,63140763971218915807341201539184787522),(1468,1121529913046376658),(1469,133605361270971),(1470,1058460275534569670),(1471,70730683825120790760251596),(1472,1085495067505197165),(1473,102816485294234),(1474,1630397080533745738),(1475,544759813907237043329574289551),(1476,129207314800733),(1477,1666398390298886226),(1478,2028404386888390116774549011906566),(1479,1116991675178483832),(1480,1085463728873414798),(1481,1058449279075868826),(1482,1094503917571219669),(1483,1089988765688963158),(1484,1035927981598785678),(1485,12214255646),(1486,124807925784691),(1487,1085463728604979342),(1488,1044962122311000233),(1489,936862535235526815),(1490,8670987648019868508330),(1491,8670987648019868377263),(1492,128108541165735),(1493,1121529913046163637),(1494,1040428282691272873),(1495,1040432681274695830),(1496,100615985512590),(1497,932345739924988058),(1498,8486321992267675230262),(1499,2028466291749516073564784185065478),(1500,1058470170803527855),(1501,13355924648408021327914),(1502,8523422703179806228630),(1503,1085496717980590253),(1504,86869539495966),(1505,1053944579802652841),(1506,481935193277063182),(1507,96768768688143),(1508,86865244250142),(1509,10603470878),(1510,104576031423286146071388186),(1511,4243233078744483184682),(1512,990912328639144093),(1513,13355929156955920621615),(1514,119857371389982),(1515,86871887847454),(1516,1094503917571219657),(1517,129205234262191),(1518,1058442681200779430),(1520,130307833028780),(1521,9150679559526753444023),(1522,13651113095330339184727),(1523,711635267551420446),(1524,124806650757288),(1525,8412557571359201657000),(1526,133057014079605),(1527,1117012564825276509),(1528,1116992770998689846),(1529,1099011914909573335),(1530,123615100178952994213257226),(1531,68915671624569631903293594),(1532,102816283967639),(1533,1040432131183337627),(1534,1080993118353236138),(1535,118209849516210),(1536,1040432681274720431),(1537,69823878640316744065187990),(1538,111833718681875605451677746),(1539,11437499272096421175318),(1540,9003105611335123484846),(1541,1035883993079472151),(1542,8485749997727039873047),(1543,9150620988537844391975),(1544,411077715929231053555777641852316439298054),(1545,1094498966815842487),(1546,1121529911972405426),(1547,136355885293753),(1549,8892393620597305114769),(1550,1441184869798633497),(1551,134156727550135),(1552,126454441230369),(1553,1099011913835569335),(1560,1711431634102132781),(1562,175929981108249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539080,get4 s2539080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c44b800f0d25 0x22442f6804703c6 0x3325efcabb1246 0x30962f38c198dc2) (w 0x936126825104e5 0x2c42613ca0716d1 0x54c36c4b118466 0x30ae2c487809853)) (q (w 0x882616c2850edd 0x122c41f47118e22 0x30ce0fd89e0985f 0xafc16281c105cd) (w 0x177430280b2986f 0x1a041c085ce8c0b 0x10ca61cc27d16d2 0x1c4261dc2f905fa))) (q (q (w 0x199c2e84711825a 0x30f60ff82f68ccf 0x122c2e64c3f8502 0x310e16f87749883) (w 0x1812622c27d0bbd 0x1d0a302c03d0086 0x10a41d24c47940a 0x224445188970d32)) (q (w 0x312629385108853 0x132c24583bf1029 0x122c5814c4b898e 0x80e10181ee9607) (w 0x22ac3c44c4d833a 0x271c56c87509157 0x108c484859895b3 0x313e02380e88b33)))) (q (q (q (w 0x54c0f84c518106 0x123452c4c53840e 0x109c23748dd91ba 0x2d642a34a598c32) (w 0x24f60a3893c96b3 0x3156106820f0275 0x299c4488a591129 0x2b0c235842e94b3)) (q (w 0x11ae4488a67112a 0x7ec3a382850e65 0x1cf262bc2f505e6 0xb7c3bf4c598916) (w 0x3176052883a98b7 0x125c3414c5f8efe 0x10dc13b4c618936 0x318e16f8aa8886f))) (q (q (w 0x3196022803f0bad 0x10da52cc0ad14b1 0x10de44b85d100fa 0x236a633c1570db1) (w 0x2b9455185ed03ae 0x31a605682cf1122 0x199a635c5ed1251 0x199e63580e7054e)) (q (w 0x31ae27384e30b4d 0xbdc09e827b04ed 0xa145454c6d83c2 0x1f72637c7a10f12) (w 0x2ae2638c8250116 0x2ae62e485cd0702 0x11c2031c20d00c5 0x2a7c590896706f2))))) (q (q (q (q (w 0x316c1794c738912 0x31de358870698eb 0x217263cc0ad0fa9 0x44433349cd939a) (w 0x2462fd80908ccf 0x29ec07382a717bd 0x44449486670bda 0x5422fdc2c9008e)) (q (w 0x742333ca7b0c4e 0x74601281a10ab6 0x2f7e08c81210e55 0x218c24683e10809) (w 0x197263dc8330f06 0x11342d6465d877a 0xc6c2804c7d850a 0x320600c85e298ff))) (q (q (w 0x208a616cc2d0f05 0x228a641c7d9050a 0x291a642c44b077a 0x203448d4a478232) (w 0x20e248dc7b51092 0xf744d64c878916 0x246624689189913 0xd8e055836308e5)) (q (w 0x2a0a0dfc1bf0275 0x64442e4c8b828e 0x43c3954c8d9002 0x28c4c24c8f820a) (w 0x261640087830f42 0x32463fe819110b1 0x277664789dd0e59 0x323e3f780470f15)))) (q (q (q (w 0x2372542c1051509 0x23943ee48dd820a 0x325608f87649927 0x11aa5e5c1111795) (w 0x1da2235c44f0106 0x4143a44c978106 0x2f5e5eb8c998216 0x215264dc84b0275)) (q (w 0x11744114c9d8636 0x11744004c9f8eae 0x1d1c22e87289943 0x131c2648c9f077e) (w 0x328665087529947 0x1dd2652c49d0f05 0x12743bf4ca7893a 0x32ae2458ca29953))) (q (q (w 0x1d8243bc877098d 0x4543bf4cad889e 0x2e5c2e641158eca 0x24c45354caf9066) (w 0x29ae041891f112a 0x29aa658c36f137d 0x113c0858a67090a 0x31645108c4a94d7)) (q (w 0x110a625cca31956 0x261442e4cab8a12 0x32d6275850a9967 0x205247fc89911fd) (w 0x3940238c8f015a 0x32c2214cb781d2 0xcbc45b40cb887a 0x28ce51987f29973)))))) (q (q (q (q (q (w 0x2b5221bc037086d 0x113c4174ad5893a 0x15744164cbb8eca 0x1d2422787768abb) (w 0x32fe08a8a66997b 0x17d2660c60d1001 0x13ac1a745f58716 0x2a961718aa4869f)) (q (w 0x3ca2ccc25b0b31 0x12b454240f3896a 0xd8e2598362950b 0x10ea259c06b10f5) (w 0x88c4f4443b896a 0x229e25588a690f7 0x2c1a0e8c20d03a1 0x139455a420d84a2))) (q (q (w 0x282e0978a0a93d3 0x187255ac2351811 0x12d4628461d89ca 0x237625388dc960f) (w 0x52256c4ad120d 0x4b451e4015820a 0x45e25c8116820b 0x15fa25cc4b1159d)) (q (w 0x12ac32e490789b2 0x74617281d08957 0x282a258c4b11799 0x129c581465d89ce) (w 0xf5e08c83d6894f 0xe8a25ac4b50c55 0xefc079462b877e 0xf5618683d49417)))) (q (q (q (w 0x1dfa1f7c3ef0fe1 0x20da080c79d0202 0x28f6218871f0636 0x2b3e41684530ec5) (w 0x2af23f8c44d0fe1 0x12746154abd8006 0x1dc2581c5cf0b96 0x4043b24bcd9542)) (q (w 0x2a6e18a8a9a8203 0x30260f78187055d 0x30ae16a80a30559 0xaaa571c44515c5) (w 0x11344174c51830e 0x8bc5ff4cc390c2 0x331e0ce813a998b 0x1da2664c23317fd))) (q (q (w 0x20c3b24a6b94d6 0x333604b89549997 0x1682667c11f0ea5 0x22a4520487b90f6) (w 0x48c3de4cd18462 0x3ec0268bde99a7 0x335e04b8a3699ab 0x2da44394cd9845e)) (q (w 0x299c38388c50d62 0x122c47c8c4099b7 0x3376039827891f3 0x22a611788a91669) (w 0x11fa66fc2c7127d 0x12145644ce18dde 0x2b26241848107b2 0x1114226843d0281))))) (q (q (q (q (w 0x32843808a2099c7 0x14aa672c07d0e96 0x4443c74ce78346 0x30262f78c0899d3) (w 0x320609880091901 0x20ca675c2c7131d 0x11ac3b44a6b94d6 0x299c571846e99db)) (q (w 0x33c64488cef8c32 0x1d40a98253053d 0x8cc1fc8cc904f2 0x1f46784253812e) (w 0x2643d04cf3912a 0x20ca678ccf319e2 0x1c2c14e4ced99da 0x4b4097857899e7))) (q (q (w 0x15d41c087c699eb 0x32bc5cb82d91556 0x2264386891f0dea 0x32be4188827100a) (w 0x7ec679827b086d 0x1de45ba8c62886f 0x33de04988a898c7 0x122c2688caf1641)) (q (w 0x11644158831105a 0x32be472844d08aa 0x336467cc2a104b6 0x122c55c8b2099f7) (w 0x20144138b9719fb 0x2394226845508b2 0x33ec29788990e1a 0x339c67c4cfb99b2)))) (q (q (q (w 0x33ac1794cf999f6 0x33e4662827b0e16 0x68c26d887a99d7 0x23e243dc231058a) (w 0x19a40a08587089a 0xb1c43d8cd119b2 0x33466758231057e 0x169c148851719b5)) (q (w 0x21fc2c48a65119e 0x113444c866b123e 0x201c3e28cd9104a 0x20f441b87af106a) (w 0x145c3e347c599a2 0x233c24a85a70aea 0x96c53383610b12 0x134441a88070542))) (q (q (w 0x19ac48f86f510fe 0x20dc54f86e51132 0x1f1467388391442 0x24fa1b0ccd1107a) (w 0x24c3ad87930526 0x21ec3d188a9058e 0x33921b0ccd106c2 0xa4461e47c58132)) (q (w 0x4b415887a68f8f 0x7ec4714c3d8256 0x336e22688e499a3 0x33443944ce58282) (w 0x1bbc6714cd18ec6 0x50444885ed0f8a 0xd84472845d19b6 0x22643868cfc8f8b))))))) (q (q (q (q (q (q (w 0x122c2c489c899d7 0x328422e876704f6 0x2394671807317fe 0x27261b08ce5012e) (w 0x161c33a8b1b183d 0xb3c26388f90d8e 0x94c6724b1b8916 0x1b4a3e2c7c51392)) (q (w 0x233c2d385cb036e 0x12542c482cf15ca 0x226438686fd0cd6 0x27264518a6706fe) (w 0x3396104815303d9 0x22643358c350eb5 0xd843e287f3059e 0x1f16069812686c3))) (q (q (w 0x208440787b71695 0x14545c04b4b8b12 0x14e25c0c5a70b96 0x16242e0885b0b8e) (w 0x1c3437281f51702 0x2a7c43983b90dfa 0xd6453388a31132 0x263c16385d50902)) (q (w 0x33822e3c7d106c2 0x1f462c48a61090a 0x12045c0836f1695 0x1c340fa81f703f2) (w 0x21cc24283b90dfa 0x213453388a31132 0x263c163809b0fa2 0xd842ea85c719ce)))) (q (q (q (w 0x1f462c48a608b8f 0xb1c2e68a4910e5 0x20144138b97119e 0x1164226898f0f5a) (w 0x336444c870d0cd6 0x2cca3d6c5c70136 0x2aa4268848514d2 0x20ac4188b97105a)) (q (w 0xd844c782c7199a 0x171e2e3844d088a 0x171e2e38ce70f59 0x11343d6cccd0281) (w 0x30c44394831888a 0xbfc38386b10bce 0xd041ec8b33025e 0xa442d38c6b08fe))) (q (q (w 0x1bf43868485051a 0x226453388a314ca 0xefc39a485b8b12 0x19ac61a87669493) (w 0x216c3ff82cf1132 0x216e0398aca8fff 0x20c41b085c70ffd 0xfec23f45c786c2)) (q (w 0x299a2e3c3610b8e 0x171c24283611062 0x160c20e86b286c3 0xec22e3c233149e) (w 0x2dd453347ff878e 0x245c6314a698176 0x2b2e1508caf107a 0x2b2a5a5ca6906c1))))) (q (q (q (q (w 0x11141b0825b158e 0x2b2e1b080711696 0x20dc41e89c90fe5 0x2b2c47288070f5e) (w 0x1a40388ce29597 0x2b2e1b08acb1697 0x6b438e85891701 0xbcc11c81f502da)) (q (w 0xb3c32f88731546 0x1bf438683b918d6 0x22645e688a30cd6 0x31c050825b017a) (w 0xd842ea8acb1062 0x110c1d781ee9597 0x1a403885670a9e 0x2e0666c81a3174e))) (q (q (w 0x2e5c402882719d5 0x113422a8459104a 0x2b2c2978b8114d2 0xd84063836109ba) (w 0x20f44e48916904b 0x2dd44728807106e 0x20f60508c3d14ce 0x20f24e4c1ad0e39)) (q (w 0xd845a58361104a 0xa4430e8b02907b 0x197c17981ad0472 0xdfc1678aa310e6) (w 0x228c5e6866b0e1a 0x14bc61e889914ce 0x20f441880a1017a 0x20961b08acb104a)))) (q (q (q (w 0x20c603780710b09 0x1a467188af1135 0x1bc03885830b0e 0x1ca21b0c82506c2) (w 0x1e3a412c121023e 0x1ef241ec79b0962 0xd845e588af81fe 0x2f2c07f8a3a94d3)) (q (w 0x13445dd4a3b86c2 0x1a405a8cd49597 0x1445c84b0381fe 0x29a45818bca9697) (w 0xed21b0ca3b06c2 0x23bc3e94a3b879e 0x33c463d48ef9002 0x48c3c1848d014e))) (q (q (w 0x22a440088ef0e8e 0x20fc45788990cd6 0x29a61b080930f7a 0x29a411986ed149d) (w 0xcec43c46ed8126 0x121c3158035074a 0x224459088a30d32 0xd8442b884f0f72)) (q (w 0x1344118747077e 0x3f401586ed1766 0x22bc1b0883f0126 0x32146308a66806b) (w 0x213c40888330842 0x7dc0fc85e71652 0x1da44118a471646 0x1d1c091804f0f06)))))) (q (q (q (q (q (w 0x200444c866b11de 0x22bc42787b919ee 0x24c07e803512c2 0x1eb2376c3610fa6) (w 0x228c34c844501e6 0xac01a88af1122 0x1343a383bf10ae 0x2ecc411809301fa)) (q (w 0x28ea01ac3610dda 0x10cc411802b062a 0x22445618117112e 0x8641ee85768ddb) (w 0xa541bc86830486 0x10ec2148c85096e 0x213c40887b90106 0x11c48f86f50d32))) (q (q (w 0xf7644885ed189e 0x20cc45e83e11675 0x1bb403e88a88853 0x10dc419874707c2) (w 0x1e8408885d519b2 0xd8401a87d310c6 0x10dc6348800886f 0xd43d08111107e)) (q (w 0x29aa21bc3610fa6 0xd421b87a119b2 0x7d460d457786c2 0xac07781df0ddb) (w 0xd642a888bd0762 0x27342688bcf17a6 0x218c42b87d310ba 0x2612077c3cf1002)))) (q (q (q (w 0xd64194847d163a 0x25c1fb853d0886 0x21744e680ef09a2 0x218c26e88511962) (w 0x1b942e885ef0c82 0x3be42b87d3153e 0x7dc1ee8b290281 0x21cc03e80a902da)) (q (w 0x17ec08b80e7127e 0x1d1c0778823008e 0x19ac2bb880111de 0x96c44888990bda) (w 0x213c40887b90baa 0x1f4c01a87a10222 0x10dc1b0886310ae 0x20fc0888cec81df))) (q (q (w 0x1e84077823319ae 0x10ea1eec361006a 0x215c41988910d32 0x10ee04b88ba886f) (w 0xd641b78823086e 0xfec2c2848309b6 0x1f4c077823307ba 0xd8401a87a110a2)) (q (w 0xc1908b0a81df 0x15e411e821d0c92 0x2b0c30c86f506c6 0x1344448891f1666) (w 0x96c1508ce710ba 0xf761f088110f72 0x186438d802b0851 0xa52214c0ad0bda))))) (q (q (q (q (w 0x23c40db816d089e 0x2cbc53a85cf05e6 0x2b408882cf0916 0x10a433987170f42) (w 0x20cc1f083dd1002 0xd43d0885704b6 0xd8441f886301de 0x11040f4843487bb)) (q (w 0xb1c18a82bb0886 0x9ec09e893f0752 0x339c6628b3510ba 0x10a604b8851045e) (w 0x19941798a570559 0xb3c2458cef0ce6 0x25c2148801015a 0x1e84088885707ba))) (q (q (w 0x20fc43180ef006a 0x2c3c21943dd86c2 0x321418d84470d46 0x224456183e10e4a) (w 0x263c16788008853 0x216c13d893f058e 0x10a441980971432 0x1ee443183dd1046)) (q (w 0x1e840888857109e 0xf761b0883f006a 0x94c40084211635 0x44441f83dd10f6) (w 0x3bc1b080350f42 0xdbc1c78a52806b 0x94e11888de81df 0x2caa1c7c2cf16b9)))) (q (q (q (w 0x25c594438d871a 0x10a665a870887bb 0x27da21bc09714dd 0x26442e5457787ee) (w 0x1c26563847e8bf7 0x23a22ccc5990c41 0x2544ec4621842e 0x1d0c08d87648e2f)) (q (w 0x1eb61fd88d88e37 0x1e6a3e9c9ab10c9 0x21ee3c9878f0d92 0x1d9244cc1110f25) (w 0x1c2c59648a98216 0x12c401788928e17 0x22be08f87629127 0x208c477c2930ead))) (q (q (w 0x3074040886e930b 0xbc572486f805e 0xbc56c870a9323 0x24fc4a38b128e17) (w 0x26ae0178a9f14ce 0xbc0a3863d03c5 0x27661ae88588c7b 0x4e609c84e90b41)) (q (w 0x1686143814304d1 0x1d7a534c02f1641 0xbc43b4a6b8526 0x29be14685de90ef) (w 0xbda572c02f197d 0x2b645454b0395b2 0x9ec3384a8b805e 0x2c3e023863c9617)))))))) (q (q (q (q (q (q (q (w 0x2c4e3a081470e65 0xb0415f822b198d 0x2c6e04b82788457 0x1c0a590c45507c9) (w 0x2ec5a04b29846a 0xb0e0c382c29677 0x31225c0c0bb0f45 0x27641d34b9182aa)) (q (w 0x2e5e18a89d9805e 0x18921b0c02f06c1 0x1bfa5e6c2f3058e 0x1d9237fc413082e) (w 0x30343cc4c1b8102 0x4341fe4c0d828e 0x21540a387e687fb 0x1f9c587879c9863))) (q (q (w 0x19dc3744b0f90aa 0x1ba608887a08cef 0x208a202c02f0809 0xbc4cc48219042) (w 0x9ec10989a49333 0x26960ac8baf04f2 0x3a2072c02f01c9 0xbc21640e9805e)) (q (w 0x132e01784ca885b 0x39a263c02f098d 0xbc07540e7805e 0x11c6017847081d7) (w 0x11b2237c02f08dd 0xbc264446d805e 0x131601784c48993 0x10ca218c02f0861)))) (q (q (q (w 0xbc2174433805e 0x11ce0178472885f 0xe921d1c02f0745 0xbc1d043a5805e) (w 0xe9e01783a68743 0x25c244bc02f112d 0xbc4b74971805e 0x17c601785f092df)) (q (w 0x253a533c02f14cd 0xbc531494f805e 0x29960178a6494c7 0x1ab232cc02f0cb1) (w 0xbc44d46ad805e 0x174601785d09137 0x2a7a48fc02f123d 0xbc4484a9f805e))) (q (q (w 0x2aee0178aba9123 0xac20e2c02f0389 0xbc0b442b1805e 0x2256017889482d3) (w 0x1a9a1a4c02f0691 0xbc3f446a7805e 0x26e017809a8fd3 0x18ea192c02f0649)) (q (w 0xbc451463b805e 0x20a601788289147 0xea2458c02f1161 0xbc59943a9805e) (w 0x222e017888a9667 0x1a5a1cac02f0729 0xbc5554697805e 0x2aa60178aa89557))))) (q (q (q (q (w 0x28fa32fc02f0cbd 0xbc37d4a3f805e 0x21ce01788728df7 0x19825e7c02f179d) (w 0xbc6374661805e 0x29660178a58987b 0xf5a49ec02f1279 0xbc63943d7805e)) (q (w 0x2a8e0178aa29893 0x328a61dc02f1875 0xbc5234c61805e 0x318e0178c68948f) (w 0x1f22235c02f08d5 0xbc51e47c9805e 0x18ae017862a947b 0x23fa625c02f1895))) (q (q (w 0xbc65b48ff805e 0x2a860178aa098d3 0x33ca3e8c02f0fa1 0xbc47c4c6f805e) (w 0x29860178a6091f3 0x313a54ec02f1539 0xbc5644c4f805e 0x243e017890e9593)) (q (w 0x10c2017c02f0069 0x16643c440359586 0x166c09d45999212 0x24cc2194b499692) (w 0x18444b3846e9267 0x2ea65d481ec98e7 0x3a263dc13d0199 0x2a6c1d24c858072)))) (q (q (q (w 0x115c22d86829537 0x8961128bfe9947 0x32be1dd84890991 0x2fda65ac0a301cd) (w 0x10044d64cb7817e 0x103620689ac997f 0x7400781671719 0x3a407381e103be)) (q (w 0x2e3611f88bf0c82 0x1792663c3f7150d 0x7840ef800f003a 0x21ac4428c4f01ce) (w 0x258c2644885808e 0x335e3778a1899ab 0x3da670c27b07ad 0xbd2675c0b70246))) (q (q (w 0x2e3633a82f7171a 0x31b633a864118d9 0x4c413e82c905e1 0x5140c4818f0bc6) (w 0x19040f081df027e 0x24042624ced8cea 0x1742677c44d1122 0x251c54f4cf1917e)) (q (w 0x33de0d189fc99e7 0xac267cc1f510e5 0x194c30a4cfb8322 0x26242bc4cfd8c26) (w 0x2fe61178bf899ff 0x262a4c3c987076d 0x1af2680c0c700da 0x68c5cc4cff99fe)))))) (q (q (q (q (q (w 0x341614c82749a07 0xefc26489630c55 0x341e0ac851292c7 0x14340bd85690a59) (w 0x15242ad865482f7 0x342e1f084049a13 0x11ca686cac3095d 0x134442e4d0f87c2)) (q (w 0x344e1a884729a23 0x345634d88bf01cd 0x1d92485c90b0275 0x86c3fe4d178506) (w 0x346e48a868a9a33 0x34763b480850fd5 0x347e0dc81b1055d 0x2c1a690c1fb0e8d))) (q (q (w 0x7f42f34d238212 0x345668a83a29a4b 0x349e0568d1311b5 0x11ba579ca2d15e5) (w 0x46c6374d2987c2 0x34b637a891e9a57 0x21ba697c4850991 0x24b430a486f8212)) (q (w 0x34ce0d18bcc9a63 0x80a69ac0830ead 0x42452d4203833e 0x34de561889094b7) (w 0x2a7a69cc08b1129 0xd8c4d644cd899a 0xc5c4b38491091e 0x1a8c54f86c9063a)))) (q (q (q (w 0x1384599449186ba 0x4bc29e4d3b89ce 0xbe42484d3d8256 0x34f41f086a31a76) (w 0x12461ae8a9f0dca 0x131a351ca890ba1 0x21b40724a898916 0x21f643e80e69a77)) (q (w 0x2aea69ec0711685 0x57c0f64d3f8dce 0xed41b480da82bf 0x178206dc3c90766) (w 0x5c455f4d418476 0x11261098448957f 0x29a26a1c6991121 0xb8c09d4d458916))) (q (q (w 0xd742394d4785ca 0x1f643f283e11a93 0x33cc2e74d4b8fba 0x353e4918aba9a9b) (w 0x163c2aa85530d95 0x17342e78a6914ce 0x26ba365ca2d0e1a 0xabc00c8009031a)) (q (w 0x22442f6889501ce 0x1a0a6a8ca9f1226 0x2bea6a9c4470896 0x113c2654d5580d6) (w 0x356624e8a689aaf 0xc6c01ac0351121 0x6cc12289ae9ab7 0xbdc04e816f000a))))) (q (q (q (q (w 0x35320b7c0e9013e 0x16245554245859e 0x7f40ff8a6e935f 0x10b26a6c2f505e6) (w 0x5242804d5d91da 0x134442a44d789ae 0x358608186c49abf 0x2fac64d825104e9)) (q (w 0x27ea6b1c1531096 0x19ac43580e70056 0x40c13a827b14ee 0x28415a80c10f3a) (w 0xad66b182e50efe 0xf642c887270d95 0x9d410985790aea 0x13f4179817104f6))) (q (q (w 0x25bc50f86f50cea 0x2164268891f0ba2 0x4f442487b5101a 0x217c3bf82c710aa) (w 0x290c26e8549022a 0x7340e082e5056a 0x263c08ac1591ac6 0x67415e806f056b)) (q (w 0x2fb44ca46cb822a 0xa5c08086a910c2 0x25fc3bf827b04aa 0x326c063883b0926) (w 0x30408a81530d96 0x2cd415a80bb0efe 0x5be0b782f2822b 0x5c30085ed0cd6)))) (q (q (q (w 0x225c4488a2d112a 0x1ed4406879d0212 0x24c08a42b59092 0x20bc22982b48d97) (w 0x1f44308b1b0126 0x454136826f04f6 0xa6464d426f8eca 0xbca137c26f052e)) (q (w 0xb1c05081091a76 0x1b2c15e82c50f3a 0x454136827b00fa 0x9b63b2826f033a) (w 0x56403684db14b9 0x1dfa137c1a314e6 0x54c65d8d471542 0x212c03589e304e6))) (q (q (w 0x2254050826d022a 0x45403e84230222 0x1e7408a8097105e 0x14f208ac1150126) (w 0x31c43c9426d9a7e 0x200215ac4af0862 0x40c3c146cb850a 0x20ec05687fc8207)) (q (w 0x172c1c2861c932b 0x1c3e38785d093c7 0xac25f6c5890ae9 0x8245d642b18436) (w 0x301c4968b2c9a77 0xb2c1c180e6925b 0x22fc043827d0502 0x174444b8af310e6))))))) (q (q (q (q (q (q (w 0xab416485de8707 0x3112603c0e3134e 0x301c44a86590d26 0x301e2e885ef020a) (w 0xb2c140803d0086 0x19ac17a82f70706 0x2c544c54383945a 0x2044b84c45818e)) (q (w 0x13745d34d3f8506 0x68c1038051175a 0x4243e44d6399ee 0x11c1d34d658506) (w 0x2b761ac8adc9acf 0x35a604589331241 0x4ea6b5c2c710e5 0x33940f68d6d840a))) (q (q (w 0x113c39442238446 0x299c53f842e9adf 0x32ec6b8c91f1262 0x35d62468a689ae7) (w 0x15226bbcc5b05e9 0x223c2634d798346 0x35ee67888da911f 0x2d2252cc48b14b1)) (q (w 0x1b442d86b31a0a 0x2a3c52e892509de 0x268409d44ef8462 0x5644d44a8f82ee) (w 0x35fe50388969afb 0x26c2e988490262 0x20c11c816d025a 0x360433884089b03)))) (q (q (q (w 0x20c1418c3b04f6 0x4c46bf809a9b03 0x36043f5884f0ce2 0x8e40b6827b025a) (w 0xa0c14980831876 0x26c33889d09aff 0xa4c1418d7f03ee 0x2142184d7f84f6)) (q (w 0x1a407d4d81889e 0x2cd26c1c05311f6 0xe241da4d8582ae 0xf642164389876e) (w 0x24dc61183151b0f 0x2064335858711be 0xb941718c351256 0x8c41b08b3b058e))) (q (q (w 0xa4c1eb8775023e 0x208c409844d0eae 0xfd45e848138ba6 0x1fa4242848b102a) (w 0xf5c3ba8b3b058e 0x204c3ab845d0526 0x1da2409c5d31046 0x2abc210481986c2)) (q (w 0x36262e988df888a 0x9d461181571435 0x8c4034807104f2 0x9ec5e580f09437) (w 0x25045d98a730cd2 0x2d04163823102b2 0x1c0c26c84ee81e3 0x2d040e0823101e2))))) (q (q (q (q (w 0x25c22140f19486 0x10de197843689df 0x174c50d80f10ed1 0x3c62e988191b12) (w 0x19a460f8a8f04f1 0xb1c49585871033 0x286c5218b410382 0x8c409c845d0526)) (q (w 0x8c440c4c1f823e 0x20665a08a430382 0x158447c89cf107d 0xb1c40c8d898b0e) (w 0x8c409c8a1b1682 0x286e2e9811f183e 0x286a08ec11d1145 0x3c42e984370842))) (q (q (w 0x307e1638d889437 0x206661180711031 0x12cc3c18ce104e9 0x237c1188c1f1676) (w 0x47c11881391032 0x174c0788a1b06c2 0x23f417840f19026 0x2fe40e084b28273)) (q (w 0x204e078881e85e3 0x252a46fc2c70d45 0x704547894b97d2 0x9440bb82311486) (w 0x9542d8829e9437 0x5dc2748819183f 0x304c118827904ea 0x3a2670c23104ea)))) (q (q (q (w 0x18fc2f6879d0222 0x151445e802b03c6 0x4f40ab809b034e 0x25c03e8a7304de) (w 0x2fa45fc81870126 0x13a440c825905e2 0x69e67084b30c8a 0x20640d385b10ba9)) (q (w 0x204c670864509d2 0x286c5a040f181e2 0x69e118827504f2 0x132a118c44d098d) (w 0x8bc139426f889a 0xbc6141876284e7 0x136a274c94b0275 0x16c659f83f51956))) (q (q (w 0x334a25dc1a10975 0xe4c1c6463f816a 0xe4e0848d3e871b 0x1bfa322c0df18d1) (w 0x4ac58f46ff861a 0x20662718abe9027 0x32fa4a5c0531361 0x108c15a49b185fa)) (q (w 0x286e17e8c88856b 0xd8255fc2e91871 0x25c66b43618b46 0x11ae085846a963f) (w 0x39a5fcc1a31a11 0x21d601b81fb10ea 0x266261cc1cd0abd 0x275c3c44c69889a)))))) (q (q (q (q (q (w 0x32260fb881893af 0xbcc655c9030461 0x268e0fa89a2997f 0xeca669c2891331) (w 0x27d21c8c8690722 0xf842ec42d385a6 0x228c6ac8cbc90d3 0x32f651686bc93eb)) (q (w 0x2b564518ad514cd 0x39a66bc2830d45 0x1f721a8c46f06a2 0x2002670c75b0102) (w 0x226a684c7530526 0x5fc5d64d3f8512 0x2b43f74ba19742 0x35226c4c78f102a))) (q (q (w 0x8d42c24d49815a 0x33c40734d8b87f2 0x43c1df8a689b1b 0x363e11c8710821f) (w 0x1f526c8c9d70f41 0xa1443046cb8d96 0xa145964d938fce 0x1e74023881e9b2b)) (q (w 0xb3c16f87709b2f 0x366e24588149b33 0x35b26cec6d31031 0xc6c2164d6d8412) (w 0xd961bc83649b3f 0x18f26d0c6370db5 0x2143b04da38056 0x55410481849b4b)))) (q (q (q (w 0x327664e881e830b 0x1f8a6d3cc95098d 0x36966cf842f1b4a 0x21ca384c3f50e11) (w 0xef43834da9942a 0x204a6d5c4c70996 0xab4155801d035a 0x1d2c14987a09027)) (q (w 0x6d619f81b49b5b 0x158a047c001011d 0x158e11983f9086e 0x21726d7c3e10389) (w 0xe8a4f0c7e513c2 0x31cc0724db186ba 0x36ce166877498e7 0x1f726dac1911545))) (q (q (w 0x348c3b24c7998f2 0x2f9e5f387a09a47 0x36de3c181230e8d 0x177a6dcc2930e91) (w 0x9f41408a7b03ba 0xde41c0853483bb 0x5cc0b384fc9b77 0x2fee1198bfa82cf)) (q (w 0x17aa6dec4d91061 0x271c57845eb87d6 0x9744754dbf8ed2 0x28b437d86610cd6) (w 0x1d2212ec2cf0322 0x370e08f8dc18232 0x37163fd84d10ff1 0x228a5dacbb50fc9))))) (q (q (q (q (w 0xd0c2064dc7889a 0x372e370851c9b93 0x66a6e6c699074d 0x34dc2194dcf8c66) (w 0x374e11a8afa9ba3 0x26b2387c13d0e1d 0xf7c5dd801d063e 0x12c41d38dbb0672)) (q (w 0xd746d886c909a2 0x186455d86e7120a 0x2b6453243df9122 0x1d0c086879c8963) (w 0x142c2db8428935b 0x2e545ec83128853 0x2f662458cee972b 0x37561f88b1d09e5))) (q (q (w 0x11ca08ec3bf0239 0x37661f08dd7815a 0x2e32696cd2d0af1 0x1dea6edc1fb006e) (w 0x2f944134ddd85be 0x139c2708835109a 0x2136226842c904f 0x21a639e88690e8d)) (q (w 0x25be687896f0ef1 0x2f963a180370f39 0x9dc13c818317d5 0x28545794beb89d6) (w 0x3786084879c9bbf 0x376c2e84de38eca 0x265452d87649bb7 0x2b0c2174de58f3a)))) (q (q (q (w 0x2cb443687009bcf 0x1c403681a69bd3 0x31c2954a5d94ba 0x36166c284dc8a57) (w 0x37ae0368069141d 0x2aba64ccc990ed5 0x2e4a557ccc90b76 0x20924bccafb12f2)) (q (w 0x12045ba4b5396a6 0x174c3bf4cc9890a 0x37be6cc86a29bdb 0x129a6f8cded1411) (w 0x37ce3518a670b4a 0x37d618a802b1ad1 0x25ea6fbc5690a19 0x37e641883fb14a2))) (q (q (w 0x7163b781c50e91 0x37ee07f80f717ad 0x326607f80f71931 0xf643c181cf0389) (w 0x37b41fc877700da 0x71603985810b0e 0x32646cc8c2d0d45 0x8d4119806b1062)) (q (w 0x7160e285851bda 0x73e6f68db90f05 0x60e28681830a59 0x14b62428b2b16e9) (w 0x22e61fc88b90885 0x370c3bb858718d1 0x1b404b86690e4e 0x73c119894117f6))))))))) (q (q (q (q (q (q (q (q (w 0x1dde6f6878306c2 0x1a45eb87031bdd 0x1ddc0e782330126 0x37b43c1836109b2) (w 0x37ec6f74c99838a 0x161c2c18ab500e2 0x73c3bb8c991136 0xd841198df109b2)) (q (w 0x73e0e28ded0f06 0x12145ba89cf1b31 0x160c2c389991256 0x30b43c18df100e2) (w 0x1df23bbcded039e 0x370c3bb453b8a76 0xd642a2853a8eef 0x240426385c11992))) (q (q (w 0x24ac33586730dc6 0xafc0c382c705e6 0x7142678783058a 0x37bc6f681cf185a) (w 0x37b40e78c2d1be2 0x1c9a0e7c7771b86 0x7140e7857d00de 0x37b46e18a0914ce)) (q (w 0x37b45328782838b 0x36e46f881c50f02 0x22d20e2cded0f06 0x16bc48341cf809e) (w 0x15f61c483128a77 0xe82371c0810ed1 0x2a1a3bbc6bd0d2a 0x15f23bec3f9012a)))) (q (q (q (w 0x279a2bec32f1472 0xc434947818056 0x217a51cc0e901ca 0xd046ce485f8ba6) (w 0x23fc12381b30816 0xdfc3518af31136 0x1edc65e84c70996 0x1174149811f101e)) (q (w 0x217c431440b8ece 0xef4341440b8816 0x328c53388a3090e 0x1d9e4488901195e) (w 0x1ede0fc828f15e5 0xd642428cd50745 0x11ea407c48308fe 0x21ac1ac86bd1a5e))) (q (q (w 0x203c05080e71a2a 0x1a8c30581b488f7 0x12744488aa11ab2 0x217e1418af2901f) (w 0x39a431c28904d1 0x21cc45f81f50f02 0x11a41d047818ba2 0x32661258940956b)) (q (w 0x328a664c1191ae9 0xa143514cd58bca 0x2062697c6b11a2b 0x11545334d758682) (w 0xf0409888c50d02 0x233c3e381fd0786 0xd826ceca2d0cd6 0x2ab41da4ded82b2))))) (q (q (q (q (w 0xcac1e54aad83e2 0x10c44cf84ca8797 0x184c43589310d7a 0x5fc0ba8510933f) (w 0x68c52f81ec82eb 0x71c4ea45118cf2 0x1a8c152865894bf 0x297c15e4df1912a)) (q (w 0x297e0ac81ed1802 0xd2075c0ad01d5 0x307c2c14dfb88a6 0x37f616a8aa8983f) (w 0x2a6e01c8a9b1909 0x112c2618bb70741 0x1a6418d8d5b0866 0xe926ffc8911586))) (q (q (w 0x11b443c8045063a 0x112c2618447097e 0x121c2448948874b 0x12fe3bb84c4890f) (w 0x37fa3bbc3a51b3d 0x130c21380f3008a 0x1a6456186190eee 0x2ad426247779122)) (q (w 0xd7426b8bb6956b 0x25243118c65074e 0x229455a83bd0776 0xf844488abb1202) (w 0x2b0226bc31b07b6 0x2f2c6e08ab5816a 0x135a5dbc0ff104a 0x2edc3a788910d32)))) (q (q (q (w 0x135e3ae87550e9a 0x135c632cadf0eb1 0x135e07f8bcb1b82 0x2edc3a7877718c9) (w 0x37043ae874d09ae 0x370226bc0ff1796 0x1dde07f8bcb15be 0x2bc67682ed1545)) (q (w 0x13125dbc03f031e 0x25a2262c4890776 0x333c05b8b29046a 0x1d543a681d3176e) (w 0x1d3a5dbcbcb0eba 0x13144768bb7156a 0x1d3418b831d084a 0xf645e580ff0eba))) (q (q (w 0x11c2212c3e10816 0xe841d384c1002e 0x27c46ae4ab586be 0xe841de83bb0986) (w 0x15442c38aaa8987 0x11a43b18b09120e 0x2ad4261835906ba 0x1a645618619084a)) (q (w 0x174451688910d7a 0x37043ae874d0ea2 0x135c3b083d9104a 0x1ddc3ac83e10816) (w 0x18641d2842e884b 0x1f444886991586 0x1d3456f80f70eb2 0x3fc560874f0eba)))))) (q (q (q (q (q (w 0x10945e580b51796 0x20945e58dc11662 0x2d45a643a581fe 0x37041d28757084b) (w 0x2d321d2c8251796 0x37041d2875b0172 0xaaa234c8251796 0x130e10d8a2503aa)) (q (w 0x1d8226bc5510489 0x299420589691ab6 0x10563b48415138e 0x267420a85d30ec9) (w 0x3dc035807d00da 0xe943ad80b90ea2 0x370407f8b310eb2 0x2b7c23487571796))) (q (q (w 0xe9607f8bcb1b82 0x1c2220acb3f0815 0xe43ec4469972a 0xe4411474f8e66) (w 0x2143f347598e8e 0x114c41f47778eca 0x10cc1f089f18eb6 0x16142054aab8862)) (q (w 0x14a6294856a8b0b 0x3aa55ac1050555 0x1c457340eb808e 0x2b9e0d1885d0752) (w 0x2ec13d8bd715e5 0x2b9c0f781f5198a 0x3c42058b37027a 0x187c42b80c1072e)))) (q (q (q (w 0x1894163878095cf 0x2b9c19a47818f42 0xac5cc89870b6a 0x1e0444885ed01ce) (w 0x1e8406380690142 0x1e8408184f10182 0x1faa19ac0bb0182 0x187c4a088331a72)) (q (w 0x1e84081833510ae 0x1a403780c10176 0x3a43d043358142 0x1e822dac02b00a6) (w 0x1e060158053112e 0xb1c3c08cf903dd 0x18923c0c3350582 0x7b408681f51ad6))) (q (q (w 0x1443a380530f42 0x41c3b44ae793fa 0x195c2f685b5020f 0xb1410986e304d6) (w 0x1443a380530f42 0x1fac4fe8335027a 0x20ca2dacae702a6 0x40c54387810116)) (q (w 0x71c17287a102be 0x1cc5c787eb12b2 0xb145c1822f00d6 0xcd62da83350c4a) (w 0x21ca2dac41915d5 0x2f1441f410d821a 0x35b45e3478190ba 0x20442e0886107be))))) (q (q (q (q (w 0x15d442887b9109e 0x14d4109891f0dea 0x2aec37384d106ba 0x102c42b82291046) (w 0x20fa2e0c33515de 0x1cc42e85c11316 0x12142e745c1866a 0xe9c18d88330aee)) (q (w 0x7345c78cf70056 0x2e9c6bc83590aa2 0x1a6438685c11772 0x215c4118891145a) (w 0x8a457784dd066a 0x17061628625058e 0xb1c1728bef0b99 0x2b9e5c182c1171e))) (q (q (w 0xe8c1bb83390d01 0xd641b8858f074e 0x7344ad89830816 0xce4008832686ef) (w 0xd7436483a70856 0x18dc1bb885d0f02 0x90c14085df0262 0x1c34135826515ce)) (q (w 0x174451686990ca2 0x1ee442788111122 0x6ac27883351046 0xac1628213107e) (w 0x4f41728bef1406 0x71c0f681590fd6 0x17045c781ab8582 0xdde69d88608487)))) (q (q (q (w 0x68c2e08b830486 0x68c1bb85c08487 0x12941ea856a86ef 0x15c03989d30baa) (w 0xb941b681ed0a0a 0x260c0e389fb039a 0xb141608335171e 0x68c2e082431706)) (q (w 0x13407e41cd86ee 0x33dc5018b8e8487 0x24821bbc1a31706 0x1bc40818833125e) (w 0x1ac3f580730f42 0x73409e8159009a 0xb940d58bf903da 0x17044288b8f038e))) (q (q (w 0xb141098b830582 0x6ae1bb802b0346 0x15c0358ab110e5 0xddc16082c7058a) (w 0x17045d6820703ea 0x6ae0d183350356 0x22442f6810301cd 0x1e84050802b0176)) (q (w 0x2cd2081c1ab0182 0x24c4a085c103d2 0x215a0e3c0c1045e 0x2eec2688861152e) (w 0x8a409d898b107e 0x2aec37382bf00e6 0x21443d1840b09be 0x6740c3882310ba))))))) (q (q (q (q (q (q (w 0x28b43358dbe839b 0x14c06081cd058e 0x71e0e387eb0206 0x7364c58073124d) (w 0x71c0e683bf0f01 0x14c41180c10056 0x71e02687470206 0x248413d82710fd5)) (q (w 0x19ac2f686e905e6 0x28b444882c703d2 0x1cc41982bf058a 0x31c4c58d0107ee) (w 0x40c0e387a10056 0x1d1c08387a0839b 0x9c6577840a820f 0x102a1bbc1c70dd1))) (q (q (w 0x13c41ef850595ea 0x1b242158833064e 0x1f43dc884f1022 0x2aec48283a70022) (w 0x2522193c82306ba 0x1a24193837f091e 0x4405585d70bca 0x17b41d380e70672)) (q (w 0x2aec4488897120a 0x1ee442788110f02 0x208c42e883f06ba 0x40c01581cd06ee) (w 0x1e8a0e6c1c70f42 0x20c42c0892515d6 0x1b8c3f54327846a 0x1e8464b8833166e)))) (q (q (q (w 0x73419a81e9038e 0x1e84083889686ef 0x71c0e6805106ee 0x338c26341078056) (w 0x232c080887286ef 0x1c3454643df8ffa 0x10ae516865f080a 0x1fba247c0471b19)) (q (w 0x163e247881518c6 0x20ea344c8eb0f15 0x1e063ce88590922 0x2cca4adc1b70c39) (w 0x2b9e1f08a8d8b12 0x2bbe05682cf0559 0xd7e055835f08e5 0x241a57ac2e317d1))) (q (q (w 0x204a2cecb050b3a 0x2c260b6821b04fa 0x1e8259fc20517b9 0xfd42054bb79782) (w 0x8b6116840a87eb 0x102a2cdc59b0815 0x15fc20545818b02 0x160e2c1840a8aff)) (q (w 0x167a26cc4d90815 0x8d4205459f8ada 0x137e2b684de846b 0x102a1f5c3eb0815) (w 0xfec20543f387e6 0xfe61fc840a87f7 0x102a119c2330815 0x287420548d191a2))))) (q (q (q (q (w 0x13762b684dc943b 0x102a528ca510815 0x2904205497b92f6 0x2c16582840a9483) (w 0x102a57ecafd0815 0x293c20548839106 0x2496492840a949f 0x102a432c8650815)) (q (w 0x1e1c2054b7b96f6 0x89e113840a8f0f 0x2ce25d5cbab0815 0x1e8c2054b398ada) (w 0x1aa6354840a8f47 0x1d124b2c9650815 0x2f8c20547458ada 0x2f165f9840a9783))) (q (q (w 0x102a463c8c70815 0x308c2054a7394e6 0x2d0e5a1840a97bb 0x102a526ca4d0815) (w 0xd2c205434f869e 0x22ee45d840a8697 0x102a5f1cc130815 0x228420546698cd2)) (q (w 0x273e4e7840a9143 0x102a3e1c7c30815 0x171c2054907920e 0x2c46588840a8b8f) (w 0x102a21dc43b0815 0x2e0420548319062 0x22ce459840a9703 0x102a59dcb3b0815)))) (q (q (q (w 0x1f4c205422b8456 0x1c5e38b840a8fa7 0x2082594cb290815 0x1eb420548218ada) (w 0x290e521840a8f5b 0x102a5f7cc150815 0x34f42054b499692 0x304e2b68d6297e7)) (q (w 0x102a4b4c9690815 0x2d0420549c19382 0x3c6078840a9683 0x102a274c4e90815) (w 0x16c420541a7834e 0x25364a6840a8b63 0x102a21bc4370815 0x94c2054b7996f2))) (q (q (w 0x1c26384840a84a7 0x102a2b1c5630815 0x36f42054c159b16 0x22e645c840a9847) (w 0x102a5cacb950815 0x15b4413477d8efa 0x31962b68d84904f 0x102a64bcdd30815)) (q (w 0x2fec20545eb8bd6 0x2abe557840a97f7 0x102a52eca5d0815 0x14ec2054ce39bf2) (w 0x2cf659e840a8a77 0x102a288c56d0a21 0x11a4205456d983e 0xc9e193840a88d3)))))) (q (q (q (q (q (w 0x1ff2205c59d0815 0x13c412459d9196 0x22d260fc0ff01f6 0x19ac5814cf980a6) (w 0x124c4494b03945a 0x34f61fa898a9127 0x40c2e985110885 0x1a8c17a828503ea)) (q (w 0x28b433580c101fa 0xb1c04a897701fe 0x30416280730c4a 0xbc617886a28207) (w 0x3fc31282c70206 0x2a5c5cb410392ee 0x20740158a190886 0x3f44ac88910d32))) (q (q (w 0x20e426f80c1012a 0x674114813b11c2 0x144608181a3108e 0x1d412b80d105cd) (w 0x25dc28882bf108f 0x40c0608095033a 0xafc16382f08a23 0x40c0d1851100e6)) (q (w 0x40e060897701fe 0x1e8c1fc819d108d 0x25dc0818271046a 0x1ea081c0c1012a) (w 0x1d420d80d104ae 0x36c441d40d1887a 0x16fa178cc47103e 0x311c59c88a3088a)))) (q (q (q (w 0x9ec14281cd0ba6 0x1cc15f82c70d46 0xafa1f6c3f907da 0x311c45140d181a2) (w 0x144622280ff0ba6 0xa14327866b1799 0x7a428881c711d2 0x8d426f850d027a)) (q (w 0x286421e80d10426 0x25dc07f895907da 0x3f4081852f009a 0xbc2068c0c1012a) (w 0x7342e988910d32 0x1cc15f82c71a2a 0x25dc07f895907ee 0x25407e804d0056))) (q (q (w 0xa1447f41cd8182 0x10f422285b7038e 0x734060851501fa 0x34604a810301a2) (w 0x9ec0f488df0575 0x17a4662822f166a 0x2544bb80fd01fe 0x2ef2068c0c101a2)) (q (w 0x302436341038186 0x71e4a784c703ea 0x2b120e6c21b0cb1 0x37215dcabb09a2) (w 0x2504638407980f2 0x91c26642f180fa 0x17442f7821916ba 0x14465198a6687db))))) (q (q (q (q (w 0x1d943f382830399 0x211e10d8cfa8b6f 0x12c63f584450961 0x1c7a46fc49d1bf9) (w 0x6c68748e19a6e 0x175c05580e7129f 0x228c5338339090e 0x18642f688e10112)) (q (w 0x84c2c14a339122 0x2d7656c816e958b 0x2e5e3e78ad91659 0xecc5568be10ad5) (w 0x1dc2556c051079e 0x47c1d24bbd8232 0x30260fc8c2497c3 0x57e099819d02bd))) (q (q (w 0xa1436bc6d70b51 0x99c0a7826499f7 0x20c403588ba829f 0x343e3f08415882a) (w 0xac45589c30f75 0xdb43ec85b106a6 0xd3420c831306d2 0x110c5268583062a)) (q (w 0x30c034806f0f12 0x11fc1ac80a1139e 0xfd43f087cf1166 0xd4e2c38ac4869b) (w 0x1f5416a8a61055a 0x288c250876f0f9e 0x17a43c480e500fa 0x17bc45f83f50142)))) (q (q (q (w 0x1f3c3f084c70d8e 0x16c61a68485088a 0x16c45148b27172d 0x1b1c33a83f50faa) (w 0x11143e787e1098e 0x2d722d8c34d090a 0x1d4407280e9002e 0xe2c45d8b2700fa)) (q (w 0x1f5c3d287df08ee 0x1b1c30188bf0cea 0x11143e787e1098e 0x17a43c4834d090a) (w 0x136a1c5c5b116f6 0x343c1fa86ab1bd6 0x2ae223bc38b149a 0x1c3426484c708ae))) (q (q (w 0x1f7c2d8ca2d0d7a 0xd3424287cf0fae 0x136419983370a5e 0x343c3a8847710ca) (w 0x293403585830b0e 0x2982199c3f50716 0xb5424287cf1302 0x136c1968b1d0ede)) (q (w 0x1f841c588651a1e 0x545cd46ab869a 0x1aac2c385830426 0x1f5c3d287df0faa) (w 0xcb458e876f07ea 0xe2c4328d0f09b6 0x3404199834d0fc2 0x11dc1c58a4d0666)))))))) (q (q (q (q (q (q (q (w 0x382196c909002b 0xf8419243338dbe 0x23145f88332869b 0xcce3f587d70fbe) (w 0x299a1c5c4090961 0xa2453244099976 0x11de04288e1107e 0x1624532825f0999)) (q (w 0x1d6c3b483e111c2 0x230426f44b18ea2 0x1eee03e8c6c8d57 0x2792204cb750811) (w 0x1f86060862503d2 0x21ca432c28505e5 0x7d41088b4d18b6 0x3046c1856901fe))) (q (q (w 0x14c0f8850d02fe 0xb1c53c421189be 0x2b0c3358aab05e6 0x2b6413486570c9e) (w 0x3e4114807d01fe 0x1fac0608b8f01fa 0x111401a456980a6 0x30dc4d082590b7e)) (q (w 0x24241718c9a9213 0x3040aa85d30fc2 0x30407e807d00d6 0x15a4283831500a6) (w 0x8440aa813d062a 0x375407f89f48423 0xee418989871b06 0x2e8c1c484eb06aa)))) (q (q (q (w 0x14c26f82110a16 0x13ae0608b828423 0x279c67b856717d2 0x84602982110346) (w 0x137c029817b03e1 0x193c335886482f7 0x17a44f28269058e 0x168c56c817b027a)) (q (w 0x355403e8d8301fe 0x84402980c101fa 0x26a20aec15d0282 0x8460d1817b89be) (w 0x1754186859f0b7d 0x5fc0ba8a4b0662 0x27545c18be91ada 0x57418789a90182))) (q (q (w 0x5d60ae821103da 0xc3c0bfc4eb0275 0x5740ba815503d2 0x3e407f8a8a82eb) (w 0x84616381ef056e 0x8440fa8ad90271 0x13dc3514211858e 0x155a275cad90182)) (q (w 0x230227bc4d30cee 0x280401a45078fc2 0x29e45008aaa8a17 0x142c4a186590426) (w 0x50448f893115b2 0x20fa285c50709be 0x28fc4b78c4306ba 0x2dc07f8d4b13c2))))) (q (q (q (q (w 0x3f407d80a1018a 0x174433a8a9f12ce 0x155c03e850a8aaf 0x7c40fa85070282) (w 0x57410884eb0fc2 0x5744d4421182ea 0xb8c20444eb89be 0x262c2e980ff0fc2)) (q (w 0x1aec060806d01f2 0x137c39d813b09d6 0x5fa204c15d061e 0xc3c20481a319ee) (w 0x5fe0ba815d0422 0x5fc0ac86ab1af9 0x57604d815d02ea 0x1d7a0bfccab10c9))) (q (q (w 0x14642d4421188ba 0x10261098580861f 0x174c428821114c9 0x174c53588508423) (w 0x8d44a642118422 0x30d43af42118422 0x1fdc1678a2d0cd6 0x212c2e988510422)) (q (w 0x37603380dc8423 0x13ae38080ad1a25 0x141e07f80d913b9 0x324a285cc590991) (w 0x12c625884770f9e 0xc4a2abc36d1655 0x84445b43138422 0x15a61088b048acf)))) (q (q (q (w 0x2c9a09dc2110275 0x844433459f8422 0x19de1088b1c8c9f 0x257a355c2111169) (w 0x84437846bb8422 0x10d610884348de3 0x1be21e3c211078d 0x8445fb46f98422)) (q (w 0x1f861088a228ebf 0x22ea3fbc2111805 0x8445ac484b8422 0x219e1088cb890a3) (w 0x1ffa45ac21116c1 0x84421d47ff8422 0x3be10880ee8877 0x3152115c2110455))) (q (q (w 0x8443e948b78422 0x22ee108890a8fa7 0x2d221e8c21107a1 0x84465b49098422) (w 0x25361088d469217 0xf220dfc211037d 0x84411143c98422 0x257e1088a8e8447)) (q (w 0x35b21c8c2110721 0x84406d496f8422 0x26061088a9881b7 0x73a4eec2111729) (w 0x84423441cf8422 0x102e108840a88d3 0x40a4f0c21119f1 0x84420a41038422)))))) (q (q (q (q (q (w 0x105604288628423 0xf9a431c3fb1315 0x356c6e883ff148a 0x225400b80430636) (w 0x372404f4a01912e 0x2bca511c37f013a 0x350c6b34a4584c2 0xbf417f8b8a9497)) (q (w 0x26c0c8826c949b 0x29ae3f682ff05f6 0x2782547c44f0ea9 0x2f1c1d349e1812a) (w 0x22441368699030e 0x2a6617f82fb05f2 0x17451f85d31021 0x224434c83a70742))) (q (q (w 0x82c39b82fb05f2 0x2b4202eca9903ea 0xa1451f826901fe 0x75c0ed85d31022) (w 0x359c1d3878d0056 0x174413686990ca2 0xbfc17d82f91122 0x176401805d0136)) (q (w 0xaf21d0cb651009 0x174c408828519be 0xbfc13681870f1a 0x29b44034a9985f6) (w 0x61c54c89271557 0xbf417f82fb04da 0x15842c14a99846a 0x111422683a0958b)))) (q (q (q (w 0x29344c486fd0b56 0x174c40882850b12 0x2143aa43a180ba 0xe861d08a9895a3) (w 0x1d544e18283142d 0x2b4461d86af0ca2 0xe84535852f00a6 0xa9435b4a9980ba)) (q (w 0x1d541418c1d14b6 0x1abc33a88bf0ca2 0x2a643c6808b1876 0x204254cc3a10fda) (w 0x174c40c887f0b5a 0x1cdc10a81fd0c26 0x1446b283930d86 0x13c418087a90056))) (q (q (w 0xa0c5b2844514d6 0x1fb454c88050eaa 0x1dca10ac05d0742 0x49405080a301b2) (w 0x106c1dc83cf113e 0x159c1c483b5082e 0x2d94222832f042a 0x1d54084808101be)) (q (w 0xe843f68a99100a 0x27843c640d980ba 0x29ac54c880501b2 0x1d5202ec05d0742) (w 0x3664c486fd1372 0x49626c8b2513b9 0x375a10acb550ffd 0x11a2180c2fd05f6))))) (q (q (q (q (w 0x22345e28313083a 0x292a1c9c4d915fa 0x8521d0c2fb05f2 0x8561b78b65065e) (w 0x160220dc3a11005 0x14542c389c10892 0x194437e8c7d0b56 0x113421686af126e)) (q (w 0xbe42e98811050a 0x17440584d905fa 0xe4c5554449900a 0x202c17e82fb0892) (w 0x2a34408405d80ba 0xbf417f805d0ba6 0x29342c480d880bb 0x204422e875481b3))) (q (q (w 0xefc39b44498ba6 0x2e0c2b584bf116e 0x25ec2a2853f1006 0xd3c50e8a0f0696) (w 0x2fc2428677093e 0xfd417d82f917a2 0x1a8c08f87548697 0x201c1a587ed059e)) (q (w 0x1dcc17e82fb14da 0xd2e2e9844907ae 0x136c5368211100d 0xd3e17e82fb0696) (w 0x20142268d370859 0x204414280d9069e 0x17417e82f90ba6 0xbfc546405d901a)))) (q (q (q (w 0xbe442640d985fa 0x1364391434f85fa 0x308c1fd8a0e8893 0x1b4035896888d3) (w 0x20c3aa44bf92b2 0x159e547842c8a7f 0xd2a2c0c91f1262 0x167c40887550526)) (q (w 0x22cc406870906da 0x25c45c83dc8697 0x1f5c1a5836d8ac6 0xdb43eb434b80ba) (w 0xb340e5436d80ba 0x1fb43b985870ab2 0xdb42c187e10142 0x25c21d80c7017a))) (q (q (w 0x1f5c1a584850466 0x72e1fa880d00ba 0x20321a5c9450461 0x156c57b436d8ba6) (w 0x153c6728be88ab3 0x34dc1a745598ab2 0x20420e5c1cb100a 0x7c20e5c1cb06da)) (q (w 0x122c4d5434f8412 0xbf417d8a6c86db 0x201a0e5c1cb100e 0x111421e848b07ee) (w 0x1cdc1df89631102 0x3dc01580ff0246 0x26417d82f911ce 0x156e05a805d0fae))))))) (q (q (q (q (q (q (w 0x1efc0fd8c6d0ba1 0xac2ad880300a6 0x48c39b80ff11ce 0x1f5c04c80b501ee) (w 0xbe42c0455b80ba 0x156c402858185fa 0x1c260918ac08ab7 0x72c17e82ff1a59)) (q (w 0x1a8a405c2130f53 0x202c13a827b05be 0x4642c088050132 0x1743eb855b0ee6) (w 0xbe42b388048233 0x9cc3f6455b85fa 0x21cc57982a504f6 0x4f43d4878d0222))) (q (q (w 0x46448f8a1f0a02 0xbe417f805d0fae 0x7c43df42739012 0x4f413981f503b2) (w 0x225450f802b0a02 0xbfc17c891f112e 0x202408c878d0222 0x287c469427380fa)) (q (w 0x9cc3d4891f0426 0x1f5c17f82f91012 0x1aac2ad427380ba 0x1f435a802b1262) (w 0xbec27583011a4e 0x4643c6811105fa 0xf3c40642a584e6 0xac01b824f0e6e)))) (q (q (q (w 0x203217fc1190f1a 0x22d424f832b0ffe 0x39c3b980a10902 0x24a42f682ff196a) (w 0x9cc08c878d0222 0xa96152880706de 0x1b407280a1141d 0xa943f642ff80fa)) (q (w 0xa9608c878d0836 0xc0608c83a10f19 0xe865b2864f1239 0x2cd442d898312bd) (w 0x1743eb8a0f131e 0xc0440180c706de 0x122c48742a5854a 0xbf417d8b65088a))) (q (q (w 0x9cc08c878d0222 0x11c25c4301900e 0x4643c682fb05f2 0x1d5217dc2a5100e) (w 0x201c08c878d08d6 0xbec4018301100a 0x25c3eb42a5854a 0x374440242fb80ba)) (q (w 0x1f417e82f905f6 0xbe46e842a5854a 0x36440842f985fa 0x137c139880d0a3e) (w 0x14fc17c40d98396 0x4643c680d9100a 0x4643c6841b054a 0x16b413d8bae81b3))))) (q (q (q (q (w 0x2d6c2228515012e 0x3a20e5c15916ca 0x19d445f82f71346 0x1abc04b855a854b) (w 0x300403e827b054a 0x1e34088880b1282 0x1743eb81590232 0x17613980d90f7e)) (q (w 0x39a06cc0c719cd 0x2fd208cc03d0156 0x5541a7427380ba 0xbee57a822a85f3) (w 0x206217ec1150ff9 0xc062d685ab0b1a 0xd3e0fb81f90bcd 0x2c7c1fb80970de1))) (q (q (w 0xfa437f847e8837 0x11ae23a87e087d3 0x33dc5018b830275 0xdbc50e44b98346) (w 0x128c20987e089d7 0x128e22e8a668827 0x147e21e84170195 0x9ac30a80171b1d)) (q (w 0x22fc328868b1242 0x2adc544453f80ba 0xd5c5a8455b8916 0x25c663435796ca) (w 0x2caa2c0c7230acf 0x193e268826d06b2 0x24c05a863f16d9 0x7dc11d85e68d6b)))) (q (q (q (w 0x1d9c32c86a30f6e 0x17408f8283072a 0x44e08986c4823f 0x10f208dc11b0539) (w 0x123441d46ff87f2 0x17ac2b4473794ce 0x14ea2f5c4d907f2 0x14ee2f586ff07f2)) (q (w 0x2e323aacd930d45 0x7840948a450fbe 0x248c2e88117008e 0x269a3b9c05d1576) (w 0x1e3602e848f003a 0x1f9c3d4cc1b112d 0x269c11d85de8f7f 0x76401d826904ca))) (q (q (w 0x194c0fb81f90f7e 0x212448f8755147e 0x364c43087e70f6a 0x1f4355475580ba) (w 0x424548879c8f7f 0x14fa3ebc7650e36 0x1744579804103b2 0x2b6a29fc08b112e)) (q (w 0x37442258017001a 0xf844708897112a 0xcec2d347ed80ba 0x3ea19dc51709f6) (w 0xf642c145178126 0x4bc63f87b08fff 0x32b441548038252 0x2b541df8d6e900b)))))) (q (q (q (q (w 0x17451a480793ea 0x8242af856a9013 0x52c066455f8266 0x74298880b8bae) (w 0x197c15586dd0b96 0x84c30d85df0b0e 0x168c2c2827d0afe 0x2c441fd8d930fce)) (q (w 0x17442f78a2d0e1a 0x21243da891f143e 0x1b74405457f80ba 0x168c13e861b0bbe) (w 0x21243da8d930fce 0x13bc0a0480b80ba 0x332190c3150642 0x176c2eb86dd1a9a))) (q (q (w 0x1b6409e85010642 0x654405805d10b6 0x1ff42bf84d104da 0x247c50f8a2d0cd6) (w 0x1a8c13d81ff03fa 0xc8643988490f6a 0x1a2c01580a10971 0x24ec07244ef9242)) (q (w 0x684312457f84ce 0x304c02b480b85ca 0x183c2e7480d99ee 0x1e740808c5b01ce) (w 0x29d41c3861c8c1f 0x316c3da860f019e 0x5b430889470c12 0x19ac6bb877f14ee)))) (q (q (q (w 0x6dc3ce80e710d6 0x21ac3358d770c1e 0x1baa1c3c79d01ce 0xdf400d81bb0bc6) (w 0x11c406785cf0012 0x2434304894701ca 0x124c335866d10d6 0x167435140cf80ba)) (q (w 0xdf62ce886e8377 0x2a8c2f681d71969 0x1ff43ce889107be 0x284080859d0efe) (w 0x26c05e80c3018e 0x183e0e98a368c13 0x207a375c06f00d2 0x7243a1836f07fa))) (q (q (w 0x32d401581ef0406 0x35840cf866b10d6 0x9ec12a81770276 0x26a0bbc27504f2) (w 0x136c2c181770dd6 0x1bc03480a11622 0x31c3fe879d00e2 0x2f406181010efe)) (w 0x2ef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(9,13423141001),(10,986406528108871734),(16,2028404384167864260245419238465542),(17,129207784546474),(23,1117019166056308890),(25,1360178899908419626),(26,48384350666774),(37,193138595101796550231355113478),(46,67),(48,62871780364736984255660168),(49,72845455256526777952116878),(60,8117414168678488031372),(71,10256632915856673923083),(72,14462634693044667080710),(77,1425454),(101,1117010919316668566),(102,108816532174561988472799270),(103,53337423491610958769086355416348311567),(104,118210050777247),(108,1058466321506164911),(109,8523382166934332252302),(110,8117517755318208249996),(112,113652309244507546731610184),(114,1288047087694594070),(115,1288047087694594062),(116,1288047087694561294),(117,86441553765684210439544854),(118,1414162722278776874),(119,8670956116774760267930),(120,102816619053134),(121,12322888959833724805134),(128,131951999811617),(129,1040451924875534486),(130,2028404386284037923462673126735878),(131,1116995523670302840),(134,32988570312721),(135,50582836731921),(137,1441184320109912089),(138,131953946189999),(139,355810211233259542),(140,10551947481160811274251),(141,1441182670238457873),(142,48383813427217),(143,247615513834305575259969101846),(146,8892389116448593272946),(152,14905419600110310195234),(155,16644513965),(156,4026990640),(157,12081004712),(160,1753174),(166,1378133375638200343),(167,767611684168065468537604784168),(168,10847144912192706764806),(173,1040455772025569454),(174,69823362131476081516896302),(175,8486344547104082747565),(176,120410684514446),(179,1612345298024603689),(180,846853145309220565352855535686),(181,891425031574011810672575840326),(183,29233222134314316329596796922178171858345584148490),(186,571992982581065577735075782771),(187,8855473103703685423218),(189,8634116675671562698867),(191,4464526444836212367392),(192,12617969311018801094687),(193,9150666051479267647654),(194,72846340961464289745772680),(203,10994520702001000833034),(204,10994736874783114616842),(205,10994736881380184383498),(210,1040418382992457758),(211,842273745968218226),(212,1117021362932097195),(213,9150643509288452178040),(218,25942769225122153660669548427196984680334556897306),(221,1080966175619743776),(222,128452353101016640017219596),(223,98967926169768),(225,119861063303371),(226,1277980),(227,433321934011076674869470167066),(229,113647550407924927855714425),(230,517946396499173398),(231,8523364149783822516369),(232,8892389092256384262289),(238,7870322672225898957079418149060642),(245,792729753094307879),(256,747805852612901954708832616486),(257,1058442131310518414),(262,103916131229846),(264,124259512541298),(266,8892389116448727556303),(270,1378133375436881971),(271,1378164161762459699),(272,1378164162030895155),(273,72844680538322124993282214),(274,118209849516213),(275,120960977182834),(277,6936818041063652671602),(278,12148170866),(280,1585333595462623264),(281,12282388594),(282,12550824050),(288,7600896314770914394139),(289,788217356300238993),(290,7248511035),(292,11031603344631304355874),(294,103916131229862),(295,1058466322915647630),(297,8523287577596651708530),(302,481917599413043247),(310,58830449360938),(311,1585333595127021600),(312,102815746965618),(313,15089589791725851959306),(319,123617129618052973334986786),(330,614054529363309102598229131288),(333,16644513974),(334,1441182670238515217),(338,130872677081337733121826838),(344,517946396431958042),(346,846816880043695580120248672326),(349,517973337956999210),(353,846779546229489707),(360,1080966175754780699),(361,1711431637256331309),(376,571994192503022884788084400151),(380,1085494515534733454),(381,562081301574764766021884788850),(382,131953677688890),(383,86446867058562757462065183),(384,62476170258210127769589112657001414690),(388,14794739153262386675778),(391,13872496542763081728041),(393,14228750536),(400,39881424240391857670305807771061452817),(401,12027664488512367419398),(402,846849518089030855946956030024),(403,136354609979506),(406,8080493622092751953943),(409,7626800084242881631041392283811894),(410,9150517408498885935224),(413,113652235457531251960594505),(420,1504253408134668358),(421,1544801198816288800),(422,6937391256114866212516770131591240),(423,15089887040847741313058),(424,27808651527870649867649038),(425,115456573587507),(427,1040455773166624969),(431,12765556771658379026443),(432,15436537977),(433,12765628834200420605963),(434,262473514573408822846990909450),(435,12175328519691929477130),(438,544985586717687839),(441,1053963273782280396),(443,12987453666284765151264),(446,72542412068264950955720729),(449,2028436574840827119644608366379039),(451,594258977182718892941544472590),(452,113813212414094),(453,119309226369078),(454,15906595021),(455,1414189110826254383),(456,1067469673812541582),(457,8892389116448727556210),(458,3691380761),(464,1040453024387555530),(465,1504246261309063182),(466,270360),(467,1504245711217672206),(468,517972787932479526),(483,132505379938511),(484,116562259992721),(485,1085494517682487497),(488,132505379938449),(490,117112015798416),(491,5906038813),(494,1035948325248549047),(495,1080966175754780720),(497,1522266157846528083),(498,34458075595187426402336840),(499,1522279352254496851),(500,8486488680436583743642),(501,118211795902578),(502,4243233067197262110767),(503,1117010367815032890),(505,14295916658),(506,120410953375858),(508,14430134386),(509,14698569842),(514,50583642456090),(516,134155586125875),(517,9150643533480057020530),(518,2028471240184721324206693374050310),(521,995415378846384278),(522,11437526309087280939033),(525,8080642291466648273050),(528,16644751449),(530,113810125070481),(532,1080990919330308294),(533,4243165518150721036314),(534,1540279456911474758),(535,1540279456911474710),(536,1540279456911376406),(537,1540278906820018198),(538,977399330801049742),(539,1040449725315604594),(541,986406528176308338),(548,71032915266509249380204658),(552,117661569327182),(564,1058472920723611762),(565,8154447287109207810198),(566,1558296054712647754),(567,1558296054712647706),(568,1558296054712582170),(569,1558295504352788506),(571,74961444114485487694438425),(573,66196436616743308373516302),(579,14315123812294747291714),(583,355810211233259546),(584,4243233072146943696927),(593,66526627758105),(595,7785373756),(596,1540278906819895321),(597,1585333595462557769),(598,3394561215127013769238),(599,12618090910408166268998),(600,9150566945341980737623),(601,12617998487),(602,3813882065134531181969828853543102339344777250),(603,8296213655892576140887563882840074),(604,1058448728514576526),(605,1085496717980688557),(607,71032915230462858631528562),(609,6369444173129812637842476311650351),(610,1585317102519705677),(611,193520221224992),(612,193520221159456),(613,193519952724000),(614,63779392602162),(617,194620672491619),(618,194621209362531),(619,15905554491),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(628,810745801005662322),(629,8670956121173276180594),(630,131957301805228),(631,708172733763010338040922243103),(633,120960977617053),(635,4021867645710920941612),(642,1035946125620854898),(643,66498447062040091559067681),(645,12987489691780497276944),(648,8043618171435868438560),(651,100616052662414),(653,1621353597059530792),(654,1621361843598065704),(655,1117014218052878486),(658,1121523315976560841),(660,8892393607402762928297),(661,120409074098346),(662,13557268573),(669,1058472920454709362),(671,282276625233717865230715060255),(677,8670987641972487217325),(683,129207382008013),(684,72846451511323793389117610),(685,522476936510504992),(686,128657222615129),(687,72846414752957380297089193),(688,136355885326525),(689,1053960524197716082),(691,1040451924875927735),(692,9150643533480191475826),(694,945857638520127602),(699,120960977658043),(701,1058472916629209118),(702,69823399137573463825432678),(703,16926990841650492131721238),(704,8523413695980551921838),(705,134154512908402),(706,124258908258418),(711,65894058065251029718655002),(715,297140974714950986839901093940),(716,117659959279639),(717,136905640812658),(718,131953878859837),(719,136903762043084),(720,11437526317883373985814),(728,287234129338191196944202989593),(730,136355885293757),(731,1080963973845049366),(734,75264229494205337832972438),(736,74961887160650264221007992),(739,9150580471538589622386),(744,432),(747,1751936541212622854),(748,1666398390298755122),(749,1769950939722104838),(750,1787965338231586822),(751,14315123789751604543522),(752,282280554242613596177798856738),(753,1823994135250550790),(754,1842008533760032774),(755,15089887040847405711394),(756,12215115830),(757,1117021915708055666),(758,3514655),(759,3547451),(760,3984911101120263831612),(762,128657693171867),(765,522476934429868064),(766,3318039),(768,3514649),(769,3547417),(770,1825612478804273427332050008104975),(771,3318043),(772,131956093599899),(773,3514653),(774,837736057318883360),(775,1035928531555762223),(778,11437373169657520111647),(779,109411771653782901061181479),(780,3514715),(781,14499591230488700059682),(782,32947139636544433371283490),(783,127008023109787),(784,11437526324480443850790),(785,3187043),(786,12617998506),(787,3186983),(789,1504245711217238030),(791,3186987),(794,3350827),(795,3187015),(796,2213825487468602064910),(797,100954161410918086504693774),(798,463901001343385614),(799,100615985537169),(800,3547439),(801,247603725700719154157431570448),(802,708167596529302768272017711126),(803,3186995),(806,3350835),(807,8117553743979696939050),(808,3547447),(809,3449143),(810,8855495625550381531290),(812,30790016974870),(813,932341891634380959),(814,4464639043075850993704),(815,32989308665882),(816,26391433527334),(817,113808983597131),(819,16949685320931284633034605010952142854),(820,16375799922),(824,127005942538415),(826,3547457),(827,121510733349021),(828,1080993118353318063),(829,13318999609771288756258),(830,3285329),(831,3318091),(832,14942313105852063088706),(833,15052993570294320398402),(834,3318099),(836,11806753963569981030430),(837,10551929453568162258970),(838,136903627759817),(840,396360199998488593),(841,117570471193471488694116358),(842,3383631),(843,10551785325185745502233),(844,3514703),(846,396364600662482975),(847,3187027),(849,4026990624),(850,916177787583101432530488442964),(851,827009236169709322316370542671),(852,134153036587122),(853,1040449725315334286),(854,544983387359035417),(856,1842027227269890082),(857,136355885252793),(858,927842140230508701),(859,11437373169657520209951),(861,986402131404865678),(865,1288059732078305294),(866,1441184320109936669),(868,481935743771099215),(869,1116994974383554617),(872,8634058129426230091926),(873,2454431560583041301546289728946210),(874,11585073225236054728730),(875,4464634540573118103584),(876,12349530278),(881,1116958681976791063),(882,3416427),(883,3481963),(884,136350046027809),(886,8892393620597304860721),(887,126457998663854),(888,8523382168583801094294),(889,3416435),(890,3449203),(892,121510599155912),(893,481918149437308975),(895,118761685434482),(896,10551947470165694996502),(897,1053945129088696474),(899,1837523629790265410),(900,788217356501598353),(901,136351656140832),(903,91812912316438),(904,34456821090472030252384262),(905,190221619118106),(907,118761685508210),(909,16107307041),(910,34458075451054643992690728),(911,12618090910408166268950),(912,156547503123609431374476603121202731696160),(913,8523413693780991590574),(914,4243215057748501389391),(915,115459191160925),(920,264949393987766175309473579014),(923,1080983763242188829),(925,1121523315976298665),(930,648584874647511056),(935,7600878292668978028559),(938,9150666024529219026975),(940,9150512881256066441231),(943,6899906535768945041562),(947,123314123359377918959812633),(950,4464630028177397710880),(953,6714970653592272502815),(955,131953609859095),(958,1040449725315407986),(960,72544183234975834456121423),(963,972895730905194610),(966,7890052946971171092316472484290583),(971,10604380193),(975,8523364137141049614495),(977,103366643630194),(980,1080894149286420494),(982,120960977199218),(987,25841274978329),(989,130872971697813208642543630),(990,100616052662426),(991,1040449725315268631),(992,1040432130981044275),(993,9187537021625127215218),(994,121508719763600),(995,1441218403963764753),(996,16926990841650492131713038),(997,1950089428668301334),(998,9150404765723522236441),(999,12214255649),(1000,4464630030378300047392),(1001,69823546729544850863652978),(1003,1080977722573037601),(1005,9150666051479267631279),(1008,995413729243398294),(1012,66526627987481),(1014,2332729671694228797331117286088726),(1016,963872582959571002),(1019,8523238036351483216022),(1023,134152364900435),(1025,1612415116274950179),(1026,126458199326809),(1027,64685132110581741728161824),(1028,247614305093061503704348508170),(1029,129205167038621),(1030,581897712522198554209873543283),(1031,247607957346929680281940238362),(1033,52174349017582079009859655311515041832),(1036,31738066224962816346259490),(1040,1117005965138223182),(1042,1179681),(1043,1666451723256750181),(1044,3959832618),(1048,15167873138),(1054,856725236946700783730016108570),(1057,1035926881885814886),(1059,4243233054552609906714),(1061,986406526230118514),(1064,8707921672962383143112),(1069,14161477815),(1071,30239791251481),(1073,1053962723153625202),(1074,1441218405239021600),(1075,8523373161384681005198),(1076,916150590515426508145647042576),(1077,3383583),(1078,2629919),(1079,270246216292581401),(1080,136354877718617),(1081,4026925088),(1082,2213820975621899239441),(1083,1585403424383139872),(1084,247615514018881117783834509318),(1085,70730204155700334916419614),(1086,2066251526631850197006),(1087,3449209),(1089,1058473471284658290),(1090,8377647825138995449960361045000223),(1091,3088737),(1092,123615100291544634567647238),(1093,4464634531778367258656),(1094,1085496717980950733),(1095,157786093322272),(1096,428),(1097,481935193209544730),(1098,17594266632214),(1099,17594266599438),(1100,119857371365409),(1101,66528238829624),(1102,3088695),(1104,1058472919582457970),(1105,5906235424),(1106,3481959),(1107,1585333594590093344),(1108,16106397727),(1109,7600878300365559554063),(1110,1058466873409683663),(1111,15704342561),(1112,5905973277),(1114,986399382491603098),(1117,8892389088408227872910),(1118,1035945575932575886),(1119,3547423),(1120,1058448728514674830),(1121,11142297321521979711530),(1122,1824012830908153922),(1123,846779546565165170),(1124,131956026343517),(1125,131951864815675),(1126,981834202628743191),(1127,175929981050912),(1128,103366643671154),(1130,932341891634348191),(1131,19949416053143706691256326),(1132,120960977617055),(1133,10551947470165694996494),(1134,3357703786014794047517),(1135,66528171483165),(1136,517963990832963606),(1137,11142315338119512449038),(1138,6107627552),(1139,968374535870169230),(1140,1396182408629731366),(1141,175925820325936),(1142,2028466291749516060052333485178886),(1143,113257818472505),(1144,3394610785512663023642),(1145,2629947),(1146,265743167696224287),(1147,1044962122311065775),(1148,522467590460112928),(1149,932341340871843994),(1150,321),(1151,66527433523256),(1152,3514721),(1153,2892097),(1154,3481935),(1155,1099007517198532722),(1156,1121520563573293170),(1157,8080516178031825715357),(1158,3383643),(1160,2842939),(1161,3416379),(1162,2580767),(1163,86322065391674),(1164,12765628834200219279389),(1165,72538648572195291275821096),(1166,1040449725382910154),(1167,420),(1168,10551929453568162258958),(1169,3481903),(1170,124259109585010),(1171,986391134678106271),(1172,3506207),(1173,4464634531777025081376),(1174,4243016880121228558358),(1175,10588822941716789379103),(1176,3449175),(1177,1292580927314640918),(1178,26599578080260235488075790),(1179,3383639),(1180,136351656386614),(1182,463901001410535438),(1183,4026990623),(1184,1040432131183337622),(1185,1117010367546597430),(1187,3416445),(1188,14315123807345938333762),(1189,70730646931632093517963423),(1190,103916399558813),(1191,104576326557677773400432651),(1192,986391133402873998),(1193,3652689537967054733318),(1194,120411020517526),(1195,1062978718233223343),(1196,932341340804694166),(1197,32947139636544433706827810),(1198,2213825487468333629454),(1199,842274846687944858),(1200,120408805474463),(1202,1117016964818419826),(1203,3416411),(1204,1058472920119394418),(1205,1085494517078286505),(1206,1040432130981970062),(1207,132503232192687),(1208,2066251526631850164238),(1209,1630427866859126826),(1210,8633787858466026315806),(1211,118210050654367),(1212,8670811983992618975386),(1214,118761685950623),(1215,102816686727318),(1216,1058466322848104590),(1218,136353266909241),(1219,1053962173465280654),(1220,3383667),(1221,1053962723422486682),(1222,118208171557006),(1223,103366643867802),(1224,3959816224),(1225,522468138336845856),(1226,1080983769818849307),(1227,103915862761628),(1228,4464634533977927385120),(1229,3039543),(1230,1053962723153674399),(1231,86748065148955690476503062),(1232,102816753819802),(1234,571983612963129055019895357466),(1235,117570471175457090184601610),(1236,1040455773099507878),(1237,544986136473501727),(1238,131951999713313),(1239,66528171884636),(1240,247616118444883924500302872582),(1241,720663361888641039),(1242,13872496542212319518776),(1243,6862832853051513225232),(1244,1693419988129865753),(1245,1116979576859156510),(1246,11142315338119445266446),(1247,1058470170803519662),(1249,1053944579131490446),(1250,549957784193497929607120731413282958934050),(1251,16643465271),(1252,282280554095039643588458012712),(1253,1058470171944542378),(1254,9150639005139001606187),(1255,120960977428594),(1256,12214796342),(1257,990912328639144095),(1258,8375664084311025746090),(1259,819742001720664094),(1260,100954161428869262558674958),(1261,13208332681418425950255),(1263,837701420219359255),(1265,7707602883516714553753683089489954),(1266,846779544954421390),(1267,1058448728581857422),(1268,32947139672586426409041964),(1269,255045873673483133110347685898),(1270,120410617757855),(1271,120410953302203),(1272,1117012560395837527),(1273,837769590141607959),(1275,120960977617083),(1276,86871888076830),(1277,103915594293390),(1278,96218677321870),(1279,13355960682153647882282),(1280,18943588250979731433760804757630607382),(1281,842269349196808334),(1282,131955220422673),(1283,14942159963120948469775),(1284,136349911556124),(1285,12322888959833657188366),(1286,1116980129165148250),(1287,1058466323049865370),(1288,7416487435123968778406),(1289,131951059410991),(1290,131953073455153),(1291,1396207697464320022),(1292,1035946125889749142),(1293,2332724718724998253256490438705158),(1295,3449191),(1296,136354072313945),(1297,25577393817150391245302906748612852971103158616070),(1298,11437499272096421175334),(1299,118211594494102),(1300,120410617782426),(1301,1040455773166624934),(1302,413),(1303,13872496542762007986201),(1304,8560329705972183711912),(1305,19109680905700217568058613775313666079),(1308,7890565457472423925014783756255249),(1309,1085481322938507406),(1310,846820508149126327687409426454),(1311,66524144861216),(1312,842273746773524594),(1313,842273747041992818),(1314,247724370401951767),(1315,3959816221),(1316,837748700964577338),(1319,101167351980146),(1320,1017933926604423282),(1321,1058466322915647686),(1322,6715263390866586460175),(1323,100615380738099),(1324,409875398806208543),(1325,1288077324264357913),(1326,124257364795506),(1327,69823841746828046554751146),(1328,522468140215926816),(1329,2176940997723270815758),(1330,66528171720760),(1331,6174736416),(1332,6174670880),(1334,6107578442),(1335,117270269065076169429549090),(1336,127007620407462),(1337,842274297670320242),(1338,1711543786435682336),(1339,175925618802717),(1340,986391685037965471),(1341,14315123789751940145186),(1342,8670992143371883397274),(1343,120406858768467),(1344,134702725243050),(1345,13208386729564038815782),(1346,1288061931101593622),(1347,1040449725517127830),(1348,193520154116128),(1349,136351656149024),(1353,1080993118353596618),(1354,1085494518957400233),(1355,1085494518957334697),(1357,6775032974612055878588697816588305),(1358,409860003831472150),(1359,416),(1360,5905842205),(1361,32989308600346),(1362,12550840477),(1363,194071050813500),(1364,66528171753532),(1366,596757828733772546724802691217),(1367,136903627563122),(1368,87421510402081),(1369,120410952958111),(1370,427411269541433626037819477481425268195334),(1372,7707602883516972952303497768403010),(1373,424),(1374,163425616602537183590800769030),(1375,4237277715955412646778460564567175162835099682),(1376,788217906391629969),(1377,3514711),(1378,9150580471538992431218),(1379,118761685926043),(1380,66196141802109452939427862),(1381,109412029908202684592807978),(1382,120410080772283),(1383,1053959968669909081),(1385,9150553451042149302422),(1386,927827294809686048),(1387,1666430276203339874),(1388,16644489273),(1390,120402764980251),(1391,118208238706845),(1392,10552235715936553009183),(1393,118207567044691),(1394,131951865069656),(1395,544998783407841367),(1396,127008761258150),(1397,136355885252797),(1398,16644776141),(1399,1414180314733232159),(1400,175925887434777),(1401,3758489632),(1404,1085494518957662409),(1405,1058448728716075162),(1407,129207382008015),(1408,932346290217803935),(1409,136351656050720),(1411,86441406191725022686732313),(1412,52174531574135881641439197620817240110),(1413,127005875363897),(1414,208914994790459),(1415,72544035498893655778123818),(1416,124259512279154),(1417,8486322008206566809616),(1418,128657021952174),(1419,122407096840658888262115334),(1420,118761684885527),(1421,118209782366374),(1424,299615947582670725850384138312),(1425,1441184319908610073),(1426,1085496717980852429),(1428,1053945128820097138),(1429,14765744330),(1430,175925820325920),(1431,175925820260384),(1432,100616052662429),(1433,63779392733266),(1434,102816619479190),(1435,118210050842790),(1436,134704403030131),(1437,846779546565058674),(1438,100616455315570),(1439,1085496714558021798),(1440,846779546565034098),(1441,1121511768487010418),(1442,986391685037899935),(1443,70730646931632093518160014),(1445,1085481321395208337),(1446,932332544577454225),(1447,1080993118353580239),(1448,1044962122311327951),(1449,932333094467485729),(1451,120960977592525),(1453,1044962121573064870),(1455,52174511276858908223245567086349860904),(1457,1666395090622799925),(1458,127008090284239),(1459,10552217703737335218207),(1460,14905419600110645796898),(1461,1711434386572542012),(1463,13208413748962376736809),(1464,1080993118353195178),(1465,34458075464566542386429992),(1466,14631010397),(1467,63140763971218915807341201539184787522),(1468,1121520566325100658),(1469,120410080764018),(1470,1058460275534569670),(1471,70730683825120790760251596),(1472,103366643654770),(1473,102816485294234),(1474,1630397080533745738),(1475,544759813907237043329574289551),(1476,129207314800733),(1478,8782530966338077492384473463119886),(1479,1116991675178483832),(1480,1121523314097250473),(1481,1058449279075868826),(1484,1035927981598785678),(1486,124807925784691),(1487,1085463728604979342),(1488,1040455770481967273),(1490,8670987648019868508330),(1491,8670987648019868377263),(1492,8597218666330316988586),(1493,1121520564580032626),(1494,1040428282691272873),(1495,1040432681274695830),(1496,100615985512590),(1497,932345739924988058),(1498,8634112154473641828406),(1499,136350045773854),(1500,1058470170803527855),(1501,13355924648408021327914),(1502,102265050841121),(1503,1085496717980590253),(1504,9150602976892477169778),(1505,1053944579802652841),(1508,86865244250142),(1509,1294369),(1510,1441254696504721440),(1511,517972787932512298),(1513,13355929156955920621615),(1514,119857371389982),(1515,10604478497),(1516,66526561099856),(1517,129205234262191),(1518,1098993770350174322),(1519,10470162465),(1520,33),(1521,1017916332539568242),(1522,1080950781651574799),(1523,1116979574979878942),(1524,124806650757288),(1525,8597025012095827361942),(1526,1666398390298886194),(1527,1121511768352768114),(1528,1116992770998689846),(1529,1121499123700424818),(1532,8670987630975357657242),(1533,1040432130981847154),(1534,1080993118353236138),(1535,118209849516210),(1536,1040432681274720431),(1538,111833718681875605451677746),(1539,1115127104275570395223909618900013957127421958),(1540,487304289940056460222226387314046782455842),(1541,1035883993079472151),(1542,8486213872887242481687),(1543,9150620988537844391975),(1544,411077715929231053555777641852316439298054),(1546,124259243876466),(1547,136355885293753),(1548,123323642009937538569273382),(1550,1441184869798633497),(1551,113810125013025),(1552,126454441230369),(1553,129208119681138),(1554,59485386955573298366970991795922845730),(1555,247607957051781782249547227151),(1556,101167352111273),(1557,1414162721943052317),(1558,1116992773615460380),(1559,136354072559709),(1560,1080990366620311591),(1561,11806461172968749006865),(1563,842272098311438490),(1564,130307833036989),(1566,9150404802557564420126),(1567,1441182120080048145),(1568,208914994651196),(1570,1053962723153895598),(1571,131955220938833),(1572,50032946708506),(1573,12987624840459705253920),(1574,842269349196734606),(1575,10551893420373096783894),(1576,1414224295265525810),(1577,824254950418817166),(1579,96723215973965194959642656),(1580,119856431865872),(1581,16107405373),(1582,1080983759416959003),(1583,1080983767805583387),(1584,12987624833858474311712),(1585,409860004838113311),(1586,8375664083211111284851),(1587,127005942538409),(1588,4464634533977860276256),(1589,206716307021912),(1590,130872972157180921396854798),(1591,30789479956497),(1592,8043744286519219970071),(1593,27808651527870649867649046),(1594,1441283832623333408),(1595,30226576909058900492615714),(1596,8043618185727237677083),(1597,108816532386240517144068136),(1598,1693419987324821559),(1600,2028404384168011874736454016098319),(1601,1117005969499996217),(1602,10551893412126692392977),(1603,128657491050589),(1604,31738066224962816346284066),(1605,108203104088588605979025455),(1606,9150639005135377129515),(1607,7600896314764337471503),(1608,1080992565912002603),(1610,1966113),(1611,1058448728514576498),(1612,8523229028602338467990),(1613,131953476337832),(1614,1080990368231252039),(1615,136353266999374),(1616,136351924822074),(1617,15052993573043099418649),(1618,136349911810141),(1619,113260167405646),(1620,16107405405),(1622,126450683027543),(1623,1585317101915709472),(1624,8670987648569691291822),(1625,777501306705948902544131424303),(1626,10551803340134145040398),(1629,16107880537),(1630,353),(1631,4464526444836212375584),(1632,1116994968343756832),(1633,136355549724761),(1634,118210050850999),(1635,1040451924875927702),(1636,6107562013),(1637,131947234058263),(1638,120411020517559),(1639,12482723873),(1640,91282533105681783849156622),(1641,36574286102347181071794201),(1642,247614909260764835951595831302),(1643,32989040082969),(1644,1035946124346056878),(1645,66526561099808),(1646,116010759012502),(1648,981884780364947479),(1649,136354610241650),(1650,1085468127255675049),(1651,1058448729051619482),(1652,113260301500449),(1653,842260552030011537),(1654,8782530966338483356790589680271374),(1655,66526628208720),(1656,287),(1657,381),(1658,203417369329699),(1661,4464634540573118095392),(1662,10588822942266880737311),(1663,1589833896957722674),(1664,1053962723153895575),(1665,8671005645374336917646),(1666,1121496924475957398),(1667,1040455772025577647),(1668,136351924568121),(1669,517964540790104090),(1670,15827824379233628250182),(1672,9150638968851158327395),(1674,66524480462880),(1675,16106594359),(1676,1080966172868272179),(1677,11621840609843316252698),(1678,1116992771199787031),(1679,1414190210337841178),(1680,1116971880478548015),(1681,10552618521906490236959),(1682,123616354638624696366809105),(1684,12765664863547799822362),(1685,30789479899153),(1686,63228495937586),(1687,123617129618051872816644128),(1688,11843201539279130247199),(1689,11806974655902626807840),(1690,927789357228875799),(1692,391843406298734618),(1693,1085494515534741673),(1694,8634062633025789968498),(1695,544999332492271641),(1696,282280554353321082217820389410),(1698,6107562016),(1700,104576031409769848825667615),(1701,7018293144695921571928420030791706),(1702,960738189015586722443776229393),(1703,303),(1704,145657469730896578290034604044681839108122),(1705,15052993573043837698114),(1707,1585314902959194137),(1708,5368971293),(1709,463919145969901590),(1710,465522895143708307142464802077541291606022),(1711,1080990362124509283),(1715,12322780866295170981919),(1716,26297162157928485549760526),(1720,8080367507011749019670),(1721,72543629814637023757336598),(1722,31738066265495212992593954),(1725,409860003831472142),(1726,8523413693231168676015),(1727,6937156039043260865830071952465945),(1728,1540278906014588953),(1729,113811198836895),(1731,1540347076943732806),(1732,8043708259925788049435),(1734,17594266632206),(1736,1116992773749678110),(1737,136355549462585),(1738,1441218405171912736),(1739,1080977170870165519),(1740,12483526717),(1741,119860592615502),(1742,299611715641222196711626375185),(1743,12618036865563303231567),(1744,2957639),(1745,644071375254183978),(1746,103371643899028217363316815),(1747,193530153369688),(1748,1080959577744703520),(1749,123323420558928413895180320),(1750,136350045511710),(1751,36574286205931623916429337),(1753,927827290380279867),(1754,481918149437284378),(1755,9150310227519171952656),(1756,85770027606044),(1757,1630361895557537869),(1759,1441288228253958199),(1761,1277985),(1762,8634112156672665083962),(1763,66526292607008),(1765,1837534625711849512),(1766,1932087675817869326),(1767,14905446625006609326090),(1768,47834259308566),(1772,104576326557677776622018591),(1773,30225580672271335360290833),(1774,126454307012669),(1775,1080959577744670752),(1776,131951998803993),(1777,16107421729),(1778,10552618593931683414103),(1779,1932092624492707862),(1780,3357573164581626568726),(1781,129207314800791),(1782,100617059360889),(1783,102265050824736),(1784,2176968032515577339926),(1785,544986138554105888),(1786,60149335686491133622616095),(1787,1085494518957351078),(1789,544983388365463574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b40b68c811969 0x6ec1ef85ed0432 0x224444a865f1546 0x1ff43ce88490f6a) (w 0x174080859d0efe 0x31c06180a102ee 0x1a5c3b24177817a 0x1e7405088910bda)) (q (w 0x1f9c05e877f0186 0xdf43b2417782ee 0x28430489410fce 0x1e74063806f00d2) (w 0x5de06180bd02ee 0xbd4179816d16bd 0x1c0a0ddc6750bde 0x42c4cc41c9822a))) (q (q (w 0x111423188610512 0x37842d8437d890a 0xdf43c3898b0a5e 0x161c20e8313066e) (w 0x1ac3ce87650b06 0x28a4424884b012a 0xfec0bb847f090a 0x1ddc6b9433780ba)) (q (w 0x1f9c19b882f02ee 0x33cc2e64337992a 0x8cc2c182cf0b0e 0x11fc24287fd07f6) (w 0xcde1fd833702ee 0xcdc11a8a7d0b09 0xdf60bb83fb0906 0x9c45c8819d09d1)))) (q (q (q (w 0xc4c1958b430e06 0x28a423f8583083a 0x16141be84db1316 0x5dc19b823507f6) (w 0xdf42b08b8086fb 0x8d40bb858308fe 0x28a425283fb066e 0xcdc11a8583083a)) (q (w 0xcde1fd817708fe 0x228a1bec6e10a35 0x32ec1efc035073a 0x20bc3b28083112e) (w 0x32ec6d343fd8222 0x1af423f8485083b 0x118e0398177145a 0x11fa274c6f107b9))) (q (q (w 0x1ac2b0ca290fc2 0x190a2d8c07302ee 0x2cb4597832102ce 0x1ed408885910b86) (w 0x1ff4516866b1092 0x2aec3738535114a 0x60a190c33709a2 0x2ebc47b81590b72)) (q (w 0x118e2d884628307 0x225a2d8cc1d0ec9 0x345c35146098116 0xc4c2928cc28d2f) (w 0x20bc1ec83f10302 0xee4264418186d2 0x1bac55880548dd7 0x5dc1958a53079a))))) (q (q (q (q (w 0xb542f78c50879b 0x1dfc1c686f70a9a 0x133c45a83130af2 0xcdc3fe8cb1079a) (w 0xfc403683d9090a 0xb560bb84750d76 0x7c1c6c5c30a71 0x6cc09f814512a6)) (q (w 0x1bcc47189bd0af2 0x13341f689230dce 0x211c37d8abb153e 0xac16a88591922) (w 0x5dc1ec84750d76 0x26c19b87fd0436 0x283c26f815a879b 0x5dc24183af066e))) (q (q (w 0x14e611781c887db 0x144c09e89bd0ffa 0x26c01583af07da 0x248c26f88590906) (w 0xcdc0bb8a0f1576 0xe3c2b785cc87db 0x1ff4242849f1b32 0x2ba450a8032871f)) (q (w 0x244c1c7831301b6 0x2a7c136870d1246 0xfb46488a2d1576 0xd6423f8a290136) (w 0xcdc26f88590906 0xce0bb8a0f0a72 0x1e7416783210b99 0x32440c6809b1766)))) (q (q (q (w 0x28b4268870d04da 0x137c42c848510aa 0x1ff419b8177141e 0x5641d789c28643) (w 0xc84019838f9a0e 0x120c1ac847f0a72 0xcdc0bb8a0f09be 0xc8633b88ca8067)) (q (w 0xed443083b919dd 0xfb4190832b0a4a 0x1ff40bb847f090a 0xe32190c581105e) (w 0xf34266848106b2 0x1af4373832107b2 0x324437d8a2d1576 0x86c0bb885909be))) (q (q (w 0xc8604d83370ffa 0xf6416a84cf19fd 0xc8457f8a0f1962 0xcdc3fe821b02ee) (w 0xc86287885485ab 0xc821c6c4750d75 0xed4268813d06aa 0x194c18a857904d6)) (q (w 0x2a7c48f8dd10de6 0xfdc41783d90116 0x216403689590f3a 0xcdc0bb898109be) (w 0x21542688d2c8643 0xf6419087e70306 0x260426f885900da 0xda4189833702ee)))))) (q (q (q (q (q (w 0x434025432187e2 0xea40f7800d03ea 0x4f40c381950546 0xbf442a89c3179e) (w 0xe5c3da85390306 0x1b44ac879d03a6 0x5dc4c084df10b2 0xac1908359066e)) (q (w 0x330c265410d80ba 0x24dc1dc86bd0a0e 0x14941958181076a 0x61c5e7885501b6) (w 0x1f9c10d87fd058a 0xda41898321021a 0x19c1f883f706b2 0x1b44ac879d00e6))) (q (q (w 0x260426f8859071a 0x120419b81770056 0x4360bb802b071a 0x5dc1c683210901) (w 0x22fc28389208307 0x215406d81810d5e 0xb141ac8187179e 0x86c3fe848116ae)) (q (w 0x20bc039806707e2 0x1b44ac879d07ee 0x137c42c838d021a 0x60c19b81771302) (w 0x26b41e483b480cf 0x17b41d480e7062a 0x193c448813d0552 0x45417e88551386)))) (q (q (q (w 0x60c03387e71282 0xcdc4c0838d10b2 0x25643ce807307e2 0x19e086806d02ee) (w 0x26b43ce8ccb112d 0x5dc4ac83f7105e 0x19c028810d00da 0x1544c08b1480cf)) (q (w 0x36a2086c06702ee 0x43453c82c700ce 0x37d4529418180e6 0x60e1ec8b151302) (w 0x2a4a0cac04f12a1 0x2bfc0e08c9b18ca 0x263c106836f0a56 0x1b419b81770392))) (q (q (w 0x1f5c08041c980e6 0xf240ca879d0306 0x20bc1f8806d02ee 0x7243f3806707ee) (w 0x43455881808307 0x43603681770306 0x21520c0c1771561 0x19c04d82d5127a)) (q (w 0x5845f24183821a 0x656033809b0056 0x26c42c8d4f11c5 0xa7448186ea8393) (w 0x9d4284827b14a6 0x12143f3818104f2 0x2bfc0c1805509ba 0x284c0e489811962))))) (q (q (q (q (w 0x26c039806d02ee 0xcdc08687fd00ce 0x26f20c0c1950e86 0x4f406d81838056) (w 0xfc403682790dde 0x198206dc09b00e6 0x2aec49189bd184e 0x36c0c0419580ba)) (q (w 0x2aec49187fd10b2 0x15e206dc10d00ce 0x1f9c10d82d51abe 0x216454f86f301b6) (w 0x4343fe806707b2 0xb441c340db866e 0x121419588b50202 0x294c015804f09ba))) (q (q (w 0xdbc4c08cb115fe 0x6041e480db0a5e 0x5dc1f88067021a 0xce0198067866e) (w 0xcc3f3821b1051 0x283c19b809b1922 0x36e3fe817700ce 0x14c03e870f1385)) (q (w 0x5dc0338a0f12b2 0xcdc3fe821b01b6 0x204084892c81b7 0x1ff419b87650506) (w 0x1f9a06dc0db0f3a 0x378a019c0db0066 0x345c35180ff1b06 0x14e43f382bf058e)))) (q (q (q (w 0xcc0bb8067141e 0x118c38140db88c6 0x19c50780db0066 0x118c15f403382ee) (w 0x61c587406782ee 0x5dc378841b058a 0x36e0e98033103e 0x36c4178b070ec9)) (q (w 0x17b43ce811700fa 0x36e019881f1122 0x95c20f80d500f5 0x1f9a03ac9d300ea) (w 0x36c03a80930d2e 0x32540bb8067058e 0x26c57d898a80eb 0x1d60bb803300ea))) (q (q (w 0x2bec04d8d230f39 0x17b403a83f7105e 0x5dc019881f1122 0x14e42d887e680f7) (w 0x19c163879d00f6 0x1ee0bb8a2d0cd6 0x1d0c3b28cbb0239 0x374206dcceb01ab)) (q (w 0x4540ba8c9d0eee 0x20bc1ec833700b2 0x1d40b0803307ee 0x19c03d89270382) (w 0xce43db891a8203 0x10b424b81f70516 0x77c5788d570776 0x26c3b28cbb083a))))))) (q (q (q (q (q (q (w 0x36c3bf81010486 0x3dc015818701fe 0x248c03d8161124e 0x2aec33586bd1586) (w 0xfdc4178a2d1122 0x5dc03a83d900da 0x19c1638033103e 0x134442c406788c6)) (q (w 0x1e741fe881e80eb 0x155c1f8831280f7 0x30aa06dc67708fe 0x1ea080ca85122a) (w 0x25c274410d8066 0x5d61fb803302ee 0x2042db410d821a 0x4343f3879d0eca))) (q (q (w 0x43619b80670ffa 0x126c0fb83bd1235 0x10745238d57092e 0x26c35a87b70efe) (w 0x2c8c35e8033103e 0x19ac086896101fe 0x1d9403387fd145a 0x355a0c0c175105e)) (q (w 0x20bc0c08243188e 0x24c4b080ff02ea 0x1af4086803302ee 0x1a9a0bac765145a) (w 0x4744178181888a 0x1d0c623807d0eee 0x1a6440f81230b6e 0x217a0e0c7651122)))) (q (q (q (w 0x70455941c99426 0x1ddc089882f0efe 0x5d43f385b70506 0x5dc516866b0eca) (w 0xcdc03387fd0066 0x56459e4033821a 0x5d604a853a80cf 0x1e208dc2830235)) (q (w 0x2abc60b4079841a 0x1c5c52782330b06 0x295c32f417787f2 0x1dfc2ce80a70226) (w 0x706516866b0542 0x285404d802b18d9 0x18fc4ac80fd01fe 0x17440e080b51662))) (q (q (w 0x95e019883b0eca 0x1dfc089c2830225 0x95c3f38a2d0cd6 0x3fc0e4429d8eca) (w 0x256404d8b4d01ee 0x95c3f3829d016a 0x7d446a42578eca 0x1c6c08d82f70136)) (q (w 0x1dfc09e8b4d0e86 0x1d94141811304d2 0x28b4335806900fa 0x24c3f385d10ca2) (w 0x2bc389411b84ae 0xc5c18e880910f2 0x12a46c084c507b6 0x1d9442487b51976))))) (q (q (q (q (w 0x2b0c51686bd103e 0x46c41788910c32 0x2be56f80331076 0x30fc5918d250ecd) (w 0x3fc0918743072a 0x1ed4516866b015e 0xcc41d87651092 0x2be02e811b103e)) (q (w 0x35212bc0ff1661 0x1f9c08d881f0c7e 0x60445140d5815e 0x95c06a863f188e) (w 0x1f9c04988910d32 0x46c40f80b5015e 0x1d9404981c0815f 0x356019883b015e))) (q (q (w 0x1d94516866b0225 0x3543f380af0efe 0xb5c16d891a815f 0x335c22b845b0776) (w 0x23245728a690f6e 0x207c02c8ceb0efe 0x30407e80330eca 0x3fc068809b012a)) (q (w 0x35605787fd12ee 0x1d9406a804f0391 0x26c04a80c101fa 0x1ff44bb80ff01a2) (w 0xb0c0f140d5815e 0x17443518641058e 0x331459b827b027a 0xac06a87e7045e)))) (q (q (q (w 0x25dc07e809b01fe 0x1ff4060809501a2 0x325447240af815e 0x32ec06ac0331076) (w 0x51c20a40af815e 0x219443689208227 0x60645f8de48237 0xb1c1678b3b0ff9)) (q (w 0x265410d857e8383 0x317c44a41c98ffa 0xdb40e08c5a84af 0xcc41d8aaf10c2) (w 0x706057879d0222 0xa7643586bd1511 0x7044178cbb14b6 0xcc41d81110eca))) (q (q (w 0x20ea0e0c0af0f3a 0x32ec26342a38916 0x1a2c43586bd0546 0x1f9c01988a9105e) (w 0xa8e057879d0382 0x11c214ec29d01c9 0x18441f2896706f2 0x122c0728c73095a)) (q (w 0x1d94085845708b6 0x2124222843d00fa 0x108c057879d1076 0xa8e01982a307f2) (w 0x1d9408580810539 0x20ec0e087e70546 0x706057879d0066 0x177214ec05d0e61)))))) (q (q (q (q (q (w 0x17400142a380ba 0xb0e02e85e28007 0x12da168c05d0bc9 0x17418442d580ba) (w 0xb6e02e868085af 0x1a0a17ec05d1291 0x1742eb430980ba 0xc7602e85da862f)) (q (w 0x165a190c05d16ed 0x17458b433780ba 0xdb602e872086ab 0x235a1c3c05d1111) (w 0x1744f5438d80ba 0x8602e80208793 0x27a21e6c05d0da5 0x17446243db80ba))) (q (q (w 0xfb602e8c1087cb 0x1c1a1f8c05d0969 0x17450343fd80ba 0x107602e89a6882b) (w 0x1a4a082c05d0209 0x17455f441f80ba 0x115e02e8ab8885b 0x181222dc05d0e21)) (q (w 0x1745c6446380ba 0x125e02e8ca288eb 0x103224dc05d19d9 0x174442440d80ba) (w 0x12d602e8d50895b 0x5ba25bc05d180d 0x1741c1416f80ba 0x131602e8d528707)))) (q (q (q (w 0x6d2025c05d0095 0x1746d541b580ba 0x141e02e8dda89d3 0x203a287c05d1579) (w 0x17451c453980ba 0x155e02e8d9c8a9b 0x2ad22c0c05d18ed 0x174243459780ba)) (q (w 0x167602e8cd4890f 0x28022d8c05d1465 0x17451145b780ba 0x30c43e585d080bb) (w 0x20ea2ebc7e70136 0x111406a45db91ca 0x325c26d40d58dfe 0x177606a8069182a))) (q (q (w 0x1f42ee8d170bad 0xe5c07887e701aa 0x34fc2d988608baf 0x160c09e858716b6) (w 0x1964329821304d2 0xa0c5b28445123e 0x354036807d0eca 0x175c1cb80f10fce)) (q (w 0x226c1a986588b67 0x1f464a82a486a7 0x4f4068879d01aa 0x174406a807d04d2) (w 0x1f9c68b891f0ca6 0x212408f87648baf 0x1f4019883b0f6a 0x175c04d87e701aa))))) (q (q (q (q (w 0x225a08fc5b3103e 0x1d943ce8d970212 0x47c08a80990136 0x35606a807d0b66) (w 0x77a084c1fb1321 0x39c08fc2f5054e 0x17442f686750c82 0x24cc34542a79122)) (q (w 0x12744c945b38116 0x364465f87a08baf 0x1fec6ca885c8bbb 0x22c3f345e38fca) (w 0x35643b545e5912e 0x193e03e80e88c0b 0xef412381b31031 0x226c47f893f15e6))) (q (q (w 0x11fa123c1111b8e 0xc5c17e468187ea 0xe32349c9b50d07 0xd745dd85350362) (w 0xe364e1809a8363 0x14d654188a51575 0x379a34bc27b0d45 0x34fc32c88910ae2)) (q (w 0x26c2144c289010a 0x99a353c33906fe 0x1b4e14285ab0ae2 0x2e7a375c1ad16e5) (w 0x177a377c15900a2 0x21cc57982dd0522 0x1bde516866b119e 0xab237fc3170bbd)))) (q (q (q (w 0x2252383c2ab003a 0x72212fc65f04be 0x7263b282830102 0xd0c00284890819) (w 0x27c04e84c70996 0x5c32b86011202 0x42c3e482670afe 0x2ac02e42678102)) (q (w 0x1b0c26384cb000a 0x17b4480809f01ca 0x16040810b0c02 0x2ac244857111e1) (w 0x191c18b82d70442 0x103c03b85f70bf2 0x27c04e8347000e 0x116a003c23d0216))) (q (q (w 0x2c24483410d26 0x1b0c26384cb0156 0x180c43586c701ca 0x9a411e80070bfe) (w 0x1c1432b89b90b5a 0x42c0408267000a 0x4443c5400588ba 0x364453283f0800f)) (q (w 0x1a7434c8ac30f0a 0xc6c2268bd91122 0xabc4888d2880bb 0xb7c29c887280ef) (w 0x27e09e83a8813b 0x42e18d8dcd1121 0x40a11ec6510ba1 0x34643f34103812a)))))))) (q (q (q (q (q (q (q (w 0x6160c2809a84cf 0x2192157cc99175d 0x1d4a1a1c6d511e6 0xd1e4008ca119a6) (w 0x299a1f8c8190b51 0xdec534440d888a 0x224434c83bb0746 0xe8e31b82fc86f7)) (q (w 0x2da4207c6710135 0x14e64ec883a8913 0x26ba048c31d0121 0x59432145718916) (w 0x28fc47482c90596 0x11d42e8457f90ca 0x8b42cd85828bef 0x95412585828b37))) (q (q (w 0x6240c781048497 0x17442f782ad1546 0x63e18e8686820b 0x7c40f9817d037d) (w 0x9562228b6482fb 0xab66e180ff15bd 0x26a2fcc2cf1551 0x14404d46019696)) (q (w 0x195e2c48b0c8c07 0x26a343c5e70611 0xab45e546938416 0x48e0918ade855b) (w 0x29d41de8407066d 0x2394620842b1be6 0x3124167848b1a8a 0x28b43358a9f128e)))) (q (q (q (w 0x110421a8442866f 0x10d623c8374880f 0x101644a8b190809 0x11e6151868f06cd) (w 0x131421883390995 0x146a347c49907fa 0xea216dc2db0dbe 0x9b2361c00b001a)) (q (w 0x9aa36fc01d003e 0x22c43bc47058436 0x1c46102809a8e1f 0x26a0cec19d0135) (w 0x2e4404d47179406 0x1ebc2db88368e37 0x1cc61678cd68e43 0x1f8a38fc71f107d))) (q (q (w 0x1c963ec87dd0e4a 0x1db21efc3df112d 0x17143514743859e 0x1d9e1498a671136) (w 0x26a277c4ef0135 0xb9411544b98972 0x34cc3c542fb85f6 0x1e8424888228eef)) (q (w 0x10ba3bcc83f10ba 0x21fc32989310da6 0x24a42d88d0c8da7 0x205c3d586a68b63) (w 0x341ef8a671146 0x10bc44a8897002e 0x10c4353c8911586 0x26a218c8911586))))) (q (q (q (q (w 0x34025477f9a66 0xd3431b8486801b 0x228c56184af0672 0x299a025c89114ce) (w 0x1a7c17e434d890a 0xd2424a83bd02d2 0x299c4518931120a 0x2052243c91f1576)) (q (w 0x21449888e1147a 0x42a257c725123e 0x286c01e80e7003e 0x24141a483bd1b3e) (w 0x228c04488bf1262 0x174448f8abb14ce 0x26a01ec31b1ab6 0xb0c316410b9772))) (q (q (w 0x1c961748b088693 0xc5c09882cb1a99 0x1f1c07480890586 0x2a43638675117e) (w 0x1ccc1df86910996 0x1f643d287df0e9e 0x24c4369871e8d23 0x16b444e8a248e3f)) (q (w 0x22c382474f8a2a 0x1e1e1f788e48e0b 0x113454447c98fe6 0x131404482d08f97) (w 0x12c3f68c490faf 0x57e102815e8fc3 0x19ac4c887251659 0x81654f8913145a)))) (q (q (q (w 0x12463f284910fb9 0x203e095812903c5 0x1dda408c8bf01d1 0x253c6bd47779b2a) (w 0x18643ea8c790fc2 0x2a7c3798cf51122 0x22c3f6482b87c2 0x1bcc4138cf51056)) (q (w 0x20ae0a083e1153e 0xbd2423c68b1a95 0x5f45d7484d83ea 0x250c34887ea90db) (w 0x1a72348c1410faa 0x24843ac844d0d4e 0x22442f686910116 0xb3c61e469d8282))) (q (q (w 0x1e8453187468d4f 0x1d6449048799002 0x17b434e88cf0fd6 0x5042e886751122) (w 0x1a9e353878a8d3b 0x2a9c118469d8d3a 0xcb6045832c9103 0x1ee442b85b71045)) (q (w 0x24822dbc431089a 0x7dc0dd488599fa 0x644444c5d10377 0x233c53d489d9322) (w 0x7be0f7809a913f 0x21b2458cc6b109d 0x11c2436c159055e 0x37ba459ca690736)))))) (q (q (q (q (q (w 0x2e7c3ac48b784f6 0xac43648b98056 0x17b444a80e700fa 0x122c30648c59122) (w 0x231405688c99002 0x234e5858b2c9197 0x174433a88cb0fe6 0xfc616e83f09197)) (q (w 0x16244678af3114e 0x1e9c365880110ca 0x224448080ad18f2 0x28b437e85d10cea) (w 0x39c24588b291ab 0x2354459c8910bda 0x232c54f896709e2 0x235e2228a9a91ab))) (q (q (w 0x15fc1808c71077e 0x86c43281b3039a 0x1f741c18285114e 0x1ebc41a87f3107e) (w 0x17b427888cb11aa 0x19d444889010d32 0x28b437e85d10ca2 0x347c27b41cd83a6)) (q (w 0x11cc1ad865715ce 0x1ba41f080ad1a92 0xab40a08899000e 0x259c48984f1039a) (w 0x73606f8a9f128e 0x37cc35884550611 0x11d40fc848b11ca 0x1fd44008caf114e)))) (q (q (q (w 0x224448085ed11b6 0x73404d8047101e 0x2b9a180c5d10c82 0x22416886cf09a6) (w 0xf840758d4906be 0xab40a080070dd2 0x2a7c4b384f10602 0x203c44885ed01be)) (q (w 0x19040e6809b008e 0x33ec0a840eb8ba2 0x18a428d858b0592 0xc74370830914f6) (w 0x7e400782d1062e 0xd9c0088d668603 0xaa44e2867f0586 0x7dc18089bd03c6))) (q (q (w 0x191408f80a903f2 0x20fc453837b091e 0x3ac41a88990fe6 0x73404d8047101e) (w 0x1a6448086750c82 0x22442e886f30bda 0xe5c27880df153e 0x14ec035896481d7)) (q (w 0x341c574833109b2 0x73626c81590ce2 0x2b454485eb07dd 0x22cc07588911202) (w 0x1b221adca9f12ce 0x1fec11884ab1642 0x122c54487f51002 0xd6c45980ad195e))))) (q (q (q (q (w 0x240454f896701d6 0x1222075c1111122 0x9ec3ee835b87ca 0x21944d588a7119e) (w 0xb3c4808675127e 0x20fc44885d11322 0x1ebc41a88990fe6 0x2062075c0df01d6)) (q (w 0x29942d482dd08be 0x1d4c68486a315e6 0x162451686fd0f4e 0x26921afc8cf1002) (w 0xb3c36a4367812e 0x1f44d2445f8fd6 0x37a43e08aee88e7 0x122638086111226))) (q (q (w 0x12221a1c2cf0685 0x11ce05682cf08e6 0x6a2002c0050ea5 0x56433881ed039a) (w 0xa4c3b641a98416 0x122641f875b1442 0x1f8227bc02b0f7d 0x50441383e119ea)) (q (w 0x1f4015803b0d56 0x2a7c54e8d7b0de6 0x26a28dc0ad09e2 0x37c6c488c50b1e) (w 0x72c1f7453b81d6 0x2314056880111ca 0xf6a0e5ca2d0dfa 0xcfc1c084550372)))) (q (q (q (w 0x351447285711882 0x26c28d88010b12 0x3ac54f89470396 0x1e1a0dcc52f0a76) (w 0x5644628a2b015a 0x95612a81408397 0x20043e5848b14ce 0x24040e5809b0a36)) (q (w 0x137c29d80eb1122 0x36543ec41b98372 0x29920e5c7ef1046 0x35ea28dc8010d96) (w 0x111428d8a9d09ee 0x19d40e5882b16ca 0x3ac27881b90ba2 0x13de33a82f48373))) (q (q (w 0x11ce63184730135 0x11cc3ec886f0ead 0x37c3f78d89059e 0x1484441453b81d6) (w 0x8cc49283130656 0x14ea2bfc4d9164a 0x25022c5c1b9086e 0x564152807d0466)) (q (w 0x17ae1f78a888b1f 0x11ce239858b0f0d 0x1fd422283d70009 0x20043ea86cb0f4e) (w 0x2d945768b7e800b 0x2a1c03e8de88b17 0x162c1e383eb15b2 0x2d940028b65024a))))))) (q (q (q (q (q (q (w 0x16239853b0372 0x1adc63e81710bc1 0x194443f82dd05ee 0x1b040bf85950cea) (w 0x17ac2458c690d8e 0x20043d387f50282 0x11cc0dc87d50d96 0x49452c8140824b)) (q (w 0x4f40c14005800a 0x1222092c513076a 0x60e3f9817f859e 0x18dc34f83e70649) (w 0xf041e1849505fa 0x20d44f8826f0462 0x1b1c21b8141107e 0x1cf413d858f0d5e))) (q (q (w 0x60c27886ef0ce2 0x227404d41b9902a 0x60c2bf88390372 0x205441a825b059e) (w 0x3ae00287f301d6 0x2d44222813d0e9d 0x1a8a0c1cb651456 0xbf614281b9859e)) (q (w 0x1fcc41f80eb0fba 0x37c5e54005800a 0x18c5564005800a 0x18e1e780510416) (w 0x3ae24788c50135 0x72600281c90fcd 0x82e2228b6507dd 0xac4358b6710d9)))) (q (q (q (w 0x2b417b887d0cd6 0x11345b281408787 0x11cc41d43e7888a 0x22a20e4c1c9000a) (w 0x26a0e4c1c9000a 0x26540e0447390da 0x1312002c1c9000a 0x2b7431541c18bce)) (q (w 0x1cd40758039021e 0xe644886990fde 0x7261dd84990991 0x179c1ddc49709d1) (w 0x257229dc1c90516 0xa3c145815116d2 0x7242ce84e88517 0xa2c59686731202))) (q (q (w 0x9cc18e82c30c52 0xbca145c2cf00fe 0x162446782f707e2 0x1e9c278867104f6) (w 0x366424e8aa88b17 0xf944d7458f8ee2 0x7dc4678b690c3a 0x323c23a837b03f2)) (q (w 0x2004453858b0136 0x37c3fa87a70fde 0x1af42e886750a5e 0x29d22c5ca2d0dfa) (w 0xa542c88219180a 0x7e40fb8b2d0516 0x26c08b8047054e 0x3ac05080a911a6))))) (q (q (q (q (w 0x13c442787b91046 0x1c342e8867504b6 0x167654f86f3145a 0x2a8a314c67511a5) (w 0x227c4c8462b83ae 0x10440b87ab083e 0x278c5544637808e 0xb3c2c48645919e)) (q (w 0x203c08f81f903ee 0x174432086750c6e 0x264208fca2d0e1a 0x47c07382cf0c56) (w 0x162c2ce86290136 0x14bc00285d1117e 0x167626986a48b17 0x21ac4a3866b0c89))) (q (q (w 0x7fc2c0462b8c22 0x28fc49f810f08b2 0x20043d387f50a36 0x16a2087c6cb0faa) (w 0x160440c84c9110e 0x1916445845905b2 0x162c39a810f0fdd 0x19fe20e854c821f)) (q (w 0x9f433285df0bda 0x19960ff81fd0e4a 0x664319c2c30c65 0x199449688f5010e) (w 0x86c0fe88790152 0x1ee43f587470eb2 0x235a0ccc0df109e 0x224445188bf0d32)))) (q (q (q (w 0x266c0a746658ba2 0x1a7236ac62d138a 0x1a761df80df0cca 0x1a444a1828d0ed9) (w 0x18ac642807d12aa 0xe2c39981fd03fe 0x162c29780050f4a 0x1a462c4810f059e)) (q (w 0x4ac0d683e50da9 0x264c2718171068a 0xa1467d88f50eda 0xb3c2c486910436) (w 0x43c4c8819909e2 0x1f620ccc52f0b16 0x14bc0cc8817040a 0x1d1a0ccc10f0b16))) (q (q (w 0x1a4642787b90a0e 0x1ce208fc11f091d 0x47c40b87ab0a0e 0x14bc08781990d22) (w 0x66651f8800821f 0x1bf422c82d907e1 0x1e9c516851b0d46 0xfc640085890d96)) (q (w 0x13c40ccc7d50332 0x14bc10246918b16 0x77236ac7eb109e 0x20a413086410f1a) (w 0x1b5408b85d10d46 0x208c3f5821b059e 0x16720eec84f0f72 0xb5c22686cd0d42)))))) (q (q (q (q (q (w 0x229c24a833307ca 0x21fc4808b6b0392 0x19bc3398989128e 0x16243ef866b0cda) (w 0x6dc67985ca84c3 0x2cbc596816d0c86 0xb3c2c48261119e 0x119c27887df0f4a)) (q (w 0xb441fe42618a5e 0x4ac043845909c6 0x1db467d89930152 0x16241a188f5125a) (w 0x98410d8285059e 0x1a440ee852f023e 0x142c5810f00b6 0x116424c89b0821f))) (q (q (w 0x264c05480870bb2 0xd0c49689890eda 0x2084335821b059e 0x1eac0e587d91906) (w 0x1a440ee810f102e 0xa341ad410f8b16 0x299c1de847504f6 0x13c46e385d1048e)) (q (w 0x54400e81e283bb 0x26c64781dc84c3 0x1e9c3fa80df039a 0x1b2c12341cd9002) (w 0xe4c0a083ef039a 0x1e9c087800509e2 0x2c420e6c7fd1002 0x107c53742d789b2)))) (q (q (q (w 0x1904458880f048e 0x2240fc81f70dfa 0x123c1538a2d0ba2 0xd0e226804707be) (w 0xb5e08782d70009 0x1af41c381c90989 0xf7c51688950086 0x213c3dc835b912e)) (q (w 0x162c22683de8b17 0xe4c0a082d7065a 0x17540e6810f000a 0xf9419c8168839b) (w 0x125453d8b690d3e 0x26444d5828d1586 0xb3c6e3893f1252 0xe8c19242d7889a))) (q (q (w 0x8c41ec834106fe 0x240448385ad04de 0x161c2c9893710fe 0x24ac335866f0ce6) (w 0x113416784f1165a 0x141c98141130a 0x207c41187ef102e 0x2602087c10f039a)) (q (w 0x1d1c43a80a100aa 0x24d202ac09b01be 0x10843b4802b062a 0x1541e7824f0762) (w 0x8540a0836f0ce2 0x283a0e6c801059e 0x5644a08cdd00de 0x32d433b878284df))))) (q (q (q (q (w 0xec457f802b0656 0x9bc02a83cf049e 0x2cb4335886b05fe 0x200416781cd04f6) (w 0x19dc57f405586de 0x11341a68b2a839b 0x1541b782150282 0x14019810f000a)) (q (w 0x28468d845e80ab 0x22c0808783116a 0x1fac10a821b0282 0xdbc1e580551002) (w 0x2b82080c10f000a 0x22c3698ac90c26 0x82c3ea82150282 0x11343e8432586de))) (q (q (w 0x2cac24282cf0657 0x15419282150282 0x404087800506de 0x40604586d280ab) (w 0xe840a08cbd0461 0xdbc595836f090a 0x14087805510c2 0x156002810f08d2)) (q (w 0x43e26c8c2314a1 0x15606f8bcb00a9 0x32ca192c58f1001 0x9ec338809b1552) (w 0x37c2e886a30bde 0xcb624280551b32 0x30b40518aa908bd 0x36642e886a30bde)))) (q (q (q (w 0xc961968485064a 0x26f2196c2311001 0x8c4411885d008e 0x174435e8641065a) (w 0x23dc09e809b145a 0x2be42908ae90282 0xfbc28d432d89be 0x1fac045835a8673)) (q (w 0x72c118884f0f72 0xe4e516866b0d7a 0x2be419681410672 0x21da196c05509be) (w 0x19dc1968a2d0d7a 0xc962428005064a 0xc9400385f90dd1 0xd7a192c0df090a))) (q (q (w 0x13c440085d10cea 0xd7e0078090865b 0x1a6a1d0c43919b9 0x11f41ac83a70c52) (w 0x28418a88b90742 0xd9e1b38d0702b2 0x45c4de828b06bd 0x2a41b3809b008e)) (q (w 0x208c42e80eb059e 0x137c278884f0f72 0x108c2e8864104b6 0x2841d0847e8517) (w 0x137c4628d071bda 0x3c1a4815086bf 0x2a4471880f02ca 0x3ac0238117137a))))))))) (q (q (q (q (q (q (q (q (w 0x190412d84f1023e 0x3c44b411f8ba2 0x29ec31b841f032a 0xb3c4c888cf1546) (w 0x205c3d5881d0322 0x47e516866b023e 0xa2c08f835f0135 0xa2e02a8005064a)) (q (w 0x38c16a84c509d1 0x3ac1ad81c90152 0x1af442787b91046 0xd2644885ed145a) (w 0x47c04d83311a0d 0x137c14581410692 0xdca08fc055065a 0x154002811f0616))) (q (q (w 0x16c34e411f864a 0x5b413e818d0c86 0xb3c59686fb1052 0x20043f5821b0706) (w 0x178c0e5884f0f72 0x47c02a8a2d0cd6 0x1f541f88a3e8517 0xcb61df8664864b)) (q (w 0x1f7c3d282910c85 0x365459688cf05a6 0xc1c352435f8b12 0xc0435084e709c2) (w 0xdec00780a90006 0x45c4de848f101e 0x229c196835f008e 0x28b438686bd0cd6)))) (q (q (q (w 0x1744320891f0dea 0xa2c19289910846 0x119c27881cb0bc6 0x47c516866b000a) (w 0xefc1af430780aa 0x1c3433583431b8e 0xa2c19c8991145a 0xc1c0a081cb0bc6)) (q (w 0x13c408f8a2d0cd6 0xc044de411f80aa 0xdec054884910b2 0x45c45382a7101e) (w 0x1904278804701d6 0x207c51686bd0ba2 0x1f6c04d88610ffa 0xa2e08f805509be))) (q (q (w 0x189c20f848f029d 0xb2404381650bbe 0x21946f88a250596 0x1f9c6c98267147e) (w 0x19ac40f87b51092 0x1ff448f8653145a 0x13c408f828b10c2 0x53e0db83da823f)) (q (w 0x47e06f8bcb023d 0x229c184845509d1 0x35fc14a42678392 0x26c37d81f70432) (w 0x2cb413d816d0ce2 0x19ac56182cf1322 0x159c0a08a2d1122 0x2174400800504b6))))) (q (q (q (q (w 0x1f4663428b80aa 0x1fac515813d04d6 0xb2c0c682aa8593 0x2a40058281096e) (w 0x1c1434589210d6e 0x194c2f782c90282 0x247c2e8821b0bda 0x217414587eb1122)) (q (w 0x1442787b91002 0x542005c05509be 0x10420a83ed0c5a 0xa441a082da8517) (w 0x162453284950b4e 0x82c53388a306fe 0x28b437e84f10fea 0xa9c14588728557))) (q (q (w 0x172c1a0814e8517 0x16244c884950b4e 0x28b438686fd059e 0x361c23e414f86fe) (w 0x23141c783150142 0xb264488ac31a0e 0xa3414586670329 0x20a2145c1910522)) (q (w 0x2cb4145c28b025a 0x64418a80350112 0x53c164809b024a 0x8c445883b9090a) (w 0x19d4278844d1b8e 0x1bf435e85d10c82 0x2c155825b145a 0x137c08f85670282)))) (q (q (q (w 0x35d201ac00500aa 0x226c47f81b30b1a 0x1b2c4518a3f10ca 0x13c43d3820b0faa) (w 0xe2c1428182829f 0xd042d3418396ca 0x4042c482ab8666 0x13c46e38231089a)) (q (w 0x28b437e86bd123e 0x53c26f81830282 0x2c2e88675006a 0x702005c11f00aa) (w 0x13242e783810aaa 0x2a01ac7190d8e 0x11ea005c0df1796 0x208c3a38759077e))) (q (q (w 0x11c44486388203 0x4040d4809b139a 0x213c0a083f5059e 0x406411825b1002) (w 0x1ba408083491001 0x1402a800b01be 0x8cc2b6410190c2 0x47e3388bc307f6)) (q (w 0x154428186ed054d 0xecc5e983b10056 0x1d1c1ac86e5079e 0x2734283826d153e) (w 0x14267811f0136 0x217440087b9109e 0x404588886100aa 0x37c374800b000a)))))) (q (q (q (q (q (w 0x53e1678dbe8203 0x60e4008a2d0cd6 0x26aa080c1010fd6 0x4043b88d99093a) (w 0x119c48b8d3c8383 0x38c0ee809a854f 0xe407583df0352 0x704153814107de)) (q (w 0x1fd408080050016 0x1ff402a87ef0f4e 0x2f0c125829e8073 0x313a0d4c3f50ce2) (w 0x1f4c03e8445111e 0x19dc24f84a1144e 0x7061fa8227090a 0x3ac35180a31b71))) (q (q (w 0x28e01c81011b32 0x36cc4628db50135 0x37c051881d0482 0x131a051c03900aa) (w 0x1a0435e8485193e 0x26c0e080bd145a 0x1402a80a30352 0xb3c49f40a38016)) (q (w 0x6a6338827b01d7 0xd0c40b87ab05ad 0x119c27881a90136 0x50401c800b000a) (w 0x37c5e581010146 0x193411088e88073 0x194c321826702ca 0xcb416c81b31202)))) (q (q (q (w 0x28fc49f8929123e 0x1f543f787a70fea 0x5041f782468147 0x1e9c3f786cb0146) (w 0x2c01c810109e2 0xa1407540a383a6 0x21c07440eb802a 0xa441c384b482cb)) (q (w 0x2cb446783fd0f4a 0xef40458089059e 0x72c2f188b107be 0x371c516866b0dfa) (w 0x50422680390726 0x3ae07580550202 0x40400580050146 0x212c0a040a38072))) (q (q (w 0x123c29f807d0142 0x1fbc3ea86cb022e 0x14051809b01d6 0x44401c81010016) (w 0x11343b387528073 0x35c2051c5670282 0xb5a075c8950142 0x64414541a98f66)) (q (w 0x9ec338809b0352 0x1744320825b09e2 0x22c40758089165a 0x119c516866b0dfa) (w 0x50402a80a3089a 0x40401c80050ace 0x28e06f8bcb0016 0xa14543807d06a5))))) (q (q (q (q (w 0x2d9400a83f5088a 0x11342cc80ea802b 0x2c06f80150282 0x28c01c8101000a) (w 0x16242d340058222 0x264416781ba8017 0xe60f5809a802b 0x2394453845508ad)) (q (w 0x1fbc2c4848b1a8a 0x1af43fa88010fe6 0xcda051ca2d0e1a 0x20fc41180df815a) (w 0x406051836101d7 0x72c06f8d950fb9 0x19ac051810101d6 0x34ba051c005145a))) (q (q (w 0xd843ea86cb061e 0x1fe43f7858904ce 0x1af43fa87a71002 0x3ae0028a2d0dfa) (w 0x1f41ad83dd0281 0x40641187b9109e 0x84c2ba85911025 0x17bc48f86f504ea)) (q (w 0x256c2e541a98ba2 0x6ee409856f0367 0x2e3c414818719c9 0x6a40dd82370432) (w 0x13740e98bbf0202 0x17442f7870d0a5e 0x208c0e487b9109e 0x5b413d82cf0d7a)))) (q (q (q (w 0x2644516866b165a 0x29d453f84cc8203 0x14ec14a85910432 0x26c24781f70142) (w 0x2cb44c8816d0202 0x19ac42787b91046 0x96c516870d0d7a 0x1e3453d410186c2)) (q (w 0x81413e8829022e 0x1fac59689910436 0x28b4335884f0f72 0x1e94148895a8353) (w 0xb3c59688cf0b96 0x26442c48d950392 0x3ac08081cb0352 0x28b438686bd0cd6))) (q (q (w 0x28e002852f0146 0x20fc61780ad0855 0x9142428b2a81d7 0x3ac1b785470aa2) (w 0x115a075c801059e 0x3514472845508b2 0x406516870d0916 0x16a44d785190b01)) (q (w 0x1b2c2a8845910ca 0xd842a3851b0faa 0x162408087f306de 0x13743fa87a70ff2) (w 0x28b437e866b0a5e 0x6dc3d7861c8353 0x172c25382910932 0x264459688cf1356))))))) (q (q (q (q (q (q (w 0x1c343358589059e 0x154432b41b7945a 0x6a40db836f0a8e 0x1c3429784dd01d6) (w 0x28e0518005145a 0x1752075ccdb0911 0x155c1e240a38146 0x1bdc4d78a690aa6)) (q (w 0x191c33e83e504ce 0x6a6324864b0c9a 0x11541e68dbb14d1 0x146c2d482dd0b02) (w 0x96c142886516de 0xcec2ba81a9043a 0x287c37a86e5119e 0x2a7c33a89010dfa))) (q (q (w 0x16244488a2d123e 0x1fec3fc8dc50ba2 0x6a63fa87a71002 0x6de0c685550a6d) (w 0x179c0a080830d1d 0x84c10c8bff052a 0x1ee442785750b9a 0x1532041c25b04f6)) (q (w 0x190c25a841f00fe 0x20c2c882950bbe 0x1bd43dc884f03a6 0x20e12d816d123e) (w 0x2a410c83c90329 0x26c4e68db50df6 0x65642e87b9109e 0x264416780830d45)))) (q (q (q (w 0x177c33f86428107 0x1fac22f827d0152 0x6dc0ca81d30106 0x1c342f786e502da) (w 0x1a8c2f68ac31202 0x13442e88a9f1322 0x215c42e8891145a 0x6a4167884f0f72)) (q (w 0x6ca041c0050146 0x1c3424c828d0522 0x28b44c889ab0d46 0x6ce3d98195859e) (w 0x1f7c3d2833b0d0d 0xa441698bb50fc6 0x126424a8285051a 0x6cc37e870d143e))) (q (q (w 0x28b448f89ab0d46 0x20c1b08589059e 0x20e00280a30352 0x1f9a051c4950799) (w 0x4ea0d4c1410d16 0x8c20d9c20318a6 0x97c35141bb9712 0x5b437541c18fd6)) (q (w 0x2644551865f0d46 0xb3c05681c104b6 0x20c4278801107e 0x2b40028360815b) (w 0x365446487f28383 0x72e516866b18f2 0xa4c3d280190121 0xb3c5968d951546))))) (q (q (q (q (w 0x2254073800913e6 0x224433585ed0396 0x2b421181c1145a 0x24616e88728033) (w 0x1adc055814b08b5 0x1f54365868b0c2a 0x20c00287f90fe6 0x197c4e48aa28297)) (q (w 0x36541488c790fbe 0x52c1678991165a 0x17b432988cf0382 0x28b4448891f0cd6) (w 0x20c05680190282 0x239422284048033 0xd8440040ad8916 0x1bda0e0c0050297))) (q (q (w 0xec20a831716d2 0x72e516866b119e 0x11e20eecb6905e9 0x3cc1d38379003e) (w 0x7ae050843a81e7 0x38c079c08901e5 0x1a6441185b70636 0x80e42b87b91122)) (q (w 0x299c53483810989 0xac24282d5048a 0x80c1b789810902 0x2a405084670a5e) (w 0x1ee442788910bda 0x86626d8b108407 0x80e0f581410406 0x6b409884e70329)))) (q (q (q (w 0xb0c324821f1052 0x200c2db80890006 0x247c50f899102da 0x23bc16786a3051a) (w 0x6ec16786a304b6 0x1af405484670a5e 0x80c0a08219145a 0x13942e5400383d6)) (q (w 0x1400140a989ce 0xe0e080190106 0x8e40d680a90e39 0x197c551816d0e1a) (w 0xc4c88a2d0d46 0x20c12d81c1059e 0x32423188968007 0x1fbc03e87a7094a))) (q (q (w 0x28a426d84eb07d2 0xfd4108884b0d02 0x20c00c8467000a 0x16846a040198142) (w 0x1a8c32c865305ba 0x640a0808b123e 0x20043d387f50106 0x1b2c3ea80050ff2)) (q (w 0x1f544ef88950006 0xe001870b0006 0x1af42378ae31511 0x122c308886b12ce) (w 0x6601580e6800b 0x174c001c1110005 0x190440784748107 0x1ff406f881e8223)))))) (q (q (q (q (q (w 0x10c0b240df9076 0x37e04180de8087 0xca0b2c2970449 0xca06fc0df0106) (w 0x12f422b416d8ba6 0xf6262803c832b 0x1d920e0c2991851 0x2a2441d41eb8e62)) (q (w 0x8661dc88a28407 0x13c45b284610af9 0x1b1c0158810843f 0x121420b84c710ce) (w 0x2d94222861f0d02 0x8961fa8a8700fa 0x89e27184e109f9 0x15e42ba840307c5))) (q (q (w 0xf616a803c8473 0x22c043818f0645 0x6b41618dce831f 0x38c31e893d003a) (w 0x13744df4241810e 0x283c4c0805107f6 0xc742f9405186de 0x11141a640498092)) (q (w 0x1fcc10588e4848f 0x299c11882548417 0x32b212ac8911202 0x1624080425f8c7a) (w 0xa362f587f28517 0xa464118d9b0461 0x9b2149cca10a21 0xe6418d86cd09aa)))) (q (q (q (w 0x1134118848707ca 0x224448088a71b8e 0xa9e49c88a2852b 0xb262228b6510e1) (w 0x114210fc68d043d 0x1dd2165cad5100e 0x1d243958a09023a 0x12a46d28756823b)) (q (w 0x47424e8c6085a7 0xb261648420823b 0x342a144c4530511 0x54c04d42d58142) (w 0x67e0cf809a82a7 0x1620d1c1a30135 0x7b404d405983a6 0x7c60f8809a83db))) (q (q (w 0x26a104c2090135 0x56404d41f383e6 0x136026809a82b3 0x26a0f4c1e90135) (w 0x79c04d405380a6 0x5560aa809a83cf 0x26a103c2070135 0x152c04d41e583ca)) (q (w 0xb6e4fd809a85af 0x2c52180c9fd0135 0x74c518430783a6 0xc764b5809a861f) (w 0x26a192c9570135 0x74c0ad432d9732 0xcce0e9872282b7 0x26a19bcbad0135))))) (q (q (q (q (w 0x2efc04d4343974e 0xd36460809a8693 0x26a1a9c9590135 0x18404d435b9602) (w 0xd7e4b6809a80c3 0x26a1b3c94b0135 0x1e7c04d437391ee 0xdfe4ea809a86f3)) (q (w 0x26a1c0ca970135 0x314c04d43838f86 0xe3e626809a870f 0x32c21c9c1d319b1) (w 0x339404d439983a6 0xe8e673809a8743 0x26a115c22b0135 0x74c38143a78e76))) (q (q (w 0xf160e98b288763 0x26a1e6c8bb0135 0x2b0404d43db9752 0xfa65ed809a87bf) (w 0x26a1f6cb930135 0x2fe404d43f195f6 0x108e32d809a883f 0x26a215c8fb0135)) (q (w 0x45404d44399282 0x10ee0e98c44822b 0x26a228cd3b0135 0x300404d445393ce) (w 0x88e111809a88af 0x26a22dc96f0135 0x74c6ef445f9742 0x11a66be809a88c7)))) (q (q (q (w 0x26a23ccb9f0135 0x2fec04d447b992e 0x120633c809a88fb 0x26a243c9790135) (w 0x297c04d41ab8356 0x12562e0809a8913 0x26a083c1070135 0x90c04d4335866a)) (q (w 0x128659f809a8487 0x26a178c2f10135 0x57c04d41c7838e 0x12d6556809a82bf) (w 0x1122068c0d10135 0x12fc04d444983a6 0x12f62ac809a896f 0x26a152c2a50135))) (q (q (w 0xbe404d40d981b2 0xbee17d809a85f3 0x26a20dc1d30835 0x74c35a44bf9a06) (w 0x13162af809a83a7 0x26a264c80d0135 0x1c2404d406780ce 0x13ae3bb809a89cb)) (q (w 0x26a0bec17d0135 0x6cc04d42af855e 0x7060e0809a8367 0x26a137c26f0135) (w 0x18c04d411f823e 0x26e1e1809a80c7 0x11da1e1c2ad0281 0x34a40a0444f889e)))))))) (q (q (q (q (q (q (w 0x161c3ff842e88ef 0x1ab451780850426 0x28b437e8141159e 0x140e3b188911586) (w 0x1a9a288cdaf0e95 0x2f402845378006 0x14629b8bd70f2e 0x1445ea87e90e95)) (q (w 0xc3c582cf0f42 0x130426b856a80a3 0x226c201805d0772 0x31f42268d9f0a2a) (w 0x1bf456183c303ea 0x28b444886a30272 0xb3c3ce80510f1e 0x1e2c3d087991b22))) (q (q (w 0x2bc028c00304b6 0x61c0fa8422817b 0x108e05a83528807 0x7c409e826900fa) (w 0x1a8c0fa86511b32 0x14c1428a3f0ba2 0x48c14644d780a2 0xf3c35e8d99049e)) (q (w 0x1cd44db8a2d0d46 0x6e41cb800318de 0xa1405e805109ae 0x23fc09183ee817b) (w 0x34bc0ff85190e6a 0x1a8c35e8d9904ce 0x1fe43f78a3f145a 0x7fe14287a70fea)))) (q (q (q (w 0x7fa26bc1230e81 0x14602880bd05fa 0x2841548da301e9 0x1f404680bd820a) (w 0x19440a388e904d2 0xa1409c81f90ba2 0x1a145ec816881eb 0x20645b4833d0682)) (q (w 0x16540fb80f50f62 0x4e456184e30b26 0x224447f8a651136 0x3d61678285089a) (w 0xf7a028cbe100a1 0x3fc4128dc3016a 0x1460288182820b 0x93c1b785650a8d))) (q (q (w 0x7e405e418380a6 0x4e4132807d011a 0x2f62e8865104d2 0x7fe27384e10ae9) (w 0x81648f86f5040a 0x20920f5c1eb0ff9 0x86c10242a987be 0xf7e631883a840b)) (q (w 0xd92273cc9503d5 0x17c21b2ca6d0156 0x153c2a483590aa2 0x1442e984e68a33) (w 0x14de061898080a3 0x1d0a2a3c44d0095 0x96c3d089d7176e 0x15362268a648a97))))) (q (q (q (q (w 0x1e844eb854b0786 0x14402a878b04b6 0x1fcc57f87ee8a97 0x222c242848b077e) (w 0x48c39a8ca1068e 0xd1e12d86cb1002 0x2e43f784e51491 0x121424587f315fe)) (q (w 0x5041f78c691116 0x96c3658801068e 0x36642eb8770868f 0x20043658589068e) (w 0x14bc102434784b6 0x152c082854b068e 0xbb40ed849a820b 0x2ac4050865f0562))) (q (q (w 0x1f451281ff0252 0x247c32c86510dea 0x23aa094c21b0ba2 0x19d432885ef0986) (w 0x96c0cc41db859e 0xbf40ccc05109e2 0x664516866b029e 0x6661568338829f)) (q (w 0x816046814504d5 0xac61e182850a99 0x9f438381890dfd 0x4a416788290502) (w 0x7fc15887a10f72 0x19442f786f5040a 0x86c1e185d1123e 0x14402a825b0332)))) (q (q (q (w 0x1742082c14f020a 0x2e94450414f83b6 0x26a403680fd03d2 0x338c09d84b70816) (w 0xd241c081751846 0x15a20c4c5d509b2 0xa32087c10f07f6 0xa1435e86a3059e)) (q (w 0x1542bd8175145a 0x6660288105021e 0x1c3422584470859 0x23946a289910d46) (w 0x1ee442782cf145a 0x66441f8c2f1002 0x6240ba8141021e 0x14408280550af6))) (q (q (w 0x37c3ce405197c2 0x37e061835280ab 0x7aa082c3151ba1 0x1465f080510ba6) (w 0xc4a087c3f316f1 0xe0c087890905ae 0x2152087c4d90a4a 0xc4dd407580ea)) (q (w 0x76e02688248333 0x3ec03e8a170719 0x7ae07f805103b6 0x816046814504d1) (w 0x1bea146c0530719 0x4a6094821b05d6 0x230a10dc67b0a39 0x3022158c18b03ee)))))) (q (q (q (q (w 0x19ac1798af305b2 0xb5e48f8a1f145a 0x226a175c2811849 0x2194650860d0b8a) (w 0x19ac12d88010d96 0xbb627385d3145a 0x99416c81f90bc1 0x28b433582f315e6)) (q (w 0x36fa17ec5d10ca2 0x28b433582cf1b2a 0x139c2e982ed85da 0x91219ccccf0627) (w 0x190c02e85550982 0x5c444d85950b26 0x31f422688eb19d2 0x1e143ca806300b6))) (q (q (w 0x1e5c61086e91b22 0x1bf4335825b17ae 0x22bc1e180ff145a 0x1764e381ea80b7) (w 0x174432884e700b6 0xce4001831300a2 0x2400b831680b7 0x18f46da8a7b04d2)) (q (w 0xb3c12e80ed028e 0x30846c887850f2a 0x17442f7865104b6 0x51c05e40638322) (w 0x215a05ec3c301fe 0x97417780bd01ea 0x16c03182cf0152 0x28b438680030672)))) (q (q (w 0x14445783c301fe 0x16e27385d30626 0x6dc41484cf0811 0x161c2ca8643031a) (w 0x11340b88a650b56 0x28b437e812118fa 0x1a241e18a9f0dca 0x1e843cd87850f2a)) (q (w 0xc12d8ccf1b22 0xbb40288a2d0cd6 0xbb4328805c80c7 0x198202ec0630ba2) (w 0xa1c09f88ff02e2 0xc7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644522015),(2,10589399454698646536218),(3,102265185058849),(5,1693419988063158360),(6,23576673127328011293679626),(9,13423141001),(10,1072090532096612891804014297120),(12,1288108110657085466),(16,247603725368623709387250311174),(17,129207784546474),(23,1117019166056308890),(25,1966299),(26,588025710492294056348716452565725514842144),(28,792727002435403815),(30,3189163110394501643049403820638840879067545610),(33,10551893424771143294983),(36,23575307996199067077132294),(37,284757040333796326963105349664),(38,87420906364974),(40,15772106807),(41,113810124955694),(42,1080977172750123040),(44,113259362508847),(45,15436562487),(46,136351924543534),(48,62871780364720491245666350),(49,4464508412844644319273),(51,1040432129907769390),(58,1080992568865349731),(59,284754017687187867269845041178),(60,66497672402373436857565324),(61,131955758317726),(65,16174759967),(71,10256632915856673923083),(72,3221594144),(77,4685689732003153681373910077276191),(78,450378656582443034),(79,752164366870962246),(81,299613227610275066275869065250),(84,25502195772),(86,968323949811458074),(87,1966239),(101,1117010919316668566),(102,108816532174561988472799270),(103,53337423491610958769086355416348311567),(104,118210050646062),(106,131955825270898),(108,1058466321506164782),(109,1058466322378367130),(110,8117517755318208249996),(111,986402128519151662),(112,113652309244507546731610184),(114,1288047087694594070),(115,1288047087694594062),(116,1288047087694561294),(117,74961444141521928865677344),(118,1414162722278776874),(119,8670956116774760267930),(120,102816619053134),(121,3724368744993824620565539639631365104503808014),(128,4464634541675314372640),(129,127008291610783),(130,109407246106646),(131,1116995521522630702),(132,32438747398161),(133,1058470170803527726),(134,16107921566),(135,9187537021627274248238),(136,130869909538296972857040910),(137,93696215596118192817561625),(138,131953946189870),(139,355810211233259542),(140,10551947481160811274251),(141,36573216047057574356574222),(142,12987624833859280044064),(143,70730683829608445790535726),(145,118208171581585),(146,6125859696912937899834266526113839),(148,48059044562736062304477217),(152,14905419600110310195234),(155,16644513965),(156,4026990640),(157,12081004712),(160,1753174),(165,1117019163908825146),(166,1378133375638200343),(167,517946396499173423),(168,10847144912192706764806),(169,100616656707630),(170,127004935774254),(172,127005875298350),(173,1040455772025569327),(174,69823362131476081516896302),(175,8892366574258851520558),(176,120410684514446),(178,136903627563189),(179,1612345298024603689),(180,846853145309220565352855535686),(181,891425031574011810672575840326),(182,2040027),(183,3568508561317665567574710873074544053856681994),(186,1058472920454783090),(187,118209782210674),(189,8634116675671562698867),(190,833264898251276334),(191,9150566908506663247904),(192,15975961351602291589207),(193,72846451619429977467117614),(194,72846340961464289342849070),(196,9150643533476633919534),(199,193140409412957761349448032266),(202,940869492616817985692468125768),(203,10994520702001000833034),(204,1116994972773425267),(205,10994736881380184383498),(206,102815948431406),(207,129204227498030),(209,129205167022126),(210,1040418382992457758),(211,842273745968218226),(212,86447051503471744539418650),(213,9150643509287042613294),(216,7342497225312352008643822783381510),(217,8670793972341076508718),(218,3166841946426044148029137236295895989476368410),(220,3959881760),(221,106394143082204136831901728),(222,128452353101016640017219596),(223,98967926169768),(224,136901479964718),(225,119861063303371),(226,1277980),(227,351602779697796339931573125146),(228,193519348719648),(229,299611714386699475165250707462),(230,1058466322848481437),(231,8523364149783822516369),(232,8892389092256384262289),(233,927842139223859247),(237,87420771352609),(238,1000352269497775491762478137376),(242,97318256042030),(243,97318255845422),(244,94019452526638),(246,96768433111086),(247,96768432914478),(248,96768164479022),(249,93469629595694),(255,203417369485362),(256,747805852612901954708832616486),(257,1585399024860200992),(258,11437373169657520185351),(259,97318121644078),(260,132503030800430),(261,74961924193767593347596320),(262,103916131229846),(264,124259512541298),(266,8892389116448727556303),(268,14026473504),(269,297137347420929252496962289698),(270,1378133375436881971),(271,1121523315238363278),(272,1378164162030895155),(273,72844680538322124657705006),(274,69823546725036846611693599),(275,196819494412326),(277,6936818037214422122542),(278,12148170866),(280,1585333595462623264),(281,12282388594),(282,12550824050),(284,111838108831314865575084082),(286,311),(288,2150190451166623591223145204506647),(289,716157013214765102),(291,14832836640),(292,11031603344631304355874),(293,115461137539186),(294,103916131229862),(295,1058466322915647630),(297,8523287577596651708530),(298,1040445321496985632),(299,8855419025863406247958),(302,481917599413043247),(303,69516518540129705151250446),(304,50184320121860138040179832348880232454),(307,15054128497742993547296),(310,58830449360938),(311,71032915284523647956598830),(312,102815746965618),(313,15089589791725851959306),(319,123617129618052973334986786),(324,544998782669348889),(325,4464630038075687002144),(326,8634008573884658606126),(328,106394622693045901615284256),(329,9150566947543755210784),(330,2454453844713264616878167260741664),(333,16644513974),(334,32342455257719094366240774),(337,218255339896838),(338,130872344544542949781004310),(339,1116992768515162144),(340,720663361888829473),(341,511825889608658945858178486160667854905398),(342,1761313),(343,1040432131384459310),(344,11142315362309238022189),(346,846816880043695580120248672326),(349,517973337956999210),(353,222653386407942),(356,136353334214745),(357,7896134290842497769504),(360,224852409663494),(361,846820507706706211093414035511),(362,698121170335785047),(363,19940509272580542821514415495455195168),(365,103915459821614),(373,487304289940056460222410881779130421264418),(374,136351924543520),(376,571994192503022838055887429655),(380,1085494515131858990),(381,68613440102104832433602606),(382,18943527324513387903853903513211125792),(383,86446867058562757462065183),(384,93469830922286),(387,128657021952047),(388,1837523629186318408),(391,8560329705972183662639),(395,213857293385734),(398,1085494517078237230),(400,7707612789455434058513330266013768),(401,12027664488512367419398),(402,1062978718233223214),(403,136354609979506),(405,4464630030378232938528),(406,1035927981263011886),(409,8523413693780991590447),(410,9150517408498549981230),(411,1040428282355720238),(413,113652235457531251960594505),(417,8670987648019868377134),(420,1085496717980573742),(421,1544801198816288800),(422,1058448727910498350),(423,15089887040847741313058),(424,27808651527870649867649038),(425,932332544376094766),(426,14942272545964605792262),(427,1040455773166624969),(429,932346290217672750),(431,1040432130646196270),(432,15436537977),(433,12765628834200420605963),(434,17614299410440978100799818062121656347),(435,70730646931632093517832238),(438,19109802627393729415829663466943430688),(441,1044962122311065646),(443,12987453666284765151264),(444,8523364137141049483310),(445,43435876941838),(446,1837526379173314600),(447,8375664084310824402990),(448,1085494518957285422),(451,824251650273296430),(452,113813212414094),(453,119309226369078),(454,1053944578527313966),(455,842268247806033966),(456,1067469673812541582),(457,1035946124346056751),(458,3691380761),(460,8670987648569691291695),(464,1085468126920122414),(465,1058448729051447342),(466,270360),(467,1121523315976249390),(468,517972787932479526),(472,1053945129088532527),(477,123323420558923465891250201),(481,704545),(482,1053945127477592111),(483,132505379938511),(484,31133529438104465258635274),(485,1085494517682487497),(486,8892389088407757897774),(488,132505379938449),(490,117112015798416),(491,5906038813),(493,8597218666330316947502),(494,1035948325248549047),(495,8855418972538098941983),(497,1522266157846528083),(498,222657816272968),(499,127007485534297),(500,129205234262062),(501,118211795902578),(502,1058449279075696686),(504,1058448728715903022),(506,120410953375858),(508,14430134386),(509,14698569842),(510,224307083714632),(513,932332537328812075),(514,65289926773522866186215450),(515,968387732626915470),(518,14563377184),(519,127005942538286),(521,995415378846384278),(522,1823983689890258959),(525,8080642291466648109103),(526,14351814606019314769930),(527,8670987630975223283758),(528,16644751449),(529,932332544577421358),(530,113810125070481),(532,1080990919330308294),(533,932333094467485742),(535,1540279456911474710),(536,7600454922966447415318),(537,1540278906820018198),(538,1053958324973297819),(539,1040449725315604594),(540,1040432131183132718),(541,1053962723153895471),(548,71032915266509249379713071),(551,9150566908506461888537),(552,1085494515199189038),(553,1058448728581586990),(555,1040432681274720302),(557,132503232192558),(559,1040455770146414638),(561,1080943079164600352),(564,8523413693231168675886),(565,8154447287109207810198),(566,1558296054712647754),(567,1558296054712647706),(568,1558296054712582170),(569,1040432129304018990),(570,1072086298937728802744458010638),(571,12766110732555360362522),(572,1085458779393343534),(573,1058448727104962606),(574,1040432129639333934),(576,1080993118353317934),(579,8670811982342277775406),(580,69823841746828046554710062),(583,355810211233259546),(584,579421831557859770564293869599),(586,74961887160647514367918126),(587,1837523629521862681),(592,1085496714423746606),(593,66526627758105),(595,7785373756),(596,1540278906819895321),(597,1585333595462557769),(598,1022662088029581465168818470943),(599,569518312129322200471960215577),(600,9150566945341980737623),(601,12617998487),(602,596757828733772546724601143342),(604,1058448727105191982),(605,1085496717980688557),(606,72846451511323793389076526),(607,8671005645374336647214),(610,72846414752957380297039918),(611,193520221224992),(612,581897712522198550910600110126),(613,193519952724000),(614,63779392602162),(617,194620672491619),(618,194621209362531),(619,8486470635247989735440),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(626,716158662750642222),(627,16107651127),(628,15054128486197316149280),(629,6490952952744032903467831902076958),(630,131957301805228),(631,708172733762614003680923615263),(633,120960977617053),(635,238048294338592),(641,70730056198917588597014583),(642,1035946125620854898),(643,3689560502618242146321),(645,12987489691780497276944),(647,17531416866987304116371462),(648,391225626700386098492039684126),(651,100616052662414),(652,71032730596343301026758716),(653,9150422830153904881722),(655,1117014218052878486),(660,8892393607402762928297),(661,120409074098346),(662,13557268573),(666,517972787999858726),(667,1058466322848145550),(668,100954161428939081547038734),(669,7139655792371633129678117485674521),(671,282276625233717865230715060255),(675,299616249887962148147464618016),(683,36573695756975784579039249),(685,522476936510504992),(686,128657222615129),(688,986406529988247702),(689,1053960524197716082),(691,1040451924875927735),(696,66528171884635),(699,120960977658043),(701,1058472916629209118),(703,8892389116447921987698),(705,134154512908402),(706,124258908258418),(715,52174227224088951577941800193437548550),(716,117659959279639),(717,136903292002418),(719,136903762043084),(728,284756435538831614969550995487),(729,26297162157928485549760538),(730,136355885293757),(734,75264229494205337832972438),(739,9150580471538589622386),(744,432),(748,1666398390298755122),(749,131956025786400),(750,614073271439926588268133744670),(754,8855256858343669751822),(755,15089887040847405711394),(756,12215115830),(758,3514655),(759,3547451),(762,128657693171867),(763,30224916589484681816432654),(765,522476934429868064),(766,3318039),(768,1085481321059459118),(769,113809185431598),(770,711654508400476190),(771,3318043),(772,391843406298734606),(773,3514653),(775,1035928531555762223),(778,11437373169657520111647),(779,109411771653782901061181479),(780,3514715),(781,14499591230488700059682),(782,32947139636544433371283490),(783,127008023109787),(784,11437526324480443850790),(785,3187043),(786,12617998506),(787,3186983),(789,47688508807582748435047504066340208672),(791,3186987),(793,164379270135814),(794,3350827),(797,100954161410918086504693774),(798,463901001343385614),(799,100615985537169),(800,3547439),(802,1349352992479039400816844978545012863190450208),(803,3186995),(806,3350835),(807,1288112508703596558),(808,3547447),(809,3449143),(810,8855495625550381531290),(812,30790016974870),(814,4464639043075850993704),(816,26391433527334),(817,113808983597131),(820,16375799922),(826,3547457),(833,30226244885683268952866822),(834,3318099),(837,10551929453568162258970),(838,136903627759817),(839,1010265470147019749198259290134),(841,132503030603822),(842,3383631),(843,12415631392),(844,3514703),(849,4026990624),(852,134153036587122),(853,1040449725315334286),(854,544983387359035417),(856,1842027227269890082),(857,136355885252793),(861,986402131404865678),(865,517972787932028935),(866,1441184320109936669),(868,481935743771099215),(872,8634058129426230091926),(875,4464634540573118103584),(876,12349530278),(879,58830448975883),(881,1116958681976791063),(882,3416427),(883,3481963),(888,8523382168583801094294),(890,3449203),(892,121510599155912),(895,30225064149929771279663110),(903,981870486714253360),(904,132503030833198),(905,190221619118106),(907,842268248410013742),(909,1121523314097201198),(911,1042420474522404676952757035030),(912,4665493985154719288114523450630166),(915,115459191160925),(923,1080983763242188829),(930,648584874647511056),(938,9150666024529219026975),(943,6899906535768945041562),(947,66526359322649),(953,6714970653592272502815),(956,614088989689704316686761353303),(958,1040449725315407986),(959,11806974655894640771104),(960,72544183234975834456121423),(971,10604380193),(977,103366643630194),(980,1080894149286420494),(982,120960977199218),(987,25841274978329),(989,130872971697813208642543630),(990,100616052662426),(991,1040449725315268631),(994,121508719763600),(995,1441218403963764753),(996,9150566962938931265568),(998,9150404765723522236441),(999,12214255649),(1000,4464630030378300047392),(1003,247614909666638241569882431498),(1008,156546838469044242619863246397053558013962),(1014,2332729671694228797331117286088726),(1016,963872582959571002),(1019,8523238036351483216022),(1026,126458199326809),(1028,247614305093061503704348508170),(1029,129205167038621),(1031,166029410197518),(1036,31738066224962816346259490),(1040,1117005965138223182),(1043,1666451723256750181),(1044,3959832618),(1048,15167873138),(1054,856725236946700783730016108570),(1057,1035926881885814886),(1059,470998320466051795553780915749505871372314),(1061,986406526230118514),(1062,175933739204640),(1064,8707921672962383143112),(1069,14161477815),(1071,30239791251481),(1073,1053962723153625202),(1074,1441218405239021600),(1076,916150590515426508145647042576),(1077,3383583),(1081,4026925088),(1085,70730204155700334916419614),(1087,3449209),(1088,4464598505180841345056),(1090,26296202859673312393682958),(1094,1085496717980950733),(1096,428),(1097,481935193209544730),(1098,17594266632214),(1099,17594266599438),(1101,66528238829624),(1105,5906235424),(1106,3481959),(1107,1585333594590093344),(1109,7600878300365559554063),(1110,1058466873409683663),(1111,15704342561),(1112,206724829847640),(1115,102266997800992),(1118,1035945575932575886),(1119,3547423),(1123,846779546565165170),(1126,981834202628743191),(1127,175929981050912),(1128,103366643671154),(1132,120960977617055),(1134,3357703786014794047517),(1135,66528171483165),(1137,11142315338119512449038),(1138,6107627552),(1139,968374535870169230),(1140,1396182408629731366),(1142,2028466291749516060052333485178886),(1143,113257818472505),(1148,522467590460112928),(1150,321),(1151,66527433523256),(1152,3514721),(1157,8080516178031825715357),(1158,3383643),(1164,12765628834200219279389),(1166,1040449725382910154),(1167,420),(1168,10551929453568162258958),(1169,3481903),(1171,986391134678106271),(1175,10588822941716789379103),(1176,3449175),(1182,463901001410535438),(1185,1117010367546597430),(1187,3416445),(1190,103916399558813),(1193,3652689537967054733318),(1199,842274846687944858),(1203,3416411),(1204,1058472920119394418),(1208,2066251526631850164238),(1209,1630427866859126826),(1210,8633787858466026315806),(1214,118761685950623),(1215,102816686727318),(1216,1058466322848104590),(1219,1053962173465280654),(1220,3383667),(1221,1053962723422486682),(1222,118208171557006),(1223,103366643867802),(1224,3959816224),(1225,522468138336845856),(1226,1080983769818849307),(1227,103915862761628),(1228,4464634533977927385120),(1230,1053962723153674399),(1231,86748065148955690476503062),(1232,102816753819802),(1236,1040455773099507878),(1237,544986136473501727),(1239,66528171884636),(1240,247616118444883924500302872582),(1241,720663361888641039),(1245,1116979576859156510),(1251,16643465271),(1253,1058470171944542378),(1255,120960977428594),(1256,12214796342),(1259,819742001720664094),(1261,13208332681418425950255),(1266,846779544954421390),(1270,120410617757855),(1271,120410953302203),(1272,1117012560395837527),(1275,120960977617083),(1276,86871888076830),(1279,13355960682153647882282),(1282,131955220422673),(1284,136349911556124),(1285,12322888959833657188366),(1286,1116980129165148250),(1287,1058466323049865370),(1288,7416487435123968778406),(1289,131951059410991),(1292,1035946125889749142),(1293,2332724718724998253256490438705158),(1295,3449191),(1299,118211594494102),(1300,120410617782426),(1301,1040455773166624934),(1302,413),(1309,1085481322938507406),(1311,66524144861216),(1312,842273746773524594),(1313,842273747041992818),(1314,247724370401951767),(1315,3959816221),(1319,101167351980146),(1322,6715263390866586460175),(1324,409875398806208543),(1326,124257364795506),(1328,522468140215926816),(1330,66528171720760),(1331,6174736416),(1332,6174670880),(1334,6107578442),(1336,127007620407462),(1337,842274297670320242),(1338,1711543786435682336),(1339,175925618802717),(1340,986391685037965471),(1341,14315123789751940145186),(1344,134702725243050),(1345,13208386729564038815782),(1347,1040449725517127830),(1348,193520154116128),(1349,136351656149024),(1354,1085494518957400233),(1359,416),(1360,5905842205),(1361,32989308600346),(1362,12550840477),(1364,66528171753532),(1367,136903627563122),(1373,424),(1377,3514711),(1378,9150580471538992431218),(1379,118761685926043),(1381,109412029908202684592807978),(1382,120410080772283),(1385,9150553451042149302422),(1387,1666430276203339874),(1388,16644489273),(1397,136355885252797),(1401,3758489632),(1407,129207382008015),(1409,136351656050720),(1416,124259512279154),(1417,8486322008206566809616),(1421,118209782366374),(1424,299615947582670725850384138312),(1430,175925820325920),(1432,100616052662429),(1433,63779392733266),(1434,102816619479190),(1435,118210050842790),(1436,134704403030131),(1438,100616455315570),(1440,846779546565034098),(1442,986391685037899935),(1443,70730646931632093518160014),(1446,932332544577454225),(1447,1080993118353580239),(1448,1044962122311327951),(1449,932333094467485729),(1453,1044962121573064870),(1457,1666395090622799925),(1458,127008090284239),(1460,14905419600110645796898),(1461,1711434386572542012),(1463,13208413748962376736809),(1464,1080993118353195178),(1466,14631010397),(1469,120410080764018),(1470,1058460275534569670),(1472,103366643654770),(1473,102816485294234),(1474,1630397080533745738),(1475,544759813907237043329574289551),(1476,129207314800733),(1479,1116991675178483832),(1486,124807925784691),(1493,1121520564580032626),(1496,100615985512590),(1498,8634112154473641828406),(1502,102265050841121),(1504,9150602976892477169778),(1508,86865244250142),(1509,1294369),(1510,1441254696504721440),(1511,517972787932512298),(1514,119857371389982),(1515,10604478497),(1516,66526561099856),(1518,1098993770350174322),(1519,10470162465),(1520,33),(1521,1017916332539568242),(1523,1116979574979878942),(1524,124806650757288),(1525,8597025012095827361942),(1526,1666398390298886194),(1527,1121511768352768114),(1528,1116992770998689846),(1529,1121499123700424818),(1534,1080993118353236138),(1541,1035883993079472151),(1542,8486213872887242481687),(1543,9150620988537844391975),(1546,124259243876466),(1548,123323642009937538569273382),(1551,113810125013025),(1559,136354072559709),(1560,1080990366620311591),(1561,11806461172968749006865),(1563,842272098311438490),(1564,130307833036989),(1566,9150404802557564420126),(1567,1441182120080048145),(1568,208914994651196),(1571,131955220938833),(1573,12987624840459705253920),(1575,10551893420373096783894),(1579,96723215973965194959642656),(1580,119856431865872),(1582,1080983759416959003),(1583,1080983767805583387),(1586,8375664083211111284851),(1587,127005942538409),(1588,4464634533977860276256),(1590,130872972157180921396854798),(1591,30789479956497),(1592,8043744286519219970071),(1594,1441283832623333408),(1597,108816532386240517144068136),(1598,1693419987324821559),(1601,1117005969499996217),(1602,10551893412126692392977),(1603,128657491050589),(1604,31738066224962816346284066),(1605,108203104088588605979025455),(1606,9150639005135377129515),(1613,131953476337832),(1615,136353266999374),(1618,136349911810141),(1619,113260167405646),(1620,16107405405),(1623,1585317101915709472),(1629,16107880537),(1632,1116994968343756832),(1634,118210050850999),(1636,6107562013),(1638,120411020517559),(1640,91282533105681783849156622),(1643,32989040082969),(1645,66526561099808),(1646,116010759012502),(1648,981884780364947479),(1655,66526628208720),(1656,287),(1664,1053962723153895575),(1666,1121496924475957398),(1669,517964540790104090),(1672,9150638968851158327395),(1674,66524480462880),(1675,16106594359),(1678,1116992771199787031),(1680,1116971880478548015),(1684,12765664863547799822362),(1685,30789479899153),(1687,123617129618051872816644128),(1688,11843201539279130247199),(1690,927789357228875799),(1692,391843406298734618),(1694,8634062633025789968498),(1696,282280554353321082217820389410),(1698,6107562016),(1708,5368971293),(1710,465522895143708307142464802077541291606022),(1715,12322780866295170981919),(1716,26297162157928485549760526),(1720,8080367507011749019670),(1725,409860003831472142),(1734,17594266632206),(1736,1116992773749678110),(1737,136355549462585),(1739,1080977170870165519),(1740,12483526717),(1741,119860592615502),(1744,2957639),(1750,136350045511710),(1754,481918149437284378),(1755,9150310227519171952656),(1757,1630361895557537869),(1761,1277985),(1763,66526292607008),(1765,1837534625711849512),(1768,47834259308566),(1772,104576326557677776622018591),(1774,126454307012669),(1777,16107421729),(1781,129207314800791),(1787,1085494518957351078),(1789,544983388365463574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2064342833d02d1 0xdf205ec1f716d2 0x26cc0f040f58d62 0xd0407a813f04d2) (w 0x2f409c85c519de 0x194432084670172 0x31f44488ac30ba2 0xa142d585930b2a)) (q (w 0x12205eca2d0dfa 0x2346dd8d5d1012 0x9a40f08193099e 0x58c09f8063061e) (w 0xd04644813901ea 0x164c05e87f317b2 0x146c2d585150b2a 0x2ef43f8812118fa))) (q (q (w 0x96c3d387f5000e 0x1bf4001805b09e2 0x17443288641145a 0x2a7c37288911586) (w 0x1741e182ad01fe 0xa141768051115e 0x1b7c1028596800f 0x179c367804989aa)) (q (w 0x7e46da80a9025a 0xb3c41480ed03ee 0x1c0c8814f04ba 0x1c3402d84f1050a) (w 0x17442f78651145a 0x144457805d0786 0x188c024400785da 0xbbc0fb81f91b6a)))) (q (q (q (w 0xb3c076812914f6 0x1e843dc8c8d04ba 0x22bc0038801109e 0x1944001805b09e2) (w 0xf0c02885d10bde 0x139c2e9805d05da 0x1e82024c7e7000f 0x1c3c4805186c2)) (q (w 0x1c2f4405b8006 0x18e049847280bb 0x4ec0cf8bfd03dd 0x35ec41d408d82ca) (w 0x137404640bd8056 0xd646ec883a811b 0x2f40468141117a 0x2a7c3ce89670ffa))) (q (q (w 0x175426e8b4f0382 0x6cc093408d8092 0x3ec211835b052e 0x14c02480ed8126) (w 0xeca046c5d5011a 0x11142cf83690432 0x3ee02485d5199a 0x3ec41d89950159)) (q (w 0x33341238b8681f7 0x1f405080bd07ee 0x3ec015889701ce 0x1243fe85d1117e) (w 0x486019883a81f7 0x186445e83591bb2 0x3ec0a087fd1122 0xac6bd812081f7))))) (q (q (q (q (w 0x3ee3ce87fd01f6 0x366443984031545 0x26447384230142 0x24c06f412980a6) (w 0x1ff4094836681bf 0x12407d80df011a 0xdbc0c085d0811b 0x2345578141117a)) (q (w 0x158c07dc0490baa 0x20ea094c049011a 0x1e743fe814114b2 0x3ec26d8b110252) (w 0x1ff207dc08d0092 0x3ec019879d017a 0x3b207dc05d017b 0x5dc1b340ed80a6))) (q (q (w 0x2f407d80df01da 0x103a046c5d5011a 0xd7c0f881bf052e 0x16f205ec1590382) (w 0x2d945158b5b012e 0x37ac13740ed82b2 0x25c404d88cc81f7 0x4ec0cf81ed03ea)) (q (w 0x3ec3ce802b02b2 0xa5c3fe80ed0282 0x70405e840f04f6 0x26e2ea808d0092) (w 0x137c28685b9081d 0x1240ac809b01db 0x17404dc5d5011a 0x23404d8053017a)))) (q (q (q (w 0xa942e8409b8baa 0x115c21c827b00fa 0x56404d879d0466 0x43c146808d0092) (w 0x23404d804902b2 0x76c28b40498baa 0x1f3c07f8bcb011b 0x12600380490137)) (q (w 0x145a04dc0070135 0x36b40dc40bd80a6 0x261a087c0030f16 0x14c0314129968e) (w 0x4e60c3851880c7 0x1c02480830f11 0xd84041c0070bd2 0x1242e980030f42))) (q (q (w 0x5a60c18048829f 0xa434983cf00c1 0x9e40098137024e 0x2f41ad806f016a) (w 0x24c203832906a6 0x4e403b401380a6 0x2dd41b0883f07c2 0xd4c05080b51b32)) (q (w 0x5a43e481410126 0xa604184dd029e 0xca4038831115a5 0x12401484070026) (w 0x53c049835300a6 0x2d445b40138106 0x37c09488e706b6 0x53c02980830026)))))) (q (q (q (q (q (w 0x4a2009c0490ba6 0x54c1e640298ac6 0xd6c0388b3d0496 0x186029809306a6) (w 0x12403080df0051 0x20c009814f00a6 0xa604180fb0027 0x36b41678bd51325)) (q (w 0xc3c581990052 0xa6009808300c6 0x103c167827b0dad 0x137c1b985150332) (w 0x1e8400980830052 0xe3402980030f16 0x20c00981590052 0x15ea014c0490ba6))) (q (q (w 0x2f9c544406180c2 0x2cb433989010f26 0x504207827b0f16 0xc030811f086e) (w 0x4c04180490052 0x5640018061051a 0x20c02480130052 0x4e04d80490ba6)) (q (w 0x29c66481b5098d 0xb3452386c5091a 0x19ac44889010c16 0x17402d4029945a) (w 0x1e0a030c14b0093 0x20fc05a80638052 0xd84017884f0f72 0x124030853700df)))) (q (q (q (w 0x7ec636407780b6 0xd8403787471bd6 0x18402485d10026 0x16c03b804f0056) (w 0x13c69088e280ef 0x119c5068bb10056 0x19041b0806f10ba 0x7ec0ef40838ba2)) (q (w 0x18204dcc8d0e8e 0x1dc024805b0106 0x24c60f40498026 0x1c02487cf00b6) (w 0x16e16787d08093 0x23943e88b890f25 0x1e2c2bd83e7059e 0x18600180490f42))) (q (q (w 0x2474092835912e5 0x2c203bc191065e 0x17f4303868f011e 0x7dc0fc8b690bce) (w 0x2a2455088cf1b6a 0x50416789910ece 0x190437283b900ee 0x228c56189010cd6)) (q (w 0x28b42e88a9f04aa 0x1e6c3ca87851122 0x1c009878b00c2 0xc3d0804907ce) (w 0x18605780039796 0x20e00385e90005 0x23e543827b10b5 0x3bc507850919b9))))) (q (q (q (q (w 0xdbc04983cb0186 0xc02480130732 0xa7c01380788163 0x2df42098127026e) (w 0x1c41e3815701ee 0x10440e78cdd10b6 0xcbc5b28099150e 0x9e05880030092)) (q (w 0x1f240a082cf01d5 0x18404180b1004e 0x30bc164836c80f3 0x50403c883f0f72) (w 0x13c41cb80b1004e 0x12404180610a5e 0x9c2bf8048804f 0x3342013c0610106))) (q (q (w 0x31b40fd87350ece 0x30c5d8802b009e 0xf9c2e886410126 0xc02480270026) (w 0x190404d40618106 0x2ec42e8802b009e 0x4c2338061141a 0x1860418003004e)) (q (w 0xf9c3fd8c8700b5 0x16e024802700c2 0x1dc0a0804b02fd 0x1b941dc88b10416) (w 0x2a7c45186410dfa 0xf9c02d85d1145a 0x1242788013072e 0xac5d8404b80c2)))) (q (q (q (w 0x190405a8b4d0136 0x20fc01485d10f06 0x12c400884f0f72 0xc013801300c2) (w 0x171c3d640298106 0x31bc62c404b87f6 0x2dd4527863f04f6 0x20c024801304aa)) (q (w 0x12603080290006 0x213c64680150ba1 0x4c00380491002 0x370a00ac029004e) (w 0x9e3e780ff1662 0xe0038003002a 0xcc00983df0f39 0x1fb2009cbcb0ffa))) (q (q (w 0x4a00ac7e101c6 0x4e05780030ba6 0x4a014c3f90b35 0x154001c0030ba6) (w 0xc1ee4013815e 0x1565e580128093 0x4c02a8007004d 0x9e1f28b688027)) (q (w 0x264446782cf16d6 0x174c5e5810e80ab 0x7dc29d405b8026 0xeea030c991165a) (w 0x2d427240778392 0x30c049824280f3 0x1bc660408380b6 0x17403c808316ea))))))) (q (q (q (q (q (q (w 0xefc153406f80b6 0xc00387d90e66 0x208c1df8db68107 0x35c403e80f706c2) (w 0x1af405c80c90996 0x50421082cb145a 0x12604180030092 0x20e00186bd1895)) (q (w 0x16c0378049145a 0x1c3445380548093 0x1fac516866b0d7a 0x1f543d287df0fb2) (w 0x18202ac003000e 0x1ee441187690f6e 0x24041b08801109e 0xc516866b1122))) (q (q (w 0xe82024c04900aa 0x11a45f484830a8a 0x40c06182af19ba 0x4c00184a10126) (w 0xa7a02ac15900b6 0x11a404c8379055e 0x154030c4df152a 0x12402d800300ba)) (q (w 0x29c0e340558026 0x1dbc22e82cd091a 0x1f543f587dd0ea2 0x13403c847902b2) (w 0x1be02d8013000e 0xf5453880cb0661 0x148c54a85410ad6 0x4ec22d83a1063a)))) (q (q (q (w 0x128404982af19ba 0x56402d80130006 0x154037805d00c2 0x4c024805b0006) (w 0x1c2f4805a80ab 0x40c2108aa080bb 0x174024863f038a 0x424399404980b6)) (q (w 0x472030c0070faa 0xc51686bd03a6 0x154024805b00c2 0xa4c46f81c48007) (w 0x16c001805d0c7e 0x1ee4031883e8093 0x18fc1498049109e 0x20c001805d00b6))) (q (q (w 0x1f3a001c003145a 0x3fc02d80071662 0xe0018dc3000f 0x1d5c3948a0b0ec1) (w 0x4c2e980028093 0xc025805c8007 0x18fc02d404b80b6 0x28b402e804b0106)) (q (w 0x1562108d708097 0x9ec02d8003149d 0x1740258d990d46 0xc6e180070007) (w 0xa84001c0130ba6 0xc1b78b7a800f 0x12e08a80028027 0xdbc08584dd0025))))) (q (q (q (q (w 0x11ec00140138006 0x1761638a8a80b7 0x12145e7823110b9 0x2b3403989f706b2) (w 0x1cc4c540618006 0xa031c003058a 0xb8c001406f8452 0x20e0d0800280f3)) (q (w 0xa04cc1a30005 0x31c001409b846a 0x2c605f8002814f 0xa05ac0c50005) (w 0x2dc00140b98572 0x2f60608002816f 0xa05dc0bb0005 0xb0400140bf857a))) (q (q (w 0x30e15f80028183 0x66a062c2c50005 0x1c11040c7800e 0x32e003821c8193) (w 0x2ca075c007032d 0x67400140b3800e 0x3ee159800281df 0xa084c2e50005)) (q (w 0x2904001410b856e 0x4565408002821f 0xa08ec3070005 0x27dc001411f864a) (w 0x49e1388002824b 0xa09bc6250005 0x2eac00141398caa 0x53e5a280028297)))) (q (q (q (w 0xa0a9cb350005 0x1aa400141698686 0x536003814c82ef 0xa0bfc34d0005) (w 0x268400141818e2e 0x6365e080028307 0xa0c8c75f0005 0x231c00141978966)) (q (w 0x66e53980028333 0x8020cecacd0005 0x2f74001419f800e 0x68e3fb80028343) (w 0xa0d9cbe30005 0x2a9400141b586fe 0x6e64e78002836f 0xa0dfc38f0005))) (q (q (w 0xe4c00141c783a2 0x7466628002839f 0xa0edc98f0005 0x2e0400141eb8746) (w 0x8165e680028403 0xa105c22b0005 0xec40014219986e 0x8861e28002843b)) (q (w 0xa114cb370005 0x25fc001422b9486 0x9161f48002846b 0xa123c3ed0005) (w 0x107c001424b87e2 0x976680800284ab 0xa137c90b0005 0x2534001427197e6)))))) (q (q (q (q (q (w 0xa365a08002850f 0xa149c43b0005 0x15dc001429f8efe 0x3c607880028543) (w 0xa152c4530005 0x257c00142238446 0xabe4f28002854f 0xa0d3c1a70005)) (q (w 0x29e400142b38976 0x94e1298002856f 0xa15ccc150005 0x319400142bd97d6) (w 0xb062958002857f 0xa162c0070a1d 0x121c00142cb8902 0xb3e52e8002859b))) (q (q (w 0xa0d5c1ab0005 0x122400142e3864e 0xbb624a800285cb 0xa177cb830005) (w 0xcd40014107820e 0xc3e4938002860f 0xa0afc15f0005 0x34400143138f46)) (q (w 0x5760ae800281a3 0xa06cc0d90005 0xbec001422f845e 0xc964f7800285f7) (w 0xa193c4bf0005 0x1c29f43298972 0xce62778002866b 0xa1a0c80b0005)))) (q (q (q (w 0x35400143438992 0x6c600381b081ab 0x902001c8d10005 0x1c6a04241800e) (w 0x1e00382fc868f 0x60417ec3010275 0xac01c418185de 0x22fc045892104d6)) (q (w 0x1dba01cc7e70ca2 0x9ae3d287df013a 0x1e72180c0a70189 0x174445f802b01ce) (w 0xd6e02e80c2869b 0xda65da8bf10ae5 0x7143c287950139 0x29c1ad436d8d16))) (q (q (w 0x1134030885686b7 0x12145168a670d7a 0x11ac0a08073024a 0x1cc0ce81251452) (w 0x3ec05c818700d6 0x215a030c09906b6 0x18404d40fb9a22 0x34c032406186b6)) (q (w 0xb32032c2e701ae 0x5e403283d1093e 0x116c09d812503da 0x91c177805700e6) (w 0x57c18080a70652 0x19600980610066 0x28a41ed83ab0989 0x116c09d82fd0906))))) (q (q (q (q (w 0x18c17780c500e6 0x18401980a702be 0x1a4c25a406180ca 0x5b45e5806080cb) (w 0x22fc1b6826a80c3 0xa9c0e840d78ba2 0xd8408341258452 0x35c20b6c5d303e2)) (q (w 0x50411a842100fa 0x3bc092816d054e 0x18401985d30582 0xa1c3018386824b) (w 0x76c0928bd70f2e 0x1e5c439412580c2 0xb1c09281f50d26 0x496019806103b6))) (q (q (w 0x76c163869710b5 0x2f2c06cc0d91316 0x1860538061024a 0x2fa092c2130185) (w 0x2b2c3ec40bf8136 0x207a0b6c7e30fba 0x216442a883b1596 0x8a651f878882f3)) (q (w 0xc546e883e11075 0x22c490802b130e 0x6a211ac5d1117e 0x5aa0d4c5d1117e) (w 0x10740c7816b8db6 0xc5c18a816a84d7 0x225c01586c3130e 0x3514472833f04d6)))) (q (q (q (w 0x21543f3807510b2 0x168c05587b51092 0xb2c55d88a5072e 0x20ec056883b09ba) (w 0x50411a87e682d7 0x1e7426e82cb02d6 0xcb20b5c5d500c2 0x8d645f80e70056)) (q (w 0xc9a135c0990ba2 0x1e72002c0050032 0x26409380a104d6 0xac094401982d6) (w 0x1f9c2e888bf1242 0x1e7426d82b90282 0x66030816b0032 0x207c42c80430361))) (q (q (w 0xb2c05680ab00ea 0x1b9c2e888bf09ba 0xe6c006416b9576 0x2484055846d0866) (w 0x50442383e10116 0x28140bc812b02d6 0x1b9c41d8d450916 0x1f9c45f8ac30c32)) (q (w 0xb2c2e888911576 0x354006c4dd0f3a 0xce20b5c0610032 0x5ac0bcc14119e2) (w 0xac194416b8fce 0x9ae07280e90142 0x1b2217ec7211029 0x10c657848b11da)))))))) (q (q (q (q (q (q (q (w 0x1ed4424881f10b2 0x10c400b844b05fa 0x504345808b1242 0x28b445f86bd01aa) (w 0x1e740b587e70ba2 0x2f2c0308019001a 0x16a424c80a2801b 0xb644a3887f0b92)) (q (w 0x17ec336866f05ba 0x20dc2c48285053e 0xca200bc7dd0f5e 0xf64050843f075e) (w 0x1f41ac846d08e2 0x50445f890d04d6 0x111422687190e1a 0x1624245855b0b92))) (q (q (w 0x15242a78551002e 0x5e04c830709ba 0x19ac4358ce104d5 0x663ee8285053e) (w 0x49c05080690009 0x8d436340058132 0x122c00281410462 0x5c09380a10032)) (q (w 0x1604c830700c2 0x1c646c8867509d5 0x15244dd85510b92 0x1e2404c830709ba) (w 0x11145638140802f 0x11bc544823107b2 0x19ac339890d1202 0x49c0508d9109d6)))) (q (q (q (w 0x1e243c98bd5002e 0x18404c8307000a 0x1e5a002c00d0ba6 0x26400680050c02) (w 0x5e26e8168800b 0x17441428675053d 0x1f42824019907e 0xa7c335886b04d6)) (q (w 0x28405640a3850a 0x5e400c80a30356 0x16941024019802e 0x174447281010cea) (w 0x643ef87eb0fba 0x13aa00cc0990a5e 0x1e243d08d9111fa 0x174c03080050032))) (q (q (w 0x2ec02d4019801a 0x1400b801917ae 0xff4534400580c2 0x1f1c2ab86b10676) (w 0x28fc43284d10b12 0x20d441b88390e7a 0x174433a883f0f5e 0x2aec4528a2d0dfa)) (q (w 0x1cc24583768033 0x28b435e80bb0186 0x19d443282c7032e 0xb7c0e240a38ba2) (w 0x19d443280a30203 0x19400c80a38ba2 0x198c136416b82be 0x3ec42e81871a8a))))) (q (q (q (q (w 0x640b58107060e 0x14006815f00ca 0x1f1c2f3401980c2 0x11541848675119e) (w 0xf042e8855508b2 0x1ccc2b888e51a8a 0x1f7c3f287eb0fba 0x57c03280190f4a)) (q (w 0x660308005001a 0x2dd415c82310281 0x19d443282c70402 0x5ae51686bd0ba2) (w 0x179c53683ff0611 0xc841d9855506b2 0xf0461f833f0772 0x21744728d4514ea))) (q (q (w 0x41c41f8c2f0e8e 0x1c340b5884f0f72 0x136c2e88a2d0cea 0x14006815f00ca) (w 0x1ac200cc01900c2 0x26ac18486750f8e 0xf042e8845908aa 0x1ccc472848b1a8a)) (q (w 0x1f7c3c487eb0fba 0x57c03280190f4a 0x174c0308005001a 0x57c0328797001a) (w 0x1ac200cc005001a 0x2194268826716de 0x1ebc41a88371072 0x19d43ee8815107e)))) (q (q (q (w 0x229451686bd0ba2 0x4640d8415f9576 0x208c42e80fb0086 0x1b9c2e888bf0146) (w 0x3aa051c15f1576 0x99c25381af0c6a 0x1f645f8816d0232 0x28c3ef87e50fd6)) (q (w 0x1af42e888bf02be 0x28e55d86e7145a 0x25d41338b6f1a5d 0x1e543cc87a10f1e) (w 0x1af405187890f0a 0x18455d88a5145a 0x23a2051c0050032 0x1ac432681430192))) (q (q (w 0x20dc4328267119e 0x205441f87af106a 0x1af42e886510cea 0xae40a040c9945a) (w 0x3ae26d88e5089a 0x1b241ff83bd0d05 0x35140218119195e 0x30bc411885d11ca)) (q (w 0x324075884f0f72 0x28b435e85d1117e 0x29b42268b208087 0xd7465788a711ca) (w 0x1f943f587dd0fb2 0x28b435e80430fbe 0x12ac6578b208087 0x1e3c43d8a670462)))))) (q (q (q (q (q (w 0x1e543d0879317aa 0x28b435e80a30086 0x174c002801900c2 0xc1a002cbcb001a) (w 0x2640b4800d86c2 0x66002806109ba 0x94435981c30979 0x1a403882750342)) (q (w 0x8ac0cc83970baa 0x26400c80f10466 0x27a00cc00500c2 0x261c0948b1b062a) (w 0x41c42b885d0172 0x640068361005e 0x16c2006c00500c2 0x2ec1764043889a))) (q (q (w 0x2b2c48c81870f06 0x215c41f882310ba 0x1b9c44886190f42 0x1403083611576) (w 0x136c167800d0032 0x1b62006c0050032 0x3bc0f4813b052e 0x174c02540198382)) (q (w 0x16002800d00c3 0x236407b80d30599 0x92c123807300d6 0x152006c0b504aa) (w 0x5041a9807d016a 0x15600280d1016a 0x41c1b4844d05a5 0xf640b089310dea)))) (q (q (q (w 0x50402a898b123e 0x1374068800d016a 0x10ac4ce4055800a 0x2d4006805501fe) (w 0xc9a006c00509ba 0x342a00bc01700a6 0x5c1b34055891a 0x27e00280d1001a)) (q (w 0x29b2051c28b10b9 0x57c1f080a306ba 0x28b435e81410522 0x5c48f86f5104e) (w 0x14006809f01a2 0x1f3c22783a4802f 0x3400b80d10282 0x2f402d400d800a))) (q (q (w 0xb8a00bc00d000a 0x3600b84db001a 0x36200bc0ff0551 0x3400280b501be) (w 0x27c05e802e813f 0x23204fc00d000a 0x14006809f01fe 0x15744ff8804801b)) (q (w 0x50455d8d710dce 0xcb403581870b0a 0x1f400984db01a2 0x1b402986bb06b2) (w 0x4e00280b506a6 0x137412a85d316e1 0x2d4006809900b6 0x12a4024405b800a))))) (q (q (q (q (w 0x584121802b0bd2 0x5044c5825d07b2 0x22445618699016a 0x4c02d800501a2) (w 0x12665d85da8027 0x14068800d0ba6 0x2f400280170026 0x1840064005800a)) (q (w 0x17943ce4005800a 0x4e02e80c0801b 0x1e82006c02b0019 0x29dc3b5405b8452) (w 0x1852030c7a113ae 0x2444a408d95b2 0x2644885ed01ce 0x2b1204fc84d03e1))) (q (q (w 0x27a051c1b907f6 0x5042e8800d0cea 0x3261688266813f 0x27e16380d5013d) (w 0xd5c19286f90541 0x14b42ee40d396ca 0xac08383af0236 0x34c206cc1f10a26)) (q (w 0x267a06fc865050a 0x248414088bf006a 0xbca01ac08b110a 0x6f438a40eb9a62) (w 0x4c42aa81fd0b9e 0xb0c07582810042 0x1d1c01a8031005a 0x213c3dc885d194a)))) (q (q (q (w 0x11341eb402181be 0x7a40108d910f42 0x61c0e280d9027a 0x4ec0db823700ca) (w 0x3bc04c84df0702 0x12743e84021858e 0xb63f5876f1286 0xc600281e51bed)) (q (w 0x4ec0db80210059 0x3bc04c84df0702 0xc4010c141058e 0x175404c84df01a6) (w 0x7a44c34031800a 0xd604c832f1456 0x16ca032cb750655 0x20fc3c183e1014a))) (q (q (w 0x79c4c3831500ca 0x2dd401680210bba 0x3bc1c0813b036e 0x137c01a8141058e) (w 0x1406180310132 0x27c438740218baa 0x4ec03780208063 0x3bc2ea80050702)) (q (w 0x3742010c09909be 0x22c6ac8897073a 0x37a06cc7a11046 0x7144d480d9027a) (w 0xb1c61e802d09be 0x137c1c0813b00f2 0xfdc0a080ef0132 0x1754002898b07b2))))))) (q (q (q (q (q (q (w 0x272010c0990042 0x213c3dc883f014a 0x7145ba8aa9013b 0x37e24887d881b3) (w 0x30f4010807901b1 0xe0409d80c3058e 0x142ea809909be 0x294449402181de)) (q (w 0x1f943ec87dd0ede 0x1bc09d40eb8f12 0x142ea84df0702 0x8604c802101de) (w 0x2f5c1c081b70275 0x26407784df0042 0x1772010c5d5000a 0xb40a081298236))) (q (q (w 0x14242218bd70e4e 0x4ec1a084a10692 0xac039806b058e 0xca4125824705de) (w 0x142ea84510356 0x1940a041438042 0x1dac249899280cb 0x57e6c887931376)) (q (w 0xb20b0c0210189 0x4240a084850252 0x4ec01580d308fe 0x60418382c700e6) (w 0x114403180c105de 0x3640af402d89be 0xbbc163813b0212 0xb601684510182)))) (q (q (q (w 0x1f7c3d280430281 0x175401681608087 0x2f2c0a18021000a 0x2d942da85828043) (w 0xd2c217402d87f2 0x160c1ec85990592 0x4ec17d825916ea 0x18e0a082e301de)) (q (w 0x35a43ee848b1101 0x1544575858307b2 0xeb4262856b0622 0x82418e802b062a) (w 0x13c403182f90a46 0xb40a082c70132 0xb2446e40638146 0x20fc17c82fb038a))) (q (q (w 0x13c403181070fd6 0x28c016814105c6 0x18c5ea85dc80c7 0xb1c01681410146) (w 0x1401083130136 0x264431802d8baa 0xfe42c140638042 0x17c0c240a384b2)) (q (w 0xc4461c829b0ad6 0x15c1fc858315d6 0x4ec17c85230412 0x3bc2ea80050146) (w 0x17e04c80210186 0x7140758d150139 0x30e42b5409d987a 0xcc41858a710147))))) (q (q (q (q (w 0x5542918209063a 0x17c04e80790276 0x1406182c700c6 0xb407780990baa) (w 0x49c010809b1796 0xb605380218042 0x1dba02fc0bb17ad 0x225404582f100aa)) (q (w 0x34a44f840558282 0x1844309871f12ce 0x1f72031c68b0116 0x2dd403187eb0086) (w 0x27e42ee40438282 0x50405d8b750086 0x840508005006a 0xd6016809909be))) (q (q (w 0x1c45ba840d0879 0xb401080690176 0x18e69c80de8087 0x18c6c88bd518d1) (w 0x10c0a087790b12 0x84050802d006a 0xd6010805f0132 0x1f744a182df11f1)) (q (w 0x1f9c69c879c8087 0x42c10040638282 0x119204ec0350042 0x5dc513843d0832) (w 0x84085806900e2 0x27406b40d3806a 0x8405080d30282 0x2741008bd6813b)))) (q (q (q (w 0xd6010810b006a 0x27603480710885 0x174433a8d930409 0x187c00240d3806a) (w 0x366163806481af 0x29c06b80bb048a 0x35e01a8021060e 0x7cc0f6869300ad)) (q (w 0x15e0b4809d173a 0xa941638065020d 0xb402b80bb048a 0x8401a80d301ae) (w 0xc45ba8d2880cb 0x1ae416384f68063 0x1940fa8031026e 0x28405d80570282))) (q (q (w 0x34c01080d7005a 0x36409b4031806a 0x187c05d8307014e 0x15e0108005006a) (w 0x3ac68a82c7026d 0x840f781070176 0xb402b8031006a 0x208c449878280cb)) (q (w 0x3ac51f885d107e 0xb403281f50176 0x84050803100ae 0xb402f8020805b) (w 0x8402f80d2805b 0x50408d80428063 0x160c2218c3d0b0e 0x1c40e282c70a12)))))) (q (q (q (q (q (w 0x41c418809b00d2 0x7bc05d81370056 0xb400280a703da 0x160a021c021006a) (w 0x4ec116811500e2 0xc422880430e22 0x8401a802d000a 0x19a2010c02100be)) (q (w 0x94c198830d15d6 0x43c14681830276 0x3bc07883970336 0xb60ac82331636) (w 0x65a018c04b0041 0x143409d82bd049a 0x26407784df152a 0x14010803102b2))) (q (q (w 0x115c0da8df6806b 0xd40f682230e22 0x14010803102b2 0xb9423e802c8063) (w 0xc4119840f031a 0x1012010c0050042 0x1cdc41d8445014a 0x317402a402d8f3a)) (q (w 0x4345ba879d005a 0x4ec03781b7038a 0x8404c84df074e 0x2f5a016c0ef000a) (w 0x137c1d3813b036e 0x8407780050132 0x340a0402d805a 0x60403580730de2)))) (q (q (q (w 0x360168005018a 0x1c6c09d81090181 0x13dc3574031865e 0x2ce42df8445056a) (w 0x7d408f84ed0622 0x149c19b8315075e 0xb1c14381b50e36 0xb2c19482470682)) (q (w 0xe601c85d0806b 0x137c22f82870181 0xc40a080350087 0x3401680050042) (w 0xd649783388063 0x1f741f080a506a1 0x4f401ac79d006a 0x2dd454381ed0282))) (q (q (w 0x1cc035802b132e 0xca412381c50426 0x3401680050496 0xcbc214404b8062) (w 0x15626f800516ca 0x1e7410989970071 0x1540a080c50182 0xbbc018804b005a)) (q (w 0xd0c09d4031805a 0xb400280430682 0x502018c031001a 0x4f45ce8443006a) (w 0xac4cb8b7503da 0x84c039806b038a 0xb2c1258329048e 0xd6018800d005a))))) (q (q (q (q (w 0xb6c0158c5f01cd 0x1e7444885ed0276 0x117c01880c10073 0xd4016800509be) (w 0x3601682ef001a 0x2dd468581a90f25 0x2ec053861f0282 0xb600680a1000a)) (q (w 0x1e4c3b584931079 0x5fc5ce809c8063 0x22442f680e70056 0x11dc63840358142) (w 0x2a7c44a803512ce 0x2dd416580a10f3a 0x284056883a806b 0x1864018868b0282))) (q (q (w 0x28407588910bda 0xb405380bb006a 0xc4a006cbcb001a 0x4ec0aa800d013e) (w 0x3162016c00501de 0x17b40458d9b190a 0x1e7444887e714d2 0xb40934031988e)) (q (w 0xcbc031402d801a 0x14010871b0142 0xc41038a10806b 0x16bc21e81410662) (w 0x1c40bb80a717de 0x1c6c05c810b00d2 0xd400281550042 0xb4077813b001a)))) (q (q (q (w 0xd617380be8063 0x4cc0538039026d 0xc401680bb006a 0x95a016cde3001a) (w 0xa41fd879d0b32 0x52c09a82fb0b36 0x9c40068021005a 0x2f2c0068021005a)) (q (w 0x265a006c0210ba6 0x3b412582470322 0x6411581c103da 0x56436c829702fa) (w 0xa600680050042 0xa40508bcb0699 0x8436c829702fa 0xa6002800d02b2))) (q (q (w 0x7b401487110275 0x1b6414b817d0032 0x8400681590382 0x6605e800d800a) (w 0x2f7a010c04d037d 0x32014c0c10212 0x3bc009402d815e 0x174c01480d102ba)) (q (w 0x57407780190042 0xb400680d1000a 0x29c405180028027 0xc7402983310616) (w 0x55417c85230412 0x62406880ef0276 0x3400280130ba6 0x2f40934021805a))))))))) (q (q (q (q (q (q (q (q (w 0x86009800d0042 0x8409a805d0415 0x5c01680130ba6 0x4e00680bd001a) (w 0xd7c0f5805302f5 0x3440ae80ef0032 0x140098159001a 0x14006801300ce)) (q (w 0x9946068658800b 0x1e72006c91f0ca6 0x5e00280138eaa 0x1e746188d930c29) (w 0x194c00b83c30f9e 0x39a00bc005123e 0x67a00cc8970482 0xd5409840218492))) (q (q (w 0x9f41324029906e 0xb740cf402d842e 0x10543188b6910e6 0x64020803b0546) (w 0x21243ce87b50a5e 0xb5a018cabb1246 0x1d442c82b105d6 0x194c0168031006b)) (q (w 0x247c2f68923114a 0x215461888911576 0x143da88490fce 0x5e6f180170b46) (w 0x22442f6880f0031 0x72a00ccabb1246 0x13fc28084e3025e 0x229403e8407062a)))) (q (q (q (w 0x10401581471576 0x14bc00c8ad904d2 0x1448f8653028e 0x29ec20e82688073) (w 0x205c3d5802d147e 0x11c48f86531906 0x2340a040438076 0x247c32980430072)) (q (w 0x142978019028e 0x254c5b480908073 0xed418a8501082a 0x1d1c0168163079e) (w 0x213c3dc8b8f1046 0x11c01d80370072 0x51c00c802b0082 0x1374159852f000a))) (q (q (w 0x194c55d88a5002e 0xd1407a4039923e 0x58c53285a90097 0x210c2c4828510ca) (w 0xe43d8884110ae 0xacc516866b0dfa 0x16aa01cc4dd002e 0x1bf443285a90096)) (q (w 0x23a2025c2850cd6 0x247c1638653024a 0x1e844eb81470d46 0xe600280390f32) (w 0x1f746b38a0f1905 0x13e41aa801f0b52 0x1e940a483c909ea 0x31a026c7eb0fbe))))) (q (q (q (q (w 0xf6402681e3003a 0x191c06584cd0aea 0x7dc5b48a7b0c5e 0x1e9429780e70222) (w 0x1a642f685d10fbe 0x248c51686fd1122 0x13648f86f51576 0x134029c0410395)) (q (w 0x2fc4516866b119e 0x1f7c3f187890fd6 0xe600280390f4a 0xb0c5b784e30261) (w 0x64c0c584d11916 0x203c31e8019010e 0x2aec4528923112e 0x247c32981470c42))) (q (q (w 0x64c1688c1880ab 0x24f431e808702e2 0x22940a384fd112e 0x138c2d440579576) (w 0x1bf414281cb00bf 0x1540208589145a 0x194c1428265025a 0x208a02ac147123e)) (q (w 0xc5401580471476 0x141c4ed80570e8e 0x213c3dc80fb10ba 0x15655d88a500aa) (w 0x162451f81f90095 0x1543d8884110ae 0x1bfa02bc005145a 0x9b436185550036)))) (q (q (q (w 0x9a200dc63d0576 0x6c14e80111b22 0x51c5b789db0c42 0x1e643d0879b12ea) (w 0x229402b87850f2a 0x1448f86531576 0x172c1c289b08037 0x15e162823b1552)) (q (w 0x15c0a480110751 0x17b444b80e70dbe 0x1bd42ba870d1122 0x2aec452833b123e) (w 0x2aa202bca2d0dfa 0xb14168823b07fa 0xcec02b80410076 0x1fac5f887e50aea))) (q (q (w 0x1f8c3c48369176a 0x1bd400d87a50fbe 0x2aec48f86fd114a 0x5c0028039145a) (w 0xee41e7850a8073 0xac4c08063876a 0x5c40c5821a80cb 0x372a033c93d0c7a)) (q (w 0x4419e817105a2 0x1a61d4853503c2 0x2f2c00b85d30071 0x17b40a38030802f) (w 0x5c11b88551122 0x63a018c7e7000a 0x212401a4039867a 0x51c00985a30f6a)))))) (q (q (q (q (q (w 0x2aec4528923046e 0x1401887e710aa 0x51c3304013802e 0x2aec49181de8063) (w 0x3944c08028806b 0x291401582dd1036 0x1dcc2f68145027e 0x2244330803510e6)) (q (w 0x1ec400b8237000a 0x8e2014c7991082 0x2484073826306aa 0x1a140a281d9112e) (w 0x247c37a88910bda 0x1bc20a81e280df 0x188c2698abb1246 0x140148b6914f6))) (q (q (w 0x1ec42978017046e 0x225a014c7991082 0x1d84040885f03ae 0xa63cc80050052) (w 0x1be00e8633018d 0x82046c5d30025 0x28fc14082dd109e 0xc40958af310e6)) (q (w 0x14bc55d8923028e 0x10c4114021800a 0x254c280831500ca 0x23401081f903ee) (w 0x104023803b006e 0x4c00b82370032 0x224448081470a5e 0x140148abb114a)))) (q (q (q (w 0x1965e48af28043 0x18447480790249 0x5c010808d0f42 0x194c516866b028e) (w 0x860028029123e 0x22ac14589810fb9 0x14bc11b804d0056 0x1fac00287890fbe)) (q (w 0x1f8c00b808d17e2 0x174c00d40218042 0xbba00dc0210026 0xf3c1d98359170a) (w 0x1b9c01588ab14aa 0xa63f287891576 0x1fac1b48bf100ad 0x247c37a80290ba6))) (q (q (w 0x1e243f187df0f4a 0x8400d87e5176a 0x2f2c00b80050026 0x5e60580e48027) (w 0x6e00980a11b19 0x377420a80cf03b9 0x93c41b80bb0ef6 0xac01b8741079e)) (q (w 0x1ec429782370036 0x14247881b1082 0x12a00dc0130142 0x21ac00b40218b12) (w 0x58c2e988570042 0x1ec4420801b1086 0x4c05084dd0566 0x1cfc0e58746802f))))) (q (q (q (q (w 0x1da200dc0370e5e 0x276c09784e10396 0x6c1e783b5062a 0x6401580090ba6) (w 0x20455d88a50a5e 0x2043ab8005112a 0x142478017112a 0x11c200bc0130142)) (q (w 0x661ac879317aa 0x4c050854f1396 0x641d9401b89ba 0xac39683cf049e) (w 0x61c018863d03f6 0x4c05080050036 0x174c03040198f32 0x8c2a783710162))) (q (q (w 0x1374009863d030e 0x186400c8a2d0cd6 0x5c00287991122 0x16c1618b688037) (w 0x6c01f80450ba6 0x194c01680190f1e 0x51c448891f0c32 0x5c3c287950f32)) (q (w 0xd643894017800a 0xac12783b30fba 0x17b430c83cf01ce 0x141c44887d90e66) (w 0x1e943ef8789091e 0x4c0508005002e 0xdac1c88850802f 0x1c421e859f08c2)))) (q (q (q (w 0x225403e87550d1a 0x1a2c0a080e70056 0x1405088910bda 0x28426e80e71b2e) (w 0x5c44885ed0026 0x1f9c00b879d000a 0x302c44a4017802e 0xe427e40198142)) (q (w 0x22943da807513b6 0x15200dc1471576 0x1400b80190ba6 0xec00c801b0026) (w 0x284247889501ce 0x5c44885ed0026 0x2dbc14e4019800a 0x1bd45b1863d00ce))) (q (q (w 0x51c1d4833d123e 0x6e55d88a51916 0x10d41ba84f30c09 0x9a2011c3b90bea) (w 0x19c00d89d70022 0x2d8c3ca87850ca6 0xea419e891f0dea 0x2aec4528c8b028e)) (q (w 0xe2401183b48037 0x75c0324023876e 0x8c3c7839f0a7a 0x25d4373801b0056) (w 0x1e6c1d483151576 0x4c00c8799028e 0x274200bc005002e 0x39c3ef87a50396))))))) (q (q (q (q (q (q (w 0x22fc00b87890012 0x1400980a10ba2 0x504355881e8013 0xac44a868b00fa) (w 0x4e2e888bf008e 0x208c02181d9147d 0x7641344017808e 0x6e19980048033)) (q (w 0x502011ca4503c1 0x194400c40298c12 0x271c2e88b030033 0x78c0d6806e805b) (w 0x17c010403183c2 0x8201bc2850b12 0x1e543c2805b03f2 0x1d2a010c7a1145a))) (q (q (w 0x365c3d440398512 0xa740f1403f800a 0xdc37188968087 0x1bf4278802303f2) (w 0x144078897145a 0x5c2e985d10c82 0x14004803f0ba6 0x82011c79d002f)) (q (w 0x2427880230ba6 0xc200bc017000a 0x133c1ec857904c6 0x1ed40a0801b150e) (w 0x1f4045808701ce 0x225c2f686410dea 0x1444885d1123e 0x6c01440218a5e)))) (q (q (q (w 0xb2010c02109be 0x2400b8005043e 0x1fb441d40238056 0x1ed44c080230282) (w 0x1400980a101c6 0x84015839709e2 0x412014c009002e 0xcc41d815b07c2)) (q (w 0x6c009814101c6 0x14010802909be 0x1da2009c009002e 0xccc2678b330b12) (w 0x5042e98a8707b2 0x225c03e80810116 0x2400b8013000a 0x243df80228037))) (q (q (w 0x12010c02b002e 0x50404585d3005a 0x4e009801b0042 0xc0c070401b8f3a) (w 0x5cc13f861d0dc2 0x17242d3823f05c2 0x251c43f87d11332 0x1dac35f86c1093a)) (q (w 0x1e840e6844d0376 0x174c1e587911376 0x5c278836f042a 0x4c00487950f0a) (w 0x2662010c01b0a5e 0x11144dd87a11b22 0x245b285d317aa 0x8400d8013002e))))) (q (q (q (q (w 0x26ec28887a08047 0x1e4c01187910ba6 0x86009801b0042 0x6c2e980390f41) (w 0x8426f83330f22 0x2400280170026 0x1dcc467834e8027 0x1e9413385d10cea)) (q (w 0x24043c487eb0fbe 0x1f9c3ec85d31122 0x1f9a00bc013000a 0xaac118401b8026) (w 0x1fac0a089431b8e 0x28b435e86fd17e2 0x5c5b2801b0ba6 0x2427880130716))) (q (q (w 0x14053841a8013 0x4e2009c00900f6 0x10f4041850900e2 0x34142dd813b0882) (w 0x25c0a981d102ca 0xa646334017845e 0x2400b85d48037 0x80c08c87d6802f)) (q (w 0x207c41d889706f6 0x1bd43da88271b2e 0x224448f85ed1202 0x1400980170282) (w 0x17443dd81168027 0x20c09d4017808e 0x9e4062818302ae 0x4c3ce402184ea)))) (q (q (q (w 0x8e35883ba8027 0x233c014c34f04cd 0x140e78008805b 0x7c01e40318026) (w 0x215431d837b01ce 0x21246cb881f105e 0x22442f686990f6a 0x1e740188013000a)) (q (w 0x13a424b87648027 0x9406e401f9092 0x121465484f3050e 0x8dc2c88c9b0b9a) (w 0x39c050801f0bce 0x2124179866b10d6 0x7dc509801b0f6a 0x72438c800503f2))) (q (q (w 0x72400f40258d8e 0x1644620883a803f 0x7c35885e7004a 0x1ed442486c70e32) (w 0x9600281f903ee 0x61c000815103c5 0x96c233826f0166 0x14e400883548063)) (q (w 0x1af434a80311076 0x29ec00f86070c4e 0x39c16c86b116d2 0x29dc1798c7501d2) (w 0x9433a8641117e 0x13c440f87b51092 0x9600281f90036 0x96012827b03a1)))))) (q (q (q (q (q (w 0xbdc358828f0ec9 0x7c256866b05ea 0x1401281110d8e 0x7e40f87b51092) (w 0x207c41782930f01 0x1b7c13983ba804b 0x225c24787651202 0x7c03a889106f6)) (q (w 0x207c3da8849000a 0x2404016401f90b2 0x174444885f70cea 0x207c012801f10c2) (w 0x2442487b51b2e 0x31b2009c013000a 0x2cca00fc8bf0c9e 0x4c3ce402580ae))) (q (q (w 0x14ec01186a28027 0x8e44889010392 0x7e429d86b105e5 0x1af4016c07703ee) (w 0x54402140318cd6 0xde0fc8a7b0c4e 0x33419e8da10645 0x1040ec83a91506)) (q (w 0x164456b403989a2 0x1a409e83c904f2 0x225c073807d0dbe 0x13440fb81f90072) (w 0x174432088910bda 0xe648f86f5143e 0x186c36c86dd18f5 0xb7416c827b02ce)))) (q (q (q (w 0x287c2d1887315e6 0x174c009403d923e 0x17641ec86f0807f 0x1da2010c0210426) (w 0x189c13040438062 0x7e45b48a7b0586 0x213c0214045901e 0x1744320880f145a)) (q (w 0x2a4013404d800a 0x32242d482e91552 0x1bf44488901114e 0x19d44678a2d0e1a) (w 0x15d2013c5890ba2 0x32c6b381e30a66 0xdc3238011001e 0x9c026401194f6))) (q (q (w 0x1744320880f09e2 0xfc0028017008e 0x31c0f140278012 0x18bc000800f009b) (w 0x1560fb8a7b008a 0x68c13b85090565 0x264c222827b0882 0x15e2c882d914c2)) (q (w 0x17e245849d0165 0x1bd444886990021 0x1744320880f123e 0x11540ca4011808e) (w 0xba42d5864508b2 0x184c315894710fe 0x14c07440618c22 0x1960fb81f900c2))))) (q (q (q (q (w 0x21fc033cc9f0b55 0x23bc41182f70cde 0x194037c8230b12 0x1eac40b84f1000a) (w 0x9c01f88230b12 0x19c41140658a5e 0x2dac0e38ca680cf 0x19c13d82e90346)) (q (w 0x844c486fd0e1a 0x7ec39c88230b12 0x1fc3ab4021800a 0x205402b8b6906aa) (w 0x34d40a080211b36 0x1f43d588170142 0x14c0734021800a 0x7dc0fc80610042))) (q (q (w 0x1eac40b84f1000a 0x1bc29788230b12 0x4c013803f00ca 0x14c44b40138012) (w 0x78c29889ae8043 0x4007857500be 0x1bd407180370196 0x191c5b48607123e)) (q (w 0x1054073400194f6 0x60108b690002 0x233c00080530bed 0x174433a8641117e) (w 0x96c0028013103a 0x16243d5881709e2 0x24013803f1046 0x11d44678054801f)))) (q (q (q (w 0x203c33a884110ae 0xc6c07940138c82 0x213c0218004804f 0x203c516884f08ea) (w 0x142e880470c82 0x100430e89ae8087 0x32c2ec83e3060a 0x2da453d86850c8e)) (q (w 0x203c23a81f703f2 0x15e33a88cf0c82 0x2a42d482e9002d 0x96c013805709c6) (w 0x1c3437e88910d32 0x203c48f86f5145a 0x123c2e88641008e 0x13200bc589022e))) (q (q (w 0x7dc53d83c90c5e 0x9e320880f08ea 0x7fc27d831f0589 0x46401384e309c2) (w 0x4c02188cf002e 0x11c08b848f101e 0x19d444885ed04b6 0x1bd450f85d10c82)) (q (w 0x4e2978005123e 0x15d421384f50b4d 0x15c0f180cb0bb2 0x29ec055801d0c8e) (w 0x17b40738475004e 0x28b437e86411122 0x19d4467891f0dea 0x14c00bc0210ba2)))))))) (q (q (q (q (q (w 0x205c3d588231042 0x96c29780131036 0x5343514013800a 0x164416c864b0aea) (w 0x1a40a483c90586 0x3ec23a86df03ee 0x1bd4427885d10ae 0x1904023880f123e)) (q (w 0x7608b848f0ba2 0x2104429801108e9 0x17443208047101e 0x13440124011822e) (w 0x1744320880f002e 0x52416240178b12 0x21140ff8a830dbe 0x4400b84e309c2))) (q (q (w 0x203c00e8589119e 0x190433a8047091e 0x247c37a8a1f0ba2 0x208c02980168023) (w 0x4440d88170f56 0x1401f800f0026 0x1a8a007c00904b6 0x1b6415d827b0b86)) (q (w 0x1b74066813d03aa 0x287c2d185910c36 0xf40fc81f7123e 0x1e543c280288023) (w 0x4c6d68af28027 0x17444808675119e 0x1e84002878f1122 0x2602007c00f007e)))) (q (q (q (w 0x9bc41d4013814e 0x326c2538ca90106 0x8dc2c882d914ea 0x39c00f884900aa) (w 0x17b4297825b112e 0x28b438686751122 0x5e2e886410f6a 0x560a080151075)) (q (w 0xac01d821f0026 0xe5c278801b002e 0x174c42480050f6a 0x23940e78cba8027) (w 0x4c26e8b4f1076 0x2400785d3000a 0x2d94044882e8027 0x239453a8445006e))) (q (q (w 0x174432086750916 0x28b442484f10e1a 0x7c42c8121112e 0x142e887b504b6) (w 0x87c0198014802f 0x212400b802b0076 0x13c41cb80050f6a 0x2400780130ba6)) (q (w 0x183c0088ad6802b 0x1f442c885500ea 0x1ed448f86f5112e 0x154c50d40179092) (w 0x2ccc1d482bb0632 0x440ec81d70072 0x216442a8075007a 0x212400b803b0082))))) (q (q (q (w 0x168c1cb80050f6a 0x2400780150ba6 0x8bc10e40138026 0x5e0538015800a) (w 0x6e02081cb1065 0x175200ec1cf0009 0x2a2441f401f8026 0x299403e808e804b)) (q (w 0x2d9422280050042 0x4b40978bec8053 0x22c401280290067 0x24045b28215088a) (w 0x1bd451686fd1122 0x29c1534029923e 0x8bc041827504f2 0xd9201cc2ff0582))) (q (q (w 0xf846858447067e 0x20fc617802514d2 0x17da01ec8911202 0x2240e580e7008a) (w 0x190444885ed0042 0xfe2e88675119e 0xe4413803d0066 0x17b437a80290282)) (q (w 0x96c0028891123e 0xa629784f1072e 0x111451686fd0015 0x1454012800b96ca) (w 0x2d942b38b51088a 0x2244480802909be 0x73 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1851468635027651111757138982961273769340389077253542379551),(1,12617769074),(2,46),(3,2312442299751138332531257260654624),(4,100066162270240),(5,8523364149781272092776),(6,8486213873437535256623),(7,113260301803552),(8,338951645916984971738961015037956802756640),(9,1121483176351629343),(10,15704973466),(11,15705268407),(12,130868286256344784326279183),(13,5030567450268746949930858886455311),(14,15436800183),(15,1080950779705294879),(16,36573695603845150777008150),(17,30226060274109751595630617),(18,12987624840453933432864),(19,71946615462322431854935268347443527690),(20,5030634339837465048898673421058079),(22,7140200492336590929236965915361305),(23,1117019166056308890),(24,1020092818431449978114901540889),(25,203417772253219),(26,26391433527310),(27,411078879733990671016301320377988903190534),(28,5030634338627948933473685540700191),(30,41210489731766358081135777357186203679),(31,2454424132036221805928472339808287),(36,131956026818592),(37,8356652373256607631698277924356128),(40,1117019163707293726),(44,113259362508847),(45,9150404802556759113758),(46,136352126910496),(49,871582633481252265058170568720),(65,15772000427),(72,3221594144),(83,1794203),(86,968323949811458074),(87,1966239),(90,14698143899),(91,10671595675),(94,1302683),(96,12617859226),(97,12617924762),(98,11946770586),(100,871546361352655673867836145670),(106,16107888754),(109,1058466322378367130),(115,1288047087694594062),(120,12281856078),(122,31738066351074601834184738),(128,1278013),(129,127008291610783),(137,93696215596118192817561625),(139,355810211233259542),(142,15705202735),(145,118208171581585),(157,12081004712),(160,1753174),(167,120409141100703),(169,12282282134),(173,1040455772025569327),(183,3568508561317665567574710873074544053856681994),(186,1058472920454783090),(203,1540247),(206,14698496188),(210,1040418382992457758),(211,100615649935474),(217,124257230577778),(219,1482909),(229,299611714386699475165250707462),(231,126458267099183),(233,927842139223859247),(237,12617965722),(262,103916131229846),(264,124259512541298),(266,8892389116448727556303),(268,98967993155738),(270,128654807089199),(272,128653196148783),(274,69823546725036846611693599),(275,196819494412326),(276,6715326478095076294686),(279,1499315),(280,1585333595462623264),(281,12282388594),(286,311),(288,262474420197709230964178378775),(303,69516518540129705151250446),(325,4464630038075687002144),(329,128657558978607),(330,2454453844713264616878167260741664),(336,14765744343),(339,101716369662106),(342,1761313),(343,103364764582030),(345,132506923581613),(347,120409141166239),(351,1022417732069671027),(352,14698340522),(361,846820507706706211093414035511),(362,698121170335785047),(369,16644849778),(383,86446867058562757462065183),(391,120408470012063),(410,34457595844717575797997599),(419,34458075482579291158675490),(432,15436537977),(433,12765628834200420605963),(453,119309226369078),(458,3691380761),(466,270360),(481,704545),(501,118211795902578),(506,120410953375858),(528,16644751449),(530,113810125070481),(548,71032915266509249379713071),(561,1080943079164600352),(583,355810211233259546),(593,66526627758105),(599,569518312129322200471960215577),(600,9150566945341980737623),(611,193520221224992),(619,8486470635247989735440),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(641,70730056198917588597014583),(655,1117014218052878486),(660,8892393607402762928297),(675,299616249887962148147464618016),(688,986406529988247702),(716,117659959279639),(744,432),(756,12215115830),(758,3514655),(763,30224916589484681816432654),(775,1035928531555762223),(779,109411771653782901061181479),(780,3514715),(800,3547439),(808,3547447),(812,30790016974870),(814,4464639043075850993704),(826,3547457),(849,4026990624),(854,544983387359035417),(872,8634058129426230091926),(882,3416427),(890,3449203),(930,648584874647511056),(953,6714970653592272502815),(958,1040449725315407986),(987,25841274978329),(990,100616052662426),(994,121508719763600),(998,9150404765723522236441),(999,12214255649),(1008,156546838469044242619863246397053558013962),(1014,2332729671694228797331117286088726),(1031,166029410197518),(1043,1666451723256750181),(1061,986406526230118514),(1069,14161477815),(1076,916150590515426508145647042576),(1081,4026925088),(1094,1085496717980950733),(1096,428),(1099,17594266599438),(1101,66528238829624),(1110,1058466873409683663),(1112,206724829847640),(1119,3547423),(1127,175929981050912),(1132,120960977617055),(1151,66527433523256),(1152,3514721),(1167,420),(1185,1117010367546597430),(1204,1058472920119394418),(1210,8633787858466026315806),(1214,118761685950623),(1216,1058466322848104590),(1222,118208171557006),(1228,4464634533977927385120),(1245,1116979576859156510),(1270,120410617757855),(1284,136349911556124),(1292,1035946125889749142),(1295,3449191),(1302,413),(1331,6174736416),(1338,1711543786435682336),(1339,175925618802717),(1347,1040449725517127830),(1354,1085494518957400233),(1359,416),(1377,3514711),(1388,16644489273),(1401,3758489632),(1407,129207382008015),(1417,8486322008206566809616),(1446,932332544577454225),(1448,1044962122311327951),(1449,932333094467485729),(1458,127008090284239),(1466,14631010397),(1509,1294369),(1514,119857371389982),(1520,33),(1543,9150620988537844391975),(1559,136354072559709),(1561,11806461172968749006865),(1566,9150404802557564420126),(1573,12987624840459705253920),(1575,10551893420373096783894),(1579,96723215973965194959642656),(1580,119856431865872),(1591,30789479956497),(1594,1441283832623333408),(1629,16107880537),(1643,32989040082969),(1645,66526561099808),(1648,981884780364947479),(1675,16106594359),(1678,1116992771199787031),(1685,30789479899153),(1694,8634062633025789968498),(1720,8080367507011749019670),(1750,136350045511710),(1761,1277985),(1774,126454307012669),(1781,129207314800791),(1789,544983388365463574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x22407180370bed 0x30bc3f687e114ea 0x1c342e886410cea 0xf841b187b9145a) (w 0x20cc41f88910c32 0x209c278800510ba 0x17da01bc91f0dea 0xfc416801b0002)) (q (w 0x233c32088910bda 0x209c2c485d10cea 0xdc48f86f50066 0x96c0028039002e) (w 0x2401484f1072e 0x6007801f0026 0x8bc00282ff0c1d 0x209c01e88328037))) (q (q (w 0x6c1b0891f0dea 0x14bc00e88910bda 0x3c1cb80130002 0x400e401b8012) (w 0xb54017401d8012 0xd844198c2f107e 0x400d801d002e 0x9d2000c0130012)) (q (w 0x29c6f58153054e 0x4e11782c10106 0x266200dc0010f39 0x8542228bd51b5a) (w 0x1e4a00ec7a116ca 0x743c88cdb0026 0x6c2e987a11376 0x4e00780090002)))) (q (q (q (w 0x4c3ce85d300a1 0x2a009c0090002 0x174c5a887a10a2a 0x400984df001e) (w 0x174c00d400b8036 0x5c2a387928037 0x2c3c8801b0f42 0x1e54007839709e2)) (q (w 0x2e00080130012 0x26ec3ca87850021 0x5c3c983e10ae6 0x247c37a81cf0f22) (w 0x1e6c005879912ea 0x1400480010026 0x83c2b540019796 0x2e02c80f88013))) (q (q (w 0xabc0c3802b0069 0x21cc163800f8182 0x4e68b8c748023 0x200bc0b71b85) (w 0x762e9801b815e 0x2dd45338a771411 0x240456c8c4b0246 0x7e2e886751122)) (q (w 0x105c4be40298206 0x7c150888d094a 0x7c08e8a18803f 0x48c01484dd012a) (w 0x7e04a80fd00b2 0x23641638073056d 0x299c33a848505e6 0x7c2108ad90ba2))))) (q (q (q (q (w 0x14000801d0036 0x7c21081410962 0x14000801d0036 0xb4c1ec88d8803f) (w 0x10842584029890a 0x83410c40338282 0x8bc0ed809303a6 0x7e00f8001000a)) (q (w 0x67402787c501ed 0x26046f5836f15fe 0xde02e8196806b 0x942b98c330e89) (w 0x11141c584cf07b2 0x2d94197815b150e 0x22444808095000a 0x247c37a85d10cea))) (q (q (w 0xe6000801b0ba6 0xba41098b1304c9 0xb1c00780c303f6 0x1744328867518ae) (w 0x1fac14587dc801f 0x174c01c800f0fbe 0x1404a80fd009e 0x6c00f80350a5e)) (q (w 0xa2c39e40398002 0x3f40fd804f0e8e 0x209c00e80370022 0xd401c891f0dea) (w 0x14bc00f8001000a 0x4027898c806f 0x47404a85608073 0x128a01ec0050002)))) (q (q (q (w 0x31bc3a3872918b2 0xe401e801d15b2 0xe600f8037000a 0xdc002806b0439) (w 0xfe0ad8004807b 0x174c01f800f0bd1 0x1408e89ed075e 0x13c01b84df0036)) (q (w 0x400f803d01fa 0x84c0fd8868801f 0x247c37a821d0022 0x3c00e80fd009e) (w 0x1401c8141007a 0x3e01b801f0002 0xba008c0930001 0x20c09d82bf152a))) (q (q (w 0x8bc01a820d018a 0x42e9801103b6 0x3c00f80150036 0x4ea007c001017a) (w 0x6dc1e985210012 0x27b4041854301b6 0x1ac036830f1b86 0x3dc00d80050016)) (q (w 0x26000800f01fe 0x174c00782ad0065 0x3fc3de80090036 0x14a2004c001001e) (w 0x27b406d854307a6 0x97c2574011841e 0xe940db813b0022 0x24c3e7806d1b86)))))) (q (q (q (q (q (w 0x2c03580c5030e 0x1400484dd0566 0x3e401583c30036 0x400780ff01ee) (w 0x6c2e980328013 0x3c15680090526 0x3c07f87bd000a 0x3c00080170002)) (q (w 0x5c07f8b528013 0x400780090017 0x426c82e28003 0x1f405081a68013) (w 0x3c40028c4f01ce 0x3c400280470002 0xa0c3ec400f8002 0x406a40118eae))) (q (q (w 0x1f7c0168750802b 0x6e0fb8006802f 0x6cc42d401d95e6 0x411984d912d2) (w 0xb63b98004803f 0xb43ab83950fb1 0x1d740648768805b 0x338404080870156)) (q (w 0x1f4407884b002e 0x240433a86410142 0x22442e8848f022e 0x1406a85d3008e) (w 0x76444b402f8002 0x1d5c3ec8081000e 0x2b6401788170f56 0xb40fb80d50ba6)))) (q (q (q (w 0xb65e580050002 0x45c3ec80110669 0x5042cc80050002 0xe52008cbcb005a) (w 0x1e543c28a2d0062 0x443a5878f0f12 0x8a008c0051796 0x1d2c3db80310122)) (q (w 0x17b400787850f2a 0x3c40028891145a 0x3e5e580110002 0x146e180b70441) (w 0x2bc00740118002 0xb605a8d708047 0xd1a017c4d71bb9 0x51c132812d044e))) (q (q (w 0x1edc66b81f7005e 0x1414183951a56 0x174432882ad0002 0x8a017c91f143e) (w 0x40ba40238ba6 0xb740a380068063 0x1a8c3ae874d0ec2 0xc4017c02f0067)) (q (w 0x42f482ad000a 0xd605a8d3c8063 0xab462581230201 0x1a8c01a8a2d0d7a) (w 0x2b6401882ad0002 0x131a018c00f0046 0x10840a08be10052 0x22445618a2d0d7a))))) (q (q (q (q (w 0x3c01180310012 0x1f6400b8af28013 0x2b6400487cf0f4a 0x8c51686bd0cd6) (w 0x17141184009800a 0x1af401286a31136 0x2b645f08017945a 0x8c01884210282)) (q (w 0xa543ab40098012 0x196468e80850a06 0x53c15b81870426 0x1a8c37e82c71162) (w 0x10840a08001145a 0x440118ad908ce 0x17a400780310012 0x240088017001e))) (q (q (w 0x2b6401881410842 0x872004c00f0046 0x41198005017a 0x7c049860e8023) (w 0x4400080050466 0x892004c009001e 0xa0c19a400f8002 0x1f9c3b280050002)) (q (w 0x3c400a81410f3a 0x174c0008009072e 0x1d8412080ac8023 0x2200ac0810e9a) (w 0xcd4002400f801e 0xcf407a40178002 0x23fc3db8dfb0d46 0x1f7c3a887eb1286)))) (q (q (q (w 0x5042cc80170f4a 0x4456c8005001e 0x4004839701e2 0xac031400f89e2) (w 0x1b441f58464803f 0x7c44b807d150e 0x28b463786bd01aa 0x142248b65065e)) (q (w 0x7e000839701e2 0x17fc45f803b02dd 0x1f7c3a889430cd6 0x28b42e888970f4a) (w 0x7c0a08599066a 0x4456c8005001e 0x4004839701e2 0x170c32e8616801f))) (q (q (w 0x7dc02586e5000e 0x30f43db8a2d153e 0x1e240d287a100b6 0x3c3c287950e96) (w 0x4456c800509e2 0x4004839701e2 0x2bcc00c8896800f 0x1faa007c0050ba2)) (q (w 0x663d287df0042 0x4456c8005001e 0x4004839701e2 0xfd428f88ac801f) (w 0x2ac013401f80fa 0x1a8c45f82d901ce 0x1fac03f81cb0ba2 0x1e943ef87510fc6))))))) (q (q (q (q (w 0x3c00f8ce1002a 0x1c56c80050a5e 0x241cb80f10022 0x1f343ee400f8002) (w 0x225c0ec82690ea2 0x1744328800515e6 0x56000839701e2 0x343ae874d068d)) (q (w 0x3600080050102 0x338400687cd0ea1 0x1a8c0fb81f9002a 0x3c26d821115e6) (w 0x440038ad9000a 0x4004839701e2 0x166400b8018801b 0x2b64002800d0282))) (q (q (w 0x241cb80f10022 0x6c114400d8002 0x400287950f0a 0x1e643d081470f12) (w 0x2b64003800d0f12 0xe5c07880050022 0x44a003c0010012 0x2f2c003400d847a)) (q (w 0x2140168048800f 0x5042e98cbb0eca 0x3c400385e90efa 0x3e0008009072e) (w 0x435182c70005 0x41cb80f115b2 0xe0048007001e 0x2dc5a68d1708c5)))) (q (q (q (w 0x17a4516866b0026 0x14000839701e2 0x3e2e98009000e 0x213c3dc8c0f0039) (w 0xba008c001000a 0x1c001800f15b2 0x14000839701e2 0x1ec41a340138012)) (q (w 0x1400686ad1082 0x4c0a080330002 0x1a8c57981f703f2 0x3c40078ad90022) (w 0x140008009072e 0x10943b740038006 0x31bc351873305be 0x140078ad90006))) (w 0x4004839701e2 0x24003800b000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h62 h67 h69 h73 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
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
  have good : Claims4 f s2539080 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4063,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1205 u56 56),(R u34 Z2122 34),Z3437⟩,⟨Z518,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z778,(R u34 Z1714 34),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z249,Z4111,Z249,Z249⟩,(R Z1260 u9 9),(R u98 Z2163 98),Z3493⟩,⟨Z618,Z1447,Z2364,Z3703⟩,⟨(R u48 (R u32 Z797 32) 48),Z1766,Z2679,Z3883⟩,⟨Z1058,(R Z1979 u55 55),(R Z3017 u126 126),Z3979⟩⟩,⟨⟨⟨Z317,Z4141,Z317,Z317⟩,(R u18 Z1302 18),(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨(R u73 Z656 73),(R (R Z1497 u95 95) u125 125),(R u48 Z2450 48),Z3760⟩,⟨Z924,(R u34 Z1811 34),Z2733,Z3912⟩,⟨(R u82 Z1107 82),(R u48 Z2026 48),(R u62 Z3194 62),Z4022⟩⟩,⟨⟨⟨Z402,(R Z4163 u56 56),Z402,Z402⟩,Z1349,Z2252,Z3593⟩,⟨Z729,(R u62 Z1520 62),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R (R Z969 u67 67) u81 81),Z1868,(R Z2805 u126 126),(R Z3934 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2076,Z3324,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,(R u34 Z2132 34),Z3452⟩,⟨Z530,Z1404,(R u48 Z2331 48),Z3651⟩,⟨(R u32 Z783 32),(R u34 (R Z1729 u2 2) 34),Z2636,Z3866⟩,⟨Z1025,(R u98 Z1932 98),(R u62 Z2966 62),Z3964⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4117,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u73 Z1267 73),Z2179,Z3500⟩,⟨Z632,Z1464,(R u63 (R u48 Z2388 48) 63),Z3718⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2692,(R Z3895 u76 76)⟩,⟨(R (R Z1074 u69 69) u81 81),Z1985,(R (R Z3093 u59 59) u64 64),Z3989⟩⟩,⟨⟨⟨Z322,(R Z4145 u56 56),Z322,Z322⟩,(R u18 Z1308 18),Z2226,Z3559⟩,⟨Z671,(R u32 Z1501 32),(R (R u48 Z2459 48) u64 64),Z3765⟩,⟨Z936,Z1824,(R (R Z2748 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨(R u82 Z1115 82),Z2041,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4027⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1366 u31 31) u59 59),Z2281,Z3613⟩,⟨(R Z749 u31 31),(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨(R u18 Z973 18),Z1880,(R u128 Z2903 128),(R Z3938 u76 76)⟩,⟨Z1167,Z2091,Z3333,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1234 u96 96),(R u98 Z2145 98),Z3462⟩,⟨(R Z536 u9 9),(R u32 Z1412 32),(R u62 Z2337 62),Z3668⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨Z1038,(R u98 Z1943 98),(R u62 Z2972 62),Z3970⟩⟩,⟨⟨⟨Z305,Z4121,Z305,Z305⟩,Z1274,(R Z2195 u59 59),Z3521⟩,⟨(R Z640 u9 9),(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1794 u67 67) u97 97),Z2707,Z3900⟩,⟨(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3110 128),Z4005⟩⟩,⟨⟨⟨Z336,Z4150,Z336,Z336⟩,(R u82 Z1325 82),Z2231,Z3574⟩,⟨Z709,(R u62 Z1507 62),Z2499,Z3786⟩,⟨Z941,(R u98 Z1829 98),Z2753,(R Z3923 u76 76)⟩,⟨Z1126,Z2053,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4031⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1388 u95 95),(R Z2300 u61 61),Z3617⟩,⟨Z755,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2594,Z3833⟩,⟨(R u18 Z983 18),(R (R Z1900 u69 69) u97 97),Z2922,Z3945⟩,⟨(R (R Z1180 u95 95) u119 119),(R u73 Z2097 73),Z3341,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1242,(R u98 Z2157 98),Z3467⟩,⟨Z557,Z1429,(R u62 (R u48 Z2343 48) 62),Z3686⟩,⟨(R u48 (R u32 Z793 32) 48),Z1754,Z2656,Z3879⟩,⟨Z1046,Z1959,Z2994,Z3975⟩⟩,⟨⟨⟨Z309,Z4128,Z309,Z309⟩,(R u18 Z1290 18),Z2211,Z3536⟩,⟨Z648,Z1490,(R u63 Z2402 63),Z3741⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u18 Z1094 18),Z2011,(R u128 Z3115 128),Z4013⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4158 u56 56),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u82 Z1332 82),(R u48 Z2240 48),Z3579⟩,⟨Z719,(R u62 (R u32 Z1513 32) 62),Z2525,Z3792⟩,⟨Z961,Z1852,Z2782,(R Z3929 u76 76)⟩,⟨Z1135,Z2064,Z3318,Z4038⟩⟩,⟨⟨(R u73 Z491 73),(R (R Z1393 u95 95) u123 123),Z2320,Z3632⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2610,Z3848⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u32 Z1187 32),(R u73 Z2106 73),Z3417,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4079,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1211,(R u34 Z2125 34),Z3439⟩,⟨Z519,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨(R u32 Z780 32),(R u34 Z1719 34),Z2623,Z3861⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,Z1262,Z2170,Z3495⟩,⟨Z621,Z1452,(R (R Z2376 u112 112) u126 126),Z3704⟩,⟨Z805,Z1768,Z2680,Z3884⟩,⟨Z1064,(R Z1982 u55 55),Z3071,Z3981⟩⟩,⟨⟨⟨Z318,Z4142,Z318,Z318⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨(R u73 Z657 73),(R Z1498 u125 125),(R u48 Z2453 48),Z3762⟩,⟨Z926,(R u34 Z1812 34),Z2736,(R Z3914 u56 56)⟩,⟨(R u82 Z1108 82),(R u48 Z2029 48),(R u62 Z3195 62),Z4023⟩⟩,⟨⟨⟨Z403,Z4165,Z403,Z403⟩,Z1355,Z2257,Z3594⟩,⟨Z735,Z1532,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z970,Z1872,(R u128 Z2896 128),(R Z3935 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2086 u9 9),Z3325,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1218,(R u34 Z2134 34),Z3456⟩,⟨Z531,(R u32 Z1406 32),(R u62 (R u48 Z2332 48) 62),Z3654⟩,⟨(R u48 Z784 48),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨Z1027,(R u98 Z1936 98),Z2968,Z3965⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1268,Z2185,Z3503⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2697,Z3896⟩,⟨Z1076,Z1988,(R (R Z3094 u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z323,(R Z4146 u56 56),Z323,Z323⟩,(R u82 Z1316 82),(R u48 Z2228 48),Z3560⟩,⟨Z674,(R u32 Z1502 32),(R (R u48 Z2460 48) u64 64),Z3769⟩,⟨Z937,(R u98 Z1826 98),(R Z2749 u119 119),(R Z3919 u76 76)⟩,⟨(R u82 Z1119 82),Z2043,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4028⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1367 u31 31) u59 59),Z2283,Z3614⟩,⟨(R Z750 u31 31),(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨(R u18 Z974 18),Z1881,(R Z2908 u119 119),Z3940⟩,⟨(R Z1176 u95 95),Z2093,Z3335,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4103,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1235,(R u98 Z2148 98),Z3463⟩,⟨(R u73 Z550 73),(R u32 Z1413 32),(R u62 Z2339 62),Z3670⟩,⟨(R u32 Z789 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨Z1039,(R u98 Z1948 98),(R u62 Z2977 62),Z3971⟩⟩,⟨⟨⟨Z306,Z4122,Z306,Z306⟩,(R u73 Z1277 73),(R Z2196 u59 59),Z3524⟩,⟨(R Z643 u9 9),Z1478,(R u63 Z2398 63),Z3735⟩,⟨(R u82 Z906 82),(R (R Z1795 u67 67) u97 97),Z2719,Z3901⟩,⟨(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z3111,Z4007⟩⟩,⟨⟨⟨Z346,Z4153,Z346,Z346⟩,(R u82 Z1328 82),Z2233,Z3575⟩,⟨Z713,(R u62 Z1509 62),Z2511,Z3787⟩,⟨Z948,(R u98 Z1836 98),(R u62 Z2761 62),(R Z3924 u76 76)⟩,⟨Z1129,Z2056,(R u128 (R u127 Z3295 127) 128),Z4032⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3618⟩,⟨Z761,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2597,Z3835⟩,⟨(R u18 Z985 18),(R (R Z1901 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3947⟩,⟨(R (R Z1181 u95 95) u119 119),(R u73 Z2100 73),Z3384,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,(R u98 Z2158 98),Z3488⟩,⟨Z571,(R (R Z1443 u76 76) u96 96),(R u48 Z2344 48),Z3688⟩,⟨(R u32 Z794 32),Z1763,(R Z2670 u56 56),Z3880⟩,⟨Z1048,Z1962,Z2995,Z3976⟩⟩,⟨⟨⟨Z314,(R Z4129 u56 56),Z314,Z314⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3538⟩,⟨(R u73 Z650 73),(R Z1494 u95 95),(R u48 Z2436 48),Z3756⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1801 34),(R Z2725 u61 61),Z3907⟩,⟨(R u18 Z1095 18),(R u48 Z2013 48),(R u128 Z3116 128),Z4017⟩⟩,⟨⟨⟨Z353,Z4159,Z353,Z353⟩,Z1341,(R u48 Z2241 48),Z3582⟩,⟨Z720,(R u32 Z1514 32),(R (R Z2537 u81 81) u97 97),Z3793⟩,⟨(R (R Z964 u67 67) u81 81),Z1854,Z2783,(R Z3930 u76 76)⟩,⟨Z1141,Z2065,Z3319,Z4039⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z1394,(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z2948,Z3955⟩,⟨(R u32 Z1190 32),(R u73 Z2109 73),Z3424,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4081,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1212,(R u34 Z2126 34),Z3445⟩,⟨Z522,(R u32 Z1401 32),Z2329,Z3642⟩,⟨(R u48 Z781 48),(R u34 Z1723 34),Z2624,Z3863⟩,⟨Z1021,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R u73 Z1264 73),Z2172,Z3496⟩,⟨Z622,Z1453,(R (R Z2381 u112 112) u126 126),Z3706⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1769,Z2681,Z3885⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z1983 u55 55),Z3087,Z3983⟩⟩,⟨⟨⟨Z319,Z4143,Z319,Z319⟩,(R u18 Z1305 18),Z2223,Z3547⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3763⟩,⟨Z934,(R u34 Z1813 34),Z2745,Z3915⟩,⟨(R u82 Z1109 82),(R Z2034 u56 56),(R u62 Z3196 62),Z4024⟩⟩,⟨⟨Z405,(R (R Z1363 u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3595⟩,⟨(R Z747 u31 31),Z1534,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u18 Z971 18),Z1875,(R u128 Z2899 128),(R (R Z3936 u56 56) u76 76)⟩,⟨Z1156,(R Z2088 u9 9),Z3327,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4095 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1224,(R u34 Z2135 34),Z3458⟩,⟨Z532,(R u32 Z1407 32),(R u48 Z2333 48),Z3661⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨Z1032,(R u98 Z1937 98),Z2969,Z3967⟩⟩,⟨⟨⟨Z302,Z4119,Z302,Z302⟩,(R u73 Z1271 73),(R Z2191 u59 59),Z3505⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,Z2699,Z3897⟩,⟨(R u18 Z1077 18),Z1991,(R (R Z3096 u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,(R u82 Z1319 82),(R u48 Z2229 48),Z3561⟩,⟨Z694,(R u32 Z1503 32),(R (R u48 Z2461 48) u64 64),Z3773⟩,⟨Z938,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨(R u82 Z1120 82),Z2044,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4029⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1370,(R Z2297 u61 61),Z3615⟩,⟨Z751,(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u18 Z981 18),Z1886,Z2912,Z3943⟩,⟨(R (R Z1177 u95 95) u119 119),(R u73 Z2094 73),Z3337,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4104,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1236,(R u98 Z2151 98),Z3464⟩,⟨(R u73 Z551 73),Z1418,(R u62 (R u48 Z2341 48) 62),Z3680⟩,⟨(R u48 Z790 48),Z1746,Z2647,Z3877⟩,⟨Z1043,(R u98 Z1950 98),(R u62 Z2978 62),Z3973⟩⟩,⟨⟨⟨Z307,Z4125,Z307,Z307⟩,(R u73 Z1280 73),Z2198,Z3525⟩,⟨(R u73 Z645 73),Z1479,(R u63 Z2399 63),Z3737⟩,⟨(R u82 Z907 82),(R (R Z1796 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),Z3112,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4154 u56 56),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u82 Z1329 82),(R u48 Z2235 48),Z3577⟩,⟨Z716,(R u62 Z1510 62),Z2512,Z3789⟩,⟨Z950,(R u98 Z1837 98),(R u62 Z2762 62),(R Z3926 u76 76)⟩,⟨Z1130,(R Z2059 u112 112),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z4034⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1390 u95 95) u123 123),Z2307,Z3619⟩,⟨(R Z772 u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2598,Z3837⟩,⟨(R u82 Z997 82),(R (R Z1903 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),Z3949⟩,⟨Z1182,Z2102,Z3385,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1256 u9 9),(R u98 Z2160 98),Z3489⟩,⟨Z588,(R (R Z1445 u76 76) u96 96),(R u62 (R u48 Z2345 48) 62),Z3692⟩,⟨(R u48 Z795 48),Z1764,(R Z2673 u56 56),Z3881⟩,⟨Z1051,Z1965,Z3001,(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z315,Z4130,Z315,Z315⟩,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨(R u73 Z651 73),(R (R Z1495 u95 95) u125 125),(R u48 Z2446 48),Z3758⟩,⟨Z917,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z1100,(R u48 Z2016 48),Z3117,Z4018⟩⟩,⟨⟨⟨Z362,Z4160,Z362,Z362⟩,Z1343,(R u48 Z2242 48),Z3589⟩,⟨Z722,(R u62 (R u32 Z1515 32) 62),(R (R Z2538 u81 81) u97 97),Z3794⟩,⟨(R (R Z966 u67 67) u81 81),Z1866,Z2789,(R Z3932 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2067,Z3321,Z4040⟩⟩,⟨⟨Z512,(R u32 Z1395 32),(R Z2324 u111 111),Z3635⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z2958,Z3956⟩,⟨(R u32 Z1196 32),Z2117,Z3428,(R Z4061 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,(R u34 Z2131 34),Z3447⟩,⟨Z529,Z1403,(R u48 Z2330 48),Z3644⟩,⟨Z782,(R u34 Z1726 34),Z2630,Z3864⟩,⟨Z1023,(R u34 Z1924 34),Z2965,Z3963⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4116,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1265,Z2174,Z3498⟩,⟨Z628,Z1455,(R u63 (R u48 Z2385 48) 63),Z3716⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1770,Z2682,Z3886⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z1984 u55 55),(R (R Z3092 u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨Z320,Z4144,Z320,Z320⟩,(R u18 Z1306 18),(R u48 Z2224 48),Z3553⟩,⟨(R u73 Z663 73),Z1500,(R (R u48 Z2458 48) u64 64),Z3764⟩,⟨Z935,(R u34 Z1815 34),(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨(R u82 Z1113 82),Z2040,(R u62 Z3197 62),Z4026⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1364 u31 31) u59 59),Z2276,Z3596⟩,⟨(R Z748 u31 31),(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨(R u18 Z972 18),Z1877,(R u128 Z2900 128),(R Z3937 u76 76)⟩,⟨Z1158,(R Z2089 u9 9),Z3328,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1227,(R u34 Z2137 34),Z3460⟩,⟨(R Z533 u9 9),(R u32 Z1411 32),(R u62 Z2335 62),Z3665⟩,⟨(R u48 Z786 48),(R u98 Z1737 98),(R Z2643 u119 119),Z3874⟩,⟨Z1037,(R u98 Z1942 98),(R u62 Z2971 62),Z3969⟩⟩,⟨⟨⟨Z303,(R Z4120 u56 56),Z303,Z303⟩,(R u73 Z1273 73),(R Z2193 u59 59),Z3517⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2700,Z3898⟩,⟨(R u18 Z1081 18),Z1997,(R u128 Z3109 128),Z3997⟩⟩,⟨⟨⟨Z335,Z4149,Z335,Z335⟩,(R u82 Z1323 82),(R u48 Z2230 48),Z3572⟩,⟨Z695,(R u62 (R u32 Z1504 32) 62),Z2488,Z3774⟩,⟨Z940,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),(R Z3922 u76 76)⟩,⟨(R u82 Z1121 82),Z2047,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4030 u56 56)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1375,(R Z2299 u61 61),Z3616⟩,⟨Z752,(R u32 Z1623 32),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u18 Z982 18),Z1892,Z2921,Z3944⟩,⟨(R (R Z1179 u95 95) u119 119),Z2096,Z3339,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1239,(R u98 Z2154 98),Z3465⟩,⟨(R u73 Z554 73),Z1424,(R u48 Z2342 48),Z3684⟩,⟨(R u48 Z792 48),Z1751,Z2655,Z3878⟩,⟨Z1044,Z1958,Z2989,Z3974⟩⟩,⟨⟨⟨Z308,Z4127,Z308,Z308⟩,Z1288,Z2205,Z3531⟩,⟨Z647,Z1481,(R u63 Z2401 63),Z3739⟩,⟨(R u82 Z910 82),Z1799,(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R u128 Z3114 128),Z4011⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4156,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u82 Z1331 82),(R u48 Z2236 48),Z3578⟩,⟨Z717,(R u32 Z1512 32),Z2513,Z3791⟩,⟨Z952,(R u98 Z1839 98),(R Z2776 u56 56),(R Z3928 u76 76)⟩,⟨Z1132,(R Z2063 u112 112),Z3317,Z4036⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1392 u95 95) u123 123),Z2311,Z3620⟩,⟨(R (R Z773 u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2604,Z3841⟩,⟨(R u82 Z998 82),Z1905,(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u32 Z1184 32),(R u73 Z2103 73),Z3412,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R Z4110 u56 56),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1259 u9 9),(R u98 Z2161 98),Z3491⟩,⟨Z590,(R (R Z1446 u76 76) u96 96),Z2362,Z3697⟩,⟨(R u48 (R u32 Z796 32) 48),Z1765,Z2678,Z3882⟩,⟨Z1053,Z1971,(R Z3016 u126 126),Z3978⟩⟩,⟨⟨⟨Z316,Z4131,Z316,Z316⟩,(R u18 Z1299 18),(R Z2220 u123 123),Z3542⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),(R u48 Z2448 48),Z3759⟩,⟨Z922,(R u34 Z1810 34),Z2732,Z3910⟩,⟨(R u82 Z1103 82),(R u48 Z2020 48),(R Z3121 u123 123),Z4020⟩⟩,⟨⟨⟨Z386,(R Z4162 u56 56),Z386,Z386⟩,Z1344,Z2243,Z3591⟩,⟨Z724,(R u62 (R u32 Z1516 32) 62),(R (R Z2539 u81 81) u97 97),Z3799⟩,⟨(R (R Z967 u67 67) u81 81),Z1867,(R Z2804 u126 126),(R Z3933 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2070,Z3323,Z4042⟩⟩,⟨⟨Z517,Z1398,(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3859⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R Z3957 u56 56)⟩,⟨(R u32 Z1199 32),(R u34 Z2119 34),Z3432,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
