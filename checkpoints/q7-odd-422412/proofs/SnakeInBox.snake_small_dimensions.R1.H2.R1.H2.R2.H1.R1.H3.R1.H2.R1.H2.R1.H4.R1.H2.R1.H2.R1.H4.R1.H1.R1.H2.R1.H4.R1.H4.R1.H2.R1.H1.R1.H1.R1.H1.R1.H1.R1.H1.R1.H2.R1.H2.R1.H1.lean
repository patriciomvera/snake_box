import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576199 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102266795671606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 14295916691) (lf 3195139)) (node (node (lf 792721505079361672) (lf 16241279054) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852204085) (lf 16980353181) (lf 3473729)) (node (lf 102814874558611) (lf 102816351084699) (lf 15906726091) (lf 3391869)) (node (lf 30239724199943) (lf 56630687883271) (lf 68727597867123) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 13087752250) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 14564368533) (lf 3522841)) (node (node (lf 10403111059) (lf 16108003440) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 121506572181645) (lf 68723839311925) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 1384489) (lf 58829174317131) (lf 139104664330421) (lf 15435874334))) (node (node (node (lf 352267) (lf 1876032) (lf 352267) (lf 352267)) (lf 1080961229026328720) (lf 16711885013) (lf 3326245)) (node (node (lf 30238650343447) (lf 133057014022256) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 1612345848116297798) (lf 3457383)) (node (lf 18144022437905) (lf 35738222010417) (lf 1925295) (lf 10200834072)) (node (lf 32438747504683) (lf 14832738507) (lf 136905641107641) (lf 1335374))) (node (node (node (lf 2080514059) (lf 15704342595) (lf 2080514059) (lf 2080514059)) (lf 102816485367955) (lf 120960373571738) (lf 3408183)) (node (lf 119307280507017) (lf 136901614182553) (lf 108807751488355205353373736) (lf 3457393)) (node (lf 1400995) (lf 630857) (lf 1990771) (lf 138548666662936)) (node (lf 8633859947400709554314) (lf 12396576851988690042896) (lf 139104127525053) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 12214452278) (lf 1597575) (lf 1597575)) (lf 26941189349415) (lf 5973385299) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 1876054) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 6376054815) (lf 3227973)) (node (lf 12550643867) (lf 846779546229620890) (lf 15772442795) (lf 3408255)) (node (lf 88858040197222780681601030) (lf 5973286983) (lf 68727329415221) (lf 286750))) (node (node (node (lf 11208417415) (lf 15369453626) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 48934106587159) (lf 3375389)) (node (node (lf 14161240211) (lf 16644874360) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 8929260084949279064226) (lf 3490135)) (node (lf 8117414155484147122316) (lf 95507501207548606221221916) (lf 139104127639725) (lf 9664315408)) (node (lf 3825606697) (lf 13758980235) (lf 9298262528114529304756) (lf 16643981342))) (node (node (node (lf 5033517067) (lf 16241279040) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 14564270233) (lf 3309863)) (node (node (lf 47830836371475) (lf 138554706460786) (lf 47830836371475) (lf 47830836371475)) (lf 35737953443865) (lf 15638257891) (lf 3309929)) (node (lf 35736342732817) (lf 11806492703664571351088) (lf 62129722695729) (lf 10201071640)) (node (lf 58827831894059) (lf 15906513101) (lf 136904768684216) (lf 1876131))) (node (node (node (lf 5301985297) (lf 16241279043) (lf 5301985297) (lf 5301985297)) (lf 133602945163411) (lf 1567303803253391388) (lf 3522871)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 136905372803273) (lf 3424627)) (node (lf 10773348927599370633250) (lf 1745091) (lf 63228563054643) (lf 95667980976156)) (node (lf 3020251149) (lf 16174948553) (lf 139104060407996) (lf 11677491246)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 7852466261) (lf 3482023)) (node (node (lf 5570224147) (lf 16241279062) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 120960776274080) (lf 3342663)) (node (lf 1286173) (lf 35738222026797) (lf 62129722712141) (lf 3539327)) (node (lf 96218610196615) (lf 7047159881) (lf 112434676557187076642734132) (lf 12482723870))) (node (node (node (lf 110510650499207) (lf 133053390143546) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446929) (lf 12617996333166656897046) (lf 3473695)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 101167352037526) (lf 860261) (lf 3514795)) (node (lf 2214846487) (lf 103916399599773) (lf 9298240007368016167116) (lf 126453501706256)) (node (lf 11879653543) (lf 1679437) (lf 66528305946681) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 1597518) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 14832787659) (lf 3359023)) (node (lf 47832447049751) (lf 94300641405253634983526424) (lf 66528037642343) (lf 3539307)) (node (lf 10805813393) (lf 1597507) (lf 13577380161132188991536) (lf 10201251864)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 68726792364093) (lf 15704809578))) (node (node (node (lf 3154370567) (lf 16912449603) (lf 3154370567) (lf 3154370567)) (lf 8929043885775664726162) (lf 1810589) (lf 3506491)) (node (lf 1269787) (lf 11584825526706189451290) (lf 9150634525732254580904) (lf 3342709)) (node (lf 1482925) (lf 1745101) (lf 1666395090623021106) (lf 10469531676)) (node (lf 7315365933) (lf 1080978823225868432) (lf 8658067577) (lf 11677769774)))) (node (node (node (node (lf 73735) (lf 136351656640566) (lf 73735) (lf 73735)) (lf 1450033) (lf 14832804051) (lf 3244303)) (node (node (lf 10134659219) (lf 15436914790) (lf 10134659219) (lf 10134659219)) (lf 31339772698647) (lf 120960776274080) (lf 3490127)) (node (lf 103914654638235) (lf 68723570860085) (lf 68727060930637) (lf 9663963152)) (node (lf 127005875364007) (lf 15638143177) (lf 139104664576213) (lf 639006))) (node (node (node (lf 900803498022609030) (lf 1597504) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030849705) (lf 66526426882133) (lf 3195173)) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 1908965) (lf 3342691)) (node (lf 1318945) (lf 139100905906333) (lf 1974507) (lf 136349106503696)) (node (lf 15637815465) (lf 6241787981) (lf 13872528070710125068344) (lf 1335360))) (node (node (node (lf 95118293082253) (lf 1597541) (lf 95118293082253) (lf 95118293082253)) (lf 92487031301390908245950482) (lf 14765670602) (lf 3162419)) (node (lf 83573018345606) (lf 101717107875993) (lf 66527500754985) (lf 3285391)) (node (lf 352291) (lf 811075) (lf 16175177937) (lf 128653061865496)) (node (lf 129205167038635) (lf 1712209) (lf 14020102025498287898684) (lf 16241680498))) (node (node (node (lf 9961593105863934033926) (lf 1876046) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 3825639475) (lf 16980353237) (lf 3350935)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 1630362445917470794) (lf 3449251)) (node (lf 1368103) (lf 1630279) (lf 134156727894194) (lf 10469810204)) (node (lf 15906218155) (lf 63227757748243) (lf 8658034753) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 12214337590) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 16309182611) (lf 3227907)) (node (node (lf 936845489248239752) (lf 16643981390) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094074901) (lf 139103053717661) (lf 3522881)) (node (lf 10537361555) (lf 103366643826858) (lf 15906726059) (lf 3416479)) (node (lf 56628540203047) (lf 98530627489893313900199942) (lf 66528306159701) (lf 133051376877596))) (node (node (node (lf 4764917767) (lf 12482887738) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 16443482325) (lf 3244315)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 139104396091627) (lf 9664200720)) (node (lf 3288670247) (lf 58829174300683) (lf 9298276040563618513108) (lf 15704342558))) (node (node (node (lf 614411) (lf 15435874368) (lf 614411) (lf 614411)) (lf 1080961229026295952) (lf 14564368537) (lf 3162407)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 1612345848116297766) (lf 3506535)) (node (lf 35736342749209) (lf 35738222010401) (lf 1892527) (lf 95667712540696)) (node (lf 58827026571307) (lf 15906480331) (lf 136905574121688) (lf 704547))) (node (node (node (lf 2080514055) (lf 15705071722) (lf 2080514055) (lf 2080514055)) (lf 133603213615283) (lf 14094516378) (lf 3424567)) (node (lf 119307280490633) (lf 833265998702641304) (lf 136905372803303) (lf 3482023)) (node (lf 1466531) (lf 11953940565911115726914) (lf 64329148555347) (lf 10469228572)) (node (lf 1417261) (lf 16174948557) (lf 139104597410012) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 12214517814) (lf 1204363) (lf 1204363)) (lf 3288719403) (lf 6241820755) (lf 3326211)) (node (node (lf 1204243) (lf 15435874390) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 6375989279) (lf 3293509)) (node (lf 12550627475) (lf 102816283967642) (lf 1062978719843958954) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 7047028807) (lf 68727597867093) (lf 1335326))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 48934106488855) (lf 3359007)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 828762948696850582) (lf 8929278099347788546210) (lf 3539287)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 139104396091597) (lf 9664380944)) (node (lf 3288670217) (lf 129206375243915) (lf 9298276040562678857908) (lf 16912449566))) (node (node (node (lf 10403029131) (lf 16643981376) (lf 10403029131) (lf 10403029131)) (lf 63225878454323) (lf 16711884953) (lf 3162411)) (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 15504007335) (lf 3342697)) (node (lf 35736342700049) (lf 11806492703664571351072) (lf 62129722499121) (lf 10201096216)) (node (lf 58827026554891) (lf 14027432077) (lf 1121530463204868280) (lf 15435874339))) (node (node (node (lf 3154370571) (lf 16241942642) (lf 3154370571) (lf 3154370571)) (lf 133603213598867) (lf 1810645) (lf 3211577)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 136905372803241) (lf 3178869)) (node (lf 1417385) (lf 1679561) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 7315234859) (lf 14027399313) (lf 1139544861982818492) (lf 13087653934)))) (node (node (node (node (lf 1597587) (lf 128655075131446) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 7852499029) (lf 3514795)) (node (node (lf 3422773267) (lf 16643981398) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 14765719712) (lf 3244363)) (node (lf 51129505521691) (lf 35738222026781) (lf 62129722712109) (lf 83572547584016)) (node (lf 100616656707719) (lf 14564335817) (lf 139104933028083) (lf 524318))) (node (node (node (lf 110512261111943) (lf 136351925076026) (lf 110512261111943) (lf 110512261111943)) (lf 91882494582086001678942224) (lf 12617996333166656798742) (lf 3490079)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 893029) (lf 3162467)) (node (lf 2080595991) (lf 139100906021037) (lf 9298240007368016167084) (lf 128652524994576)) (node (lf 12416524455) (lf 5436448843) (lf 66527500640313) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 704579) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 14832787611) (lf 3457327)) (node (lf 47832446984199) (lf 94300641436780481642561560) (lf 62129454243913) (lf 3178861)) (node (lf 10805780625) (lf 581699) (lf 13577312604388730732592) (lf 10201374744)) (node (lf 90068884532266470469812234) (lf 5436465223) (lf 14020102025498824900700) (lf 16107044899))) (node (node (node (lf 5301854215) (lf 16913031292) (lf 5301854215) (lf 5301854215)) (lf 8929061900174174208146) (lf 16980353237) (lf 3522875)) (node (lf 17044376608787) (lf 1414163272303001642) (lf 1925227) (lf 3252619)) (node (lf 1876141) (lf 1876173) (lf 134706483716275) (lf 13087506460)) (node (lf 11879686315) (lf 1728595) (lf 8658067569) (lf 15369355310)))) (node (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 16443416787) (lf 3178773)) (node (node (lf 10403094675) (lf 15704342629) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828646) (lf 1859683) (lf 3342673)) (node (lf 121506840682651) (lf 68723570860077) (lf 68727060930605) (lf 10939924496)) (node (lf 127005875298439) (lf 14564270217) (lf 139104664576181) (lf 704542))) (node (node (node (lf 900812294115631238) (lf 639040) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849681) (lf 66526426882121) (lf 3227941)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 1941733) (lf 3359079)) (node (lf 18144022470681) (lf 851282596235411612) (lf 1974503) (lf 138548129792016)) (node (lf 15637881001) (lf 7315529805) (lf 13872528070709319761976) (lf 1597475))) (node (node (node (lf 112710479126669) (lf 1876163) (lf 112710479126669) (lf 112710479126669)) (lf 92487031319405306755432466) (lf 120960373571738) (lf 3277107)) (node (lf 1253401) (lf 136901614297257) (lf 66528037642313) (lf 3375473)) (node (lf 417827) (lf 1663171) (lf 16175145169) (lf 131951596797976)) (node (lf 102816082649227) (lf 62127843434573) (lf 139104664527069) (lf 16643981347))) (node (node (node (lf 5436088337) (lf 15435874382) (lf 5436088337) (lf 5436088337)) (lf 4094074931) (lf 14832803997) (lf 3375425)) (node (lf 32437673615371) (lf 103916399648939) (lf 1630362445917470762) (lf 3187075)) (node (lf 30239724216359) (lf 47834058006599) (lf 134156727763122) (lf 15369207836)) (node (lf 12685025453) (lf 12470386349580669698066) (lf 8657969217) (lf 133052584837166))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 1089987672217763986) (lf 3260675)) (node (node (lf 936845490254913676) (lf 16912449614) (lf 936845490254913676) (lf 936845490254913676)) (lf 12416622771) (lf 139103053652125) (lf 3547567)) (node (lf 102814874558603) (lf 103366643826842) (lf 130307900334251) (lf 3359103)) (node (lf 56628003266567) (lf 1646665) (lf 66528306159669) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 12482953274) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 16443416725) (lf 3277083)) (node (node (lf 14161207443) (lf 16242221170) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 133606435250403) (lf 3424599)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 132507057873101) (lf 9664225296)) (node (lf 3825541159) (lf 12175328511995280900106) (lf 9298276040563618513076) (lf 16107044894))) (node (node (node (lf 2885902347) (lf 15704342592) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 136903762026649) (lf 3211559)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 1612345848116068390) (lf 3178857)) (node (lf 35736342749201) (lf 35738221944865) (lf 131957100691630) (lf 100065759117336)) (node (lf 58827831877675) (lf 13758980237) (lf 136905574121656) (lf 1335382))) (node (node (node (lf 3154370577) (lf 16107044931) (lf 3154370577) (lf 3154370577)) (lf 102816619585683) (lf 1810525) (lf 3473719)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 136904835915977) (lf 3539313)) (node (lf 1859747) (lf 1646787) (lf 64329148555315) (lf 10469269532)) (node (lf 3288703019) (lf 14027432081) (lf 139104597409980) (lf 102266258800686)))) (node (node (node (node (lf 1335435) (lf 12214640694) (lf 1335435) (lf 1335435)) (lf 3288719399) (lf 7852433491) (lf 3350935)) (node (node (lf 1812111379) (lf 15704342614) (lf 1812111379) (lf 1812111379)) (lf 16443187381) (lf 14832836817) (lf 3342661)) (node (lf 12550627467) (lf 1548349) (lf 1941613) (lf 3473791)) (node (lf 88859811120682653817520134) (lf 5973352521) (lf 68727597867061) (lf 11677319198))) (node (node (node (lf 84122371432583) (lf 128655343566906) (lf 84122371432583) (lf 84122371432583)) (lf 35737416572945) (lf 47834326425623) (lf 3408159)) (node (node (lf 7748434236364146507923) (lf 16913309820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167352135846) (lf 1876069) (lf 3342685)) (node (lf 18144022454295) (lf 103916399665309) (lf 139104396091565) (lf 9664503824)) (node (lf 7046832169) (lf 15772246155) (lf 2039929) (lf 11677319203))) (node (node (node (lf 11476770955) (lf 16912449600) (lf 11476770955) (lf 11476770955)) (lf 63225475784723) (lf 136903761928345) (lf 3244331)) (node (lf 30238650327047) (lf 66524816023577) (lf 1044962122311188646) (lf 3391851)) (node (lf 88521223381137) (lf 11806492703664571285536) (lf 62129454063665) (lf 13087473688)) (node (lf 58827831861259) (lf 15906611405) (lf 2072701) (lf 15436374118))) (node (node (node (lf 5301854219) (lf 16643981379) (lf 5301854219) (lf 5301854219)) (lf 6863008549520194945170) (lf 1810637) (lf 3359035)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 136904835670185) (lf 3277173)) (node (lf 1482921) (lf 1745097) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 4094042157) (lf 132505178546321) (lf 1056863) (lf 11677581358)))) (node (node (node (node (lf 873787397950750854) (lf 131953610063926) (lf 873787397950750854) (lf 873787397950750854)) (lf 11745452199) (lf 6241820693) (lf 3547567)) (node (node (lf 5570256915) (lf 16912449622) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 14765654176) (lf 3342667)) (node (lf 85835946946058649289785356) (lf 68723839311931) (lf 68726792478797) (lf 85771570872336)) (node (lf 127005875314855) (lf 15638077641) (lf 136905641320661) (lf 548894))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526737) (lf 12617996332616565440534) (lf 3522847)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 958565) (lf 3228003)) (node (lf 52228882915351) (lf 139100906021021) (lf 8855504637150434525356) (lf 131951059927056)) (node (lf 15637749927) (lf 6241755211) (lf 13872528070710125199448) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 1597526) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 14832722075) (lf 3522863)) (node (lf 100615582834835) (lf 101717107974297) (lf 62129454243881) (lf 3244397)) (node (lf 88521156264080) (lf 614467) (lf 13577380161132188794928) (lf 15369175064)) (node (lf 102816082665643) (lf 5302214727) (lf 14020102025498824900668) (lf 16107462768))) (node (node (node (lf 5301985287) (lf 704590) (lf 5301985287) (lf 5301985287)) (lf 8929061901273685835922) (lf 16980353229) (lf 3277117)) (node (lf 17044376608779) (lf 1414163272303001626) (lf 59930565173291) (lf 3375481)) (node (lf 1876149) (lf 1876181) (lf 134706483585203) (lf 10469621788)) (node (lf 12684992683) (lf 63227757764691) (lf 8658067521) (lf 126455514972206)))) (node (node (node (node (lf 319495) (lf 12482773050) (lf 319495) (lf 319495)) (lf 62125695688749) (lf 14832836821) (lf 3375385)) (node (node (lf 12013707411) (lf 15705350250) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828630) (lf 63229100089443) (lf 3277139)) (node (lf 86322065875085) (lf 68723570860061) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 139104933028053) (lf 827422))) (node (node (node (lf 1138699) (lf 704576) (lf 1138699) (lf 1138699)) (lf 132503030833297) (lf 48934106505241) (lf 3260709)) (node (node (lf 17044108140563) (lf 136355146301546) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558553) (lf 2007269) (lf 3408231)) (node (lf 18144022470673) (lf 1135011022429913260) (lf 1974447) (lf 85772107743256)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 136905641238745) (lf 1597603))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 14765670554) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 66528037642281) (lf 3408241)) (node (lf 811043) (lf 1728707) (lf 132507057856721) (lf 133051108442136)) (node (lf 129205167055019) (lf 62127843434569) (lf 139104664527037) (lf 16644333688))) (node (node (node (lf 5436219409) (lf 15704342606) (lf 5436219409) (lf 5436219409)) (lf 7852171315) (lf 16980353229) (lf 3408193)) (node (lf 10404098780955983101962) (lf 103916399648923) (lf 1630361895557480490) (lf 3219847)) (node (lf 56628003282983) (lf 56630687948871) (lf 133605831098546) (lf 126454307012636)) (node (lf 15906250925) (lf 12470512450370236071954) (lf 3162371) (lf 136351119769646))))) (node (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1744981) (lf 3285391)) (node (node (lf 936845490254913672) (lf 827478) (lf 936845490254913672) (lf 936845490254913672)) (lf 12685058227) (lf 6376054863) (lf 3178821)) (node (lf 10537361547) (lf 103366643761306) (lf 130307900137643) (lf 3383707)) (node (lf 56628540137479) (lf 5436416071) (lf 68727329415253) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 12483076154) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 48934106587207) (lf 3293467)) (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 101717107859607) (lf 8634112179769926238370) (lf 3473751)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 139104127639757) (lf 13087408144)) (node (lf 7046766631) (lf 15772262603) (lf 9150688575524852891828) (lf 16241279006))) (node (node (node (lf 5033385995) (lf 16107044928) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 16711885001) (lf 3227943)) (node (node (lf 30238650327059) (lf 136355683172466) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023605) (lf 1612345298024710182) (lf 3211625)) (node (lf 35736342732825) (lf 35737953509409) (lf 1974385) (lf 102264782405656)) (node (lf 32438747488267) (lf 14832771277) (lf 136905573990584) (lf 1876003))) (node (node (node (lf 5301854225) (lf 16107724912) (lf 5301854225) (lf 5301854225)) (lf 133603213631667) (lf 68725718491165) (lf 3506487)) (node (lf 7969714099905612644488) (lf 1531963) (lf 136904835915945) (lf 3391859)) (node (lf 368681) (lf 1679555) (lf 64329148424243) (lf 10940022812)) (node (lf 4094009387) (lf 132505178579089) (lf 139104597278908) (lf 11677466670)))) (node (node (node (node (lf 1597579) (lf 15369420854) (lf 1597579) (lf 1597579)) (lf 3154468903) (lf 6241853525) (lf 3449251)) (node (node (lf 3422740499) (lf 16107044950) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 14765719760) (lf 3211591)) (node (lf 837755303000948874) (lf 35738222026805) (lf 68727060930667) (lf 3506559)) (node (lf 100617059377319) (lf 7047094345) (lf 112434528969722038816768052) (lf 12214255646))) (node (node (node (lf 92918464454791) (lf 131953878499386) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 12617996333166656897094) (lf 3440927)) (node (node (lf 10182981059645284720658) (lf 128658296356966) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101167352135830) (lf 827491) (lf 3318163)) (node (lf 2214846491) (lf 139100906021045) (lf 139104127393965) (lf 15369109520)) (node (lf 7046897705) (lf 1053954476615417994) (lf 66528306077753) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 639043) (lf 13624254603) (lf 13624254603)) (lf 32439284424723) (lf 1117012018828214424) (lf 3309867)) (node (lf 47830836371463) (lf 94298575369917379513745432) (lf 1908841) (lf 3457387)) (node (lf 10805813401) (lf 11806492703664302850080) (lf 13577380161132188991568) (lf 10201186328)) (node (lf 90067113590792198824411146) (lf 14832738445) (lf 68727329366077) (lf 15704342563))) (node (node (node (lf 5301985291) (lf 16644595832) (lf 5301985291) (lf 5301985291)) (lf 8929061901273753084066) (lf 2072797) (lf 3391803)) (node (lf 7969822190145161560200) (lf 32439015923739) (lf 8855486620552901755048) (lf 3309941)) (node (lf 1876137) (lf 1876169) (lf 1666395641519685682) (lf 10469507100)) (node (lf 7315267629) (lf 16174948497) (lf 25636634718) (lf 11677646894)))) (node (node (node (node (lf 1105927) (lf 133053121708086) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 14564368595) (lf 3383707)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 14497218720) (lf 3457359)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 68726792478765) (lf 9663922192)) (node (lf 100617059360903) (lf 14027399305) (lf 136905641320629) (lf 1597470))) (node (node (node (lf 110511187435657) (lf 548928) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 1777753) (lf 3178789)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558581) (lf 1876195) (lf 3309923)) (node (lf 10551960966121102983190) (lf 139100905971869) (lf 9298226494919463764140) (lf 133050571571216)) (node (lf 12416589993) (lf 7315497035) (lf 13872528070710125199416) (lf 524323))) (node (node (node (lf 86321394720907) (lf 1876035) (lf 86321394720907) (lf 86321394720907)) (lf 92484965266054652776169490) (lf 14161633435) (lf 3211569)) (node (lf 100615582834823) (lf 136901614297269) (lf 66527500755017) (lf 3342701)) (node (lf 319523) (lf 680003) (lf 13577380161131920359472) (lf 126454038577176)) (node (lf 102815948431499) (lf 12322848423588720623686) (lf 14020102025498824769596) (lf 16241279011))) (node (node (node (lf 5301985311) (lf 827470) (lf 5301985311) (lf 5301985311)) (lf 1482805) (lf 16980353181) (lf 3326269)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 58830516477995) (lf 3424633)) (node (lf 1026919682631073954) (lf 1026937276964864194) (lf 134156727894226) (lf 10469687324)) (node (lf 11611234445) (lf 63227623530515) (lf 8658034801) (lf 128654538260526)))) (node (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 35737416622121) (lf 16443449557) (lf 3490073)) (node (node (lf 14161191059) (lf 16107044965) (lf 14161191059) (lf 14161191059)) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 121508719763613) (lf 35738221977629) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 8486322021408760414342) (lf 1663051) (lf 139104933028021) (lf 1875998))) (node (node (node (lf 221195) (lf 827456) (lf 221195) (lf 221195)) (lf 132503030800529) (lf 66526426882073) (lf 3309861)) (node (node (lf 17044108140551) (lf 138554169589866) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023607) (lf 1892455) (lf 3424615)) (node (lf 35736342749213) (lf 1135011022027194524) (lf 1925351) (lf 10200793112)) (node (lf 1400875) (lf 14027432139) (lf 136905641238713) (lf 639011))) (node (node (node (lf 918828892453707914) (lf 15436636262) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945179827) (lf 14765605018) (lf 3359031)) (node (lf 84628054252200188107210760) (lf 136901614280857) (lf 108807751456828358694338600) (lf 3441009)) (node (lf 1368227) (lf 1859779) (lf 1085497268139327664) (lf 136349643374616)) (node (lf 129205167022219) (lf 62127843434513) (lf 139104664395965) (lf 16912449571))) (node (node (node (lf 114908697043081) (lf 16107044942) (lf 114908697043081) (lf 114908697043081)) (lf 4094107701) (lf 14832738461) (lf 3440961)) (node (lf 10404224881745549475850) (lf 103916399583387) (lf 15906726115) (lf 3375485)) (node (lf 56628540153895) (lf 47834057990151) (lf 2007157) (lf 128653330300956)) (node (lf 12684992653) (lf 16309199059) (lf 3187075) (lf 138550143057966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x89e11382310fcd 0x89c38e82250e45 0x55c0ae84c2844f 0x233e1c98376919b) (w 0x1aea468c2270aad 0x1c1c31546bb8e0e 0x19ea469c67b0c57 0x185434148d58e0e)) (q (w 0x1bde37c86f68d07 0x1be436f48d78cfe 0x194638386508dbf 0x17ba46cc4d10b69) (w 0x1c1230bc6170e0a 0x1c1c33648db8e0e 0x1a2c357863e8cdb 0x1b0246ec36302d2))) (q (q (w 0x238626388df8c22 0x17bc46dc8db0de9 0x233a472c8d911c7 0x1c1c36d48e7877e) (w 0x23a62f785570e0a 0x1b52475c6150c69 0x5a428f863b0de6 0x23b60c182108a3f)) (q (w 0xd3a477c0f1060d 0x1c3c2f748f1844a 0x17bc30a871091e7 0x1e0231ac63511eb) (w 0x2ec15748f78626 0x234626888d091f3 0x23ee0b1826b0029 0x18dc32cc6fb0cb1)))) (q (q (q (w 0xa6a12cc16904b2 0xc541a448fd857e 0x240614685aa91ff 0x240e11084dd0aa1) (w 0x19ea482c28504d9 0x11bc42649078cda 0x125420b88e69213 0x242e22f845d0926)) (q (w 0x52486c5930af5 0x1a5a487c8550f8a 0xfa424b46978dc6 0x1a6635886989223) (w 0x19f2331c60f0cc5 0x19ba33ec7010e06 0x21cc00a466f8e06 0x1ee400a49138fc2))) (q (q (w 0x1c2c2f747b99072 0x23d647a86688e17 0x245623e847906ed 0x21d2329c6110ca5) (w 0x43a48bc7990912 0x1e6a48cc00f0026 0x122e48b848b090e 0x1f261bb87c90029)) (q (w 0x245e1ad835d08b1 0x16e232fc7070cbd 0x197c33d491b91ae 0x12ec25e85e2923b) (w 0x248637c86a4923f 0x249621989238c5e 0x1bd4350c7070d41 0x198c31749278866))))) (q (q (q (q (w 0x201c3d980149253 0x195630a86548f67 0x20f440582bf1125 0x24b60cc82b29257) (w 0x18ca497c7030e01 0x1bf431c46138c26 0xaba319c1690cd6 0x181c32d493185ba)) (q (w 0x5da303c63d04b6 0x17923e2c8890f8a 0x5da499c4bb097a 0x19023f0c8ad0fc2) (w 0x171a306c1690c1a 0x12f42bc46418b26 0xc0a49bc4b7126b 0x164c2bc493980a2))) (q (q (w 0x1e941f489149277 0x1ea249ec79f0f56 0x123a49fc7930bf2 0x13a448a837707c6) (w 0x25062e385c90b3a 0x170a4a1c6bf0989 0x17ec42549458b26 0x183c4a149478bee)) (q (w 0x223c271888a8c1f 0x1e3424487ee9287 0xc5418987869293 0xd3446a87049297) (w 0x253619288d58bde 0x253e41583130ef9 0x25463c183131061 0x254e3b483250ffd)))) (q (q (q (w 0xb424aac4d10989 0x52168c8a70c66 0x523d7c7af0fd6 0x1e8a3e0c8510f82) (w 0x25663d38957893a 0x256e25b84bd0aed 0x1df20cec15f0339 0x257641587a101ee)) (q (w 0x17124afc6b10e1d 0xaba4b0c4b9097a 0x1b824b1c0d504ca 0x88c1a749658c22) (w 0x1ba637c86e892cf 0x19f62eb867d0695 0x25a6142828b0609 0x241e1a5890705e9))) (q (q (w 0x18dc4b5c6fb0bf9 0x72c4b6c1690002 0x160c2dc496f8386 0x25c62c087a88b07) (w 0x2112373c7030dcd 0x1eaa4b9c8bd057e 0x17f4000497192e2 0x24bc36e45fd8bfe)) (q (w 0x1b762c0856e8bff 0x25d615e82bf0ebd 0x25de41981c90ff9 0x175a30ac6150ce5) (w 0x60c26346738b02 0x59425b84a892f3 0x25ee15f834e8953 0x1a024bec4d10b75)))))) (q (q (q (q (q (w 0x15fc2f146118c22 0x17b4189890692ff 0xd3c30886e0920f 0xc342f346118aaa) (w 0xafc3c949818afe 0x247648e829c9307 0x14344bf49858696 0x114c183497f8ad6)) (q (w 0x2626085845c930f 0x178a367c6e30d9d 0xbd24c5c5e9051e 0x1c0c366498d84a2) (w 0x10124c7c6610d9b 0x14342f449918836 0x265630a82f29327 0x118a4cbc4230bd1))) (q (q (w 0x13024ccc35b06ba 0x1604442499b899e 0x1fe41118734933b 0x26861038225133f) (w 0x17624cfc227133d 0xb0c42549a38a1e 0x269e0348722934b 0x1afa4d4c50f0aa9)) (q (w 0x11b41bb46bf8df2 0x26ae23684588df3 0x20ea4d6c31d0edd 0x107c1bb49af80d2) (w 0x107c1cd83769363 0x26d622383769367 0x16a2172c16b05c9 0x26de2e185c9051a)))) (q (q (q (w 0x1be24dcc2870675 0x5ac12046f988d6 0x127442242418486 0x25fc27c42439086) (w 0x26ee26785c892ff 0x170c2e381bb09dd 0x26fe0d9819c937b 0x270e15989c1855e)) (q (w 0xd8c000896b0d0d 0x150c2a084a68d0f 0x91c127896c92d7 0x271e1f48376938b) (w 0x27262e184bd136d 0x124a4e5c2670565 0xab24e6c497078e 0x239c24949cf856a))) (q (q (w 0x99c18549d1892a 0x12541c9849293a7 0x275e20f85e293ab 0x27661f1855906ee) (w 0x170a4edc41708b1 0x12dc25349dd89da 0x11742118576894f 0x11bc2f349df87fe)) (q (w 0x170c0dd85c693c3 0x181e303816893c7 0x279623183c108b9 0x279e05382fd021d) (w 0x27a624480c3026d 0x16e24f5c2670af9 0x160446dc5ef11b6 0x116402983ae93db))))) (q (q (q (q (w 0xc941a549ef88ba 0x15d42d349f18bea 0x246c1a549f38512 0x5441f8491b8bf2) (w 0xdc41b6848f0926 0x14de1e6853693eb 0xbbe27e82ef0ae1 0x17ba4fbc50f09f1)) (q (w 0x1b8e371870d8e1a 0x110c1bb46c18d82 0x11044da49f98892 0x271e1f189c6936b) (w 0x27ee144828f0605 0x15e24fec0f7026d 0x23d414e49ff84ce 0x2806033871c91eb))) (q (q (w 0xa72501c635026d 0x4da494c1371252 0x77c4e94925924a 0x281e38485ee940b) (w 0x1aa2504c7010e06 0x174a4afc5ef12be 0x1c0c3844a0b9412 0x1a341b147018e02)) (q (w 0x134436084c08d1b 0x15742e146c18ff2 0x13fe27f85768abb 0x1762381c6b10d51) (w 0xfc2380c5ef0e02 0x123c249870982a6 0x54c24b4a0d8a72 0x2846033878c941f)))) (q (q (q (w 0x18543884a138e3a 0xbe62f782f9142b 0x23d2334c6850cd1 0x1da250bc0c50586) (w 0xfbc5094a19863a 0x28761be87ec9437 0x140422c842309fd 0xbe017808289ff)) (q (w 0x1b8250fc2db0b91 0x1b8e2a786e18dc6 0xab415780290339 0xf341e184589443) (w 0x1fac27f83771447 0x106c4de44ff8fe6 0x289e0688136944b 0x28a61e683c9091d))) (q (q (w 0x1ac438785f30bdd 0x123c21b842f0d52 0x149c1e683c90ffe 0x1aa64a487ef07e6) (w 0x1c3e1bb89b51449 0x1aa63f78a1d0d51 0x1c3a512c9e90f19 0x1fac27f87f90d52)) (q (w 0x123a354c7f50fe6 0x26d420d84190aba 0x1fcc354852506ee 0x16ea292c4ff0fd6) (w 0x1b7c2a946a991c6 0x1c7411386a507be 0x113c1be8153085e 0x1fb421b87ef1292))))))) (q (q (q (q (q (q (w 0xfcc2868495091e 0xdc43fe84d109fe 0x1d0a2a9c3c9079a 0x154c3fc46a582a6) (w 0xdda292c7f50a4a 0x1fac3f9852507fe 0x130227fc53909fe 0x54c38e452589a2)) (q (w 0x1b7e4af842e8aa7 0xd8a4afc0a5055d 0x14fc27f46898d12 0x28ae20d85c289ff) (w 0x178a516c9530695 0x1ffc48a8a2f8b26 0x28c63f587f30be6 0x26aa519c9530fcd))) (q (q (w 0x6d427749ab874e 0x175a51bc5c9146b 0xf945094a398afe 0xdda51ec48f1477) (w 0x28fe3f987eb1356 0x112c21980c30e85 0x1a2c1b14a41886e 0x1a2e166874286c7)) (q (w 0x15dc2be82890b55 0xb340a3834a9487 0x131c0d384e0948b 0x284c3f64a478982) (w 0x292e22285c69493 0x1fcc4da85391379 0x28fc2ca83710fd6 0x285650a85ee949b)))) (q (q (q (w 0x1fe2527c0d10539 0x1b043fa4a5191ca 0x294652887f494a7 0x10fc06189270b69) (w 0x1d0c3c6837d09a2 0x14e450687ed0ff2 0x1c1c36d88d0924f 0x1fe43fa85ef0e0a)) (q (w 0xdc449387ee8e0b 0x15fc3fa8a4d0ffa 0x252451f8423083e 0x1fbc1be86c08e0f) (w 0x15dc24d87fd0fea 0x1c1c52687ed0a72 0x1c1e23985e28d83 0xbd2360c9490d81))) (q (q (w 0x154c24848d1942a 0x1c1a248c3d907be 0x17c43ff85538b32 0x28562f187fe924f) (w 0x1b02529c37d14a5 0x13fc51f87fd124e 0x107424b46c1949a 0x24542f14927892a)) (q (w 0x1b0629f86c0947f 0x1b7a526c2af0fc5 0x28ec3f64a5586fa 0x295e15e834e9477) (w 0x1b7a52cc46d1479 0xddc1be8a59086e 0x1fcc1ff87ef1292 0x1fd436083f30fd6))))) (q (q (q (q (w 0x17dc3fe46c18fda 0x1fe436086df9462 0x12a227fc4ff0a72 0x59425344a986be) (w 0x9ce0b18272894f 0x169a2d1c4bd0b45 0x12f42d445a7897a 0x12ae0b284aa8b53)) (q (w 0x782138c16304e1 0xd7420241e182c2 0x67e0af819e880b 0x169213ac16304e9) (w 0x58c13745a5897a 0x9b60b1826c84df 0x16aa360c4bd1201 0x12ec29a45ab897a))) (q (q (w 0xebe1ad83ae8a6b 0x13ba473c35b11cd 0x12ec29844ef8972 0x14ce25d85328a63) (w 0x2412278c4b909e1 0x12f44d9490182c6 0x26461ae8990920b 0x27ca4b5c16512d5)) (q (w 0x5640e849b3897a 0x23662fb88d883a3 0x74a1d2c3550749 0x12c426f41d382b2) (w 0x138625884e089bf 0x163a2c8c4b50b21 0x56c12d458f896a 0x95e0ad825684b7)))) (q (q (q (w 0x14820c4c1570311 0x12cc28e45218966 0xff61ab83fc8a3b 0x73a1fdc35707f5) (w 0x55c0c641cf82b2 0x62e0ab818a831b 0x12821c1c3530705 0x57424f44a182ba)) (q (w 0x128e0ae84a2893f 0x24f2481c5f71205 0xd6c4e8493d8f2e 0x9660ad825893a3) (w 0x27d2168c7db05a1 0x5644b749f388f6 0x276624689d892df 0x25324a0c9611281))) (q (q (w 0x1224520494d8bea 0x1826304800093eb 0x2305c60b0001 0x180c00046018c02) (w 0x630280008c07 0x5a2302c63702d1 0x18ec0b446378c72 0x18ee31e81688c73)) (q (w 0x17ba0b4c63f02d1 0x1ac430f45ef8e22 0x188634286208c3f 0x190a31ec6fb0d65) (w 0x1bec325463f8df6 0x180637e86008c87 0x1ad231bc6fd0c6d 0x1bcc323464b8de6)))))) (q (q (q (q (q (w 0x180e37986028c8f 0x1a2231cc6f30c71 0x1b6400046858de6 0x18ee36c863a8003) (w 0x1822313c6af0c4d 0x1abc1b146098d5e 0x19de33c867686c7 0x52305c6790c15)) (q (w 0x59400a415f82be 0x5860b0801482cb 0x520b1c1630029 0x1f3400a46798f16) (w 0x1abe3ec80148d13 0x52358c7d50029 0x1f7400a46b38ece 0x1b663e880148d6b))) (q (q (w 0x5da00ac71b0029 0x340bb4007800e 0x460088176801b 0x12820bbc7bd02ed) (w 0xd6424f44a186b2 0x128e1ac84a2893f 0x127a250c4af0941 0x12bc251449f895e)) (q (w 0x1bce1af84a68947 0x25aa255c4b70955 0x106c4d946fb896e 0x5961af81648dfb) (w 0x19e20bbc85b02ed 0x217c34446798f2e 0x1abe43586ae8d13 0x1aca358c8670d61)))) (q (q (q (w 0x21bc35a46b38ee6 0x1b6643186d88d6b 0x23fa00ac7270029 0x122451347118bea) (w 0x1d9e1f489d88e37 0x1e2e21d843906c5 0x16da27fc53f09fd 0x15442ea87bd8682)) (q (w 0x185c4b2892f0dea 0x27ba3e6c70d140e 0x1fcc1bb83ff08d6 0x58a3e8c4ff0fd6) (w 0xd2a3eac00d000e 0x14ac51f47d98626 0x1c7403387ec8fbb 0x25ae1c688dc91ff))) (q (q (w 0x23724d9c3e30a89 0x175a4ecc4d709b2 0x1440f04a199432 0x1405289c2944f) (w 0xc140fa81e09463 0x2c0548a418616 0x296e30b867a94b3 0x15524d9c9b3091d)) (q (w 0x17e43f346e18dc2 0x182432e4a5d8ffa 0xbf408c810e8cbb 0x29c3f98a430bd2) (w 0x184c51241198afa 0x25243a18a5f91e6 0x4e408c844b0fde 0xf0c1df8495091e))))) (q (q (q (q (w 0x279422c80f10752 0x11b41b887eb094e 0x26ce23689b28233 0x10ba52aca550fd9) (w 0x252452a4a1d943a 0xfcc3f789b3086e 0x1f4427f87f50232 0x1fe24d9ca5d0233)) (q (w 0x1b7e1e483e30dbe 0x1ffc52ac5f50fcd 0x15dc531c59314c3 0xa7415e87e694cb) (w 0x54447f4a67818a 0x4e406189fd0ed2 0x1f8c13387e50f1a 0x17b42bc824514ce))) (q (q (w 0x298c23686df092a 0x287435588eb0cd2 0x1fbc3a18a6507e6 0x1b7c24784370896) (w 0x1fd408c85ed1366 0x11b427f87eb094e 0x106c2be41198fa2 0x14ec3fc46df8af2)) (q (w 0x26ce100853491ff 0x1c1e3838a1d8bce 0xd32531c3230c19 0x299e1138a6592a6) (w 0x29a61bf837b0d0d 0x89c16683df0c21 0x53c0a887430e3a 0xac2308c1390fce)))) (q (q (q (w 0x54424a4a6b8336 0x29be23f83e514db 0xd3a2ffc5ff0ba9 0x8641a64a7194b6) (w 0x235e46b85ba94e7 0x182c34f4a75869e 0x4400387ae94ef 0x28ec3e84a79801a)) (q (w 0x28061f28a009477 0x1c0253dc1c511b9 0x1c063fb87f90a1e 0x2922370c50f0dc1) (w 0x12541b8844f02a6 0x1f4451d846d091e 0xc5408487e49477 0x29264f8834b0ed2))) (q (q (w 0x292453ec1430f19 0x6c41564a49859a 0x3c40a58a2494ff 0x4e40a78a64944b) (w 0x28943a1844b139a 0x1554372868311d6 0x117c3fc899f0a1e 0xf941df83e30e3a)) (q (w 0x1ffc23687f707b2 0x28961f9845c8dcb 0x2a062188a6581e2 0x1c0c3c680c313d2) (w 0x125409c88f30c26 0x1d0c236848f086e 0x1f9c372848f0896 0x18d44f446e588da)))))))) (q (q (q (q (q (q (q (w 0x4e40788a5e8c6b 0x1254247844b0e86 0x28bc1e183c908be 0x11b451d87ef0dca) (w 0x13fe4a487d109fe 0x13fc372c5fb0fcd 0x175a08cc11911fe 0x1a0c51644ff9412)) (q (w 0x1fcc23583768fa3 0x296c1a548ff8fd6 0x13fe18e84fe945b 0x24a251dc41b0bcd) (w 0x91447c492984a2 0x297e16689ec91f3 0x1fb2541c3630d91 0x26042dc4a859436))) (q (q (w 0x1a8434186f50696 0x2a142474a878d56 0x10fc38487429513 0x292652d8a488e13) (w 0x10c43558a870fa1 0x18d4078845d07e6 0x1f9c3a180c3059a 0xfc44f981530f1a)) (q (w 0x4e43f587f306ee 0x124c24787ef0e12 0x2a22384c7fd11fe 0x2942384c70911fe) (w 0x28b23e8c5810a7e 0x1ffc4f0830d14fa 0x1252524c2cd1492 0x29243f34a5187b2)))) (q (q (q (w 0x14e44f74a4988ba 0x1d0a544c7eb14fb 0x105c221841f1492 0x1fac3f983770e12) (w 0x2852384c7fd11fe 0x25243844a158a1a 0x195c50882328e13 0x7bc163850f0c6e)) (q (w 0xd341a585d50352 0x19ec37f87e7062a 0x4e43d687f10c2e 0x146446e4a118b02) (w 0x23fc2494a8b8a36 0x1fcc1bb87090882 0x14e41f84a8d8fd6 0x156c5154a8f891e))) (q (q (w 0x123c54783f113de 0x28742f14a8f8882 0x1172548c59d143b 0x23ac4f48a9381e2) (w 0x17bc3a1878d0e1e 0x4e450685390a7e 0x1c2422087ef151a 0x1fac3f9837711fe)) (q (w 0x153c4f88a148e1f 0x5443fc87690fce 0xf6409c8a8f0ab6 0x171c15a88ff091e) (w 0x1c2422085c3099e 0x1b6c3f587f306ee 0x27bc20d86170cf6 0xddc47f8a8d0e1e))))) (q (q (q (q (w 0x178a387c7eb0fe6 0xc5446a48ff8b3a 0x1c3e4a4870e941b 0x169a50ac0ab1461) (w 0x9141824a31851e 0x2da547c0f1151b 0x2a5609581270136 0x28c62f18a310bd1)) (q (w 0xdda53cc7f314f1 0x1b5a242c483090a 0x10744eb4a978c1a 0x16da54cca3113af) (w 0x2a6e26e85570352 0x15e228ec6d50a39 0x1b4305459b8b36 0xed41eb4a9d8d1a))) (q (q (w 0x6c3054a9f8772 0xff434f83d70086 0x2a8621784330122 0x1fd2551c3c3075d) (w 0xa5c5264aa58a7e 0xad405d856f048a 0xf5c02183a4949b 0xef41da84f8874b)) (q (w 0x29365268430876b 0x117a553c60d0d95 0x1182554c10d075a 0xc12555c10d075a) (w 0xa3c2d54aad8212 0xc1c1438270955f 0x4141834ab18616 0x2ad633d834e9567)))) (q (q (q (w 0x2ade22f80a90809 0xdc423683a71356 0x1ff454487d0874f 0x146418d85d48fa3) (w 0x1adc35c878b0c1a 0x15ac2b7849f0496 0xf5c54d837d084e 0x10dc21f87430922)) (q (w 0x16043d687e90fe2 0x1a644b287d1084f 0x1c3437486f7125e 0x1fe43858a0711e6) (w 0x1fbc22c839f1512 0x1da2248c4f30ffa 0x1604232847109fe 0x297c3f344ff8ffa))) (q (q (w 0x123c21b84490e86 0x1ff43f987eb138e 0x293446d47d186da 0x24bc34c8965084e) (w 0x1c3449086e90dee 0x1fe43858a0711e6 0x2a422f839f0fa2 0x13fc24883f3080a)) (q (w 0x1fbc1d3870906da 0x1ff43ff87fb0b02 0x271c24a442789e6 0x1fac1b88a110923) (w 0x1c2227fc7fd0fe6 0x1fdc3fd84ff0fa2 0x175418a87e689ff 0x160427f87f90a1e)))))) (q (q (q (q (q (w 0x281c49787fd0ff6 0x11c450c44ff8fee 0x1fec2c084ff08ca 0x109c503892f0ffa) (w 0x267a213c7e50ffe 0xd2c1a682cd0d4a 0x1ff409c87e7062a 0x8bc165871089ff)) (q (w 0x13fe27f89d48e13 0x112418a868b0695 0x271c09c848f0fce 0x1ff43f987eb0922) (w 0x17bc34184ff06da 0x13d417944ff8232 0x13642bc84c1048a 0x14ec3fa84a706fa))) (q (q (w 0x16342c5868d0c1a 0x175c28b85150afe 0x185435f892f0bb2 0x1fdc2f7870b140e) (w 0x1fa43f887eb0a72 0xe143f787fd0f5a 0x1da418e84650232 0x1ffc21384ff08e2)) (q (w 0x294c3fa44f58fca 0xd8c35b84a30a7e 0x17642eb85190b16 0x1c042798a07125e) (w 0x1da418e84f50ff2 0x1fc427f846508e2 0x1fbc3ff87fd0fd2 0x4641c285610fca)))) (q (q (q (w 0x14342af4427884e 0x25341a082190baa 0x53c26787690fce 0x10dc22785b511b6) (w 0x1fac248848f0272 0xdc43fe85810fe6 0x1c2c37b870f07c6 0x1c3c2368a07125e)) (q (w 0x1f443fd44f58ff6 0x1a2e51985d689ff 0x13fc380c46508e2 0x13d43fe87fb0b02) (w 0x13d6503892f0ffe 0x1fd4490837d085d 0x27bc29d83f30e16 0x1fac24784370a72))) (q (q (w 0x13fe08c83e906d6 0xdf452183f3085d 0x10dc29d87f5094e 0xdb43f787f30fd6) (w 0x27c42d885d68fa3 0xfcc21787e712a6 0x1fd4253837d1486 0x1f4424b81390a76)) (q (w 0x281c3418921125e 0x1da429c85ef0e16 0x1fac27f846508e2 0x1fbc3ff87fd0fe6) (w 0x13d408c83e906da 0x113c0a78a32894f 0x101227ac495091e 0xefc22c845f0216))))) (q (q (q (q (w 0x1fdc28785d509ea 0x1fec2c0846d074e 0x1c3c1b887fd0ffe 0x1fe4503892f084e) (w 0xfcc52444f5894e 0x11244f68743149a 0x1ba4490848f086e 0x24bc38085810e16)) (q (w 0x13fe3ff8581140e 0x10142d8c0ab14b1 0x1c1429f89ef0e03 0x1c161b6836b0fd6) (w 0x1e2c1fa8a4d0b05 0xc9c28c81691516 0x175c2e9876903e2 0x2a6c382846508e2))) (q (q (w 0x1fc427f83d907d6 0x1fe43f787ad0fd2 0x1c2c37b86e91242 0x1c344b28a07125e) (w 0xe143ff87fb0b02 0x109c27a836d0b46 0x1842193c7fd094e 0x27c41a587690b9e)) (q (w 0x1ff43f382cd11b6 0x1d0c09c85ef0d06 0x1f9a213c4370892 0xfac50944f594ce) (w 0x109c2c1c48f09ff 0x129c3fc87ff13aa 0x2912213c3270232 0x1f9c2d1c76912a6)))) (q (q (q (w 0x1ff424b84490e86 0xc9c08c85ef0d06 0x13d2308c42708e2 0x1c743b487e70292) (w 0x1a0c30883eb09eb 0x46425387f90bde 0xc9e2138471064e 0x1f9c27a85a30d49)) (q (w 0x1a0c3fe8471064e 0x109c25387f90bde 0xb2c1178348864f 0x175c2c6858b1516) (w 0x14642a744278bb2 0xf8c38744a787b6 0x117a27ac48f07d2 0xdc451845a3873e))) (q (q (w 0x275424a870f0792 0x1162308c32708de 0x1c161e186a5956e 0x1c3c1b883271462) (w 0x117a4cfc5830fa3 0x2c05489ab875e 0x2782508c9ef080a 0xd2c50cc57f061a)) (q (w 0x17bc34182cd11b6 0x4e419387fd0fce 0x30c54086349467 0x1f9c1668a870f1a) (w 0x11243a183270272 0x18444cf84370fa2 0xc9c23787ef0ffa 0x46423789d48c23))))))) (q (q (q (q (q (q (w 0xab231ac3270c22 0x26405c47d184ce 0xd2a04cc0ed01de 0x4624c0c8db1302) (w 0x1d0a4cfc6110b06 0x267c21b84491466 0x11bc31a86110232 0x18343784327864e)) (q (w 0x18d615a834a8c23 0x267e31c864d03a1 0x25fa519c52b0bc5 0x117422f83f3073e) (w 0xac4142827292ff 0x32421a4a458566 0x11141bb4a4987f2 0xf1c4674445889a))) (q (q (w 0x13a44db43c7883a 0x13944db444d86da 0x293618a834a919f 0x1712529c3150699) (w 0x291a52cc59f05ae 0xccc2f44a5f8d92 0x29c1384a678a52 0x1fe2540c303060e)) (q (w 0x2a1e26784e90a9e 0x26da254c53f0951 0x1c3a544c36d072a 0x123c3f98a891402) (w 0x1762500c3270f1a 0x1f9c192894d0a96 0x152e09c86170dfe 0x1b4039860b0d29)))) (q (q (q (w 0x1fbc1be8a49074a 0x133c3fc84a70a96 0x2a244db844d092e 0x11943ff87ad0fd2) (w 0x185c36d84710ed2 0x1fec47987030d32 0x11b438788cf0fea 0x1fcc1938a0108d6)) (q (w 0x73a467c78d09e6 0x2a1a54dc6050c86 0x125c3fc854b0a1e 0x1fdc54489b7089a) (w 0x11c43b484650ffe 0x11b438786170db6 0x1fcc1938a0108d6 0x11bc51e444d919e))) (q (q (w 0x13fc387454b889a 0x1134237848f0a96 0x1c2c374856a889b 0xfd41fc8a9c89ff) (w 0x27d4218837f06f6 0x1fa43f8878d0186 0x1d0c1d884370f5a 0x26d447987030896)) (q (w 0x11343f787eb0fe6 0xaca226c7fb064e 0xb5c2e3454b84ca 0x233e14785a88e1f) (w 0x16a24fac4e7143d 0x1c3a500c4ef02da 0x764181470f8b2e 0x18d41574a3d84ce))))) (q (q (q (q (w 0x2a1e201857c8c6b 0x4da544c2010bcd 0x35c5354a9d8182 0x2ade133830494d7) (w 0x2ae62cb82630af5 0x202552c37d1549 0x14b42f24abb80b2 0x19ec4f887e6957b)) (q (w 0x11c455fc7690c2e 0x1ffc24b848f0272 0x111c2e382b5072a 0x2b06193844d0232) (w 0x11c430b86ff0d15 0x111c560857f091e 0x113408c83950ffe 0x99c510468b864e))) (q (q (w 0x1f9c4a9867c9583 0x9ec06588f492a7 0x7431c81890c16 0x128c26084c709aa) (w 0x14fc32586470fea 0xe9402186930d2a 0x1fdc3f78aa507ae 0x175c28c851b0a1e)) (q (w 0x1bfc34c86bf0ba6 0x1fc430b88f30e16 0x1ffc2b087ad0fd2 0x172415a85c30afe) (w 0x113408c84470d16 0x5444a943a5864e 0xf7c38e84970272 0x15fc3ff83a507b2)))) (q (q (q (w 0x1a2c2e482b50b86 0xc9c2268119088e 0x1f8c06088f4874b 0x1f94182824504ce) (w 0x1d0c3f3867d062a 0x53c08d811f0f1a 0x4e455f8139089a 0x15fc15a84f51222)) (q (w 0x1fe427485c30b92 0x113408c8447074a 0x160a08dc7ff064e 0x464223811b08ca) (w 0x181208dc327089a 0x123a08fc4a30c7a 0x170c1ca83a588de 0x113408c84470b26))) (q (q (w 0x195a08dc11b064e 0x26f2119c2330c6e 0xdda193c36d0b3a 0xe542e1444d9522) (w 0x245447f837689eb 0xddc2938a308b07 0x8ac117860c8c8f 0x13640bf84c28c97)) (q (w 0x19f613c82588caf 0x1a2e1b186ef0b1d 0x15da308c6110b1d 0x9ac18546938b2a) (w 0x1bbe0e684fc8d2b 0x1c761b8852b1461 0x179c2f183c91365 0x1eb61b885348e87)))))) (q (q (q (q (q (w 0x1f8e4da846d0d49 0xab2323c9150c8d 0x176c2e147e5848a 0x46e08d87ec8fe3) (w 0x170a3fac59f0b8d 0x24523fbc5e3078e 0x254e24b8495088e 0x26ce2f98a1b0ff1)) (q (w 0x27ba50dc61505ed 0x14ac2918377082e 0x29e411f8a128a47 0x17ec3fc855f03f6) (w 0x178c2cf85bd0fce 0x46435283c30bd2 0x1fac22389b50882 0x29543ff846f0fe6))) (q (q (w 0x2a62509c11b0fda 0x1fcc3f581190a46 0x284c52e452388de 0xefc3524a138236) (w 0x1fe252ec9b50882 0x29743fe85230bee 0x11bc50983930232 0x1fcc3f58a550ffe)) (q (w 0x11bc53045238236 0x284e291811b091e 0x1ffa52ac2550bf9 0x284c3f6811b1366) (w 0x46c37287f88fff 0x16742ae85828dcb 0x1b944e383e307d2 0x148c3f987eb0ffe)))) (q (q (q (w 0x2a143fc43e99426 0xfa43fe8a130bee 0x107c2d4411b8236 0x16342c58a8a87d3) (w 0x1b961e2805c8a47 0x1fae01480a502bd 0x1fce302864303a5 0x20623fec1db060d)) (q (w 0x77418547ff859a 0x136c26e8a8a9367 0x297603b88089427 0x298607c80fb0c15) (w 0x29e616383210695 0xc841a582810bad 0x86c10f8604950b 0x11fc23d83769523))) (q (q (w 0xc3c162834a954b 0x86c10f8168957f 0xc1c143830a9587 0x2b1e033871e958b) (w 0x203c008800d0f65 0x105c2bb47b3800e 0x19c4044ac9883e 0x2b3614385e69597)) (q (w 0x2b3e22f80a908b1 0xc123d9c80f0f65 0x134453a426b84d6 0x165c2bc4a75844a) (w 0x29c181459784c6 0x7fc02e4ad1860e 0x1172569c123024a 0x9442b64ad5922a))))) (q (q (q (q (w 0x26dc50089bc95af 0x28061448270936f 0x2b661bb841d08b9 0x17b62f682bd1309) (w 0x7ec4c2c287067d 0x2b76154830a95b7 0x15f42bb828904d9 0x2b8610c821695bf)) (q (w 0x2ac2571c1e712d9 0x279456c4ae583b6 0x6140be896c95b3 0x15fc2ff8550830b) (w 0x17fe2e485c7099e 0x1812573c9611151 0x1b9c2b746438c86 0x2bae32a821095d3))) (q (q (w 0x295a576c2510535 0x12bc4b64aef844a 0x8241794af186b2 0x278c14582e295e7) (w 0x177c4674af58b8e 0x2bde1118a528bbf 0x1f9257cc3d90aa9 0x185410882f302f2)) (q (w 0x28ec56a47e58caa 0x11ce4cc836d08e6 0xc66123831905e5 0x15b251dc52f0bd1) (w 0x164c4ff4afb893a 0x142c17d826c95fb 0x178c2f283c1050e 0xbec28543c18a4e)))) (q (q (q (w 0x11462f185e508a2 0x117a4c3c5e1130d 0x140c4c385e705fa 0x171448084510a02) (w 0xf041ae83770732 0x164c2bc85770156 0x114413643c19592 0x2ac1e081750976)) (q (w 0xf062c985790aee 0x1f5429483330bc9 0x170c48082850972 0x2ac1e085c713c6) (w 0x164c2bc857706ba 0x1c8403387908783 0x1dc38b44519046 0x194394450180d2))) (q (q (w 0x46a280c5010f32 0xf7c2ab45039292 0x252606884309203 0x1fbc4c3c0770f35) (w 0x1e6407b87749593 0x3dc3c04aff9046 0x2312580c82f0f4a 0x17cc2a74b038bf6)) (q (w 0x2c1e2808502960b 0x17ba584c2251075 0x2c2e18a8995932a 0x2c3641d80770f25) (w 0x73e0e786090c9d 0x229400680070d5d 0x2c463cf8010961f 0x1e7c00680070cf1))))))))) (q (q (q (q (q (q (q (q (w 0x150c0cf4b119622 0x108c2d3419f842e 0x1ee2589c5e90bca 0x2104003800d0022) (w 0x65c06b82b2962b 0x15e436f86c0962f 0x210c1be883c8d83 0x2c6e14583029633)) (q (w 0x169a58ec3331501 0x2a242f14997932e 0x2c6e1428b1a9513 0x2c7e0db81b3042d) (w 0xaca2d2c9970b49 0x1bec2bc499782be 0x183435c84a09643 0x118c4f283ae9647))) (q (q (w 0x2c9e4ce8880964b 0x2ca629c853b0de5 0x2022595c5930bc9 0x12744084b2d86fa) (w 0x21c1e5805e965f 0xf3429a40818102 0x2cc628787a2810f 0x21e2f280870bcd)) (q (w 0x2c7a599c4370925 0x64410b4b1f85f6 0xfac1bb4191846e 0xe6451a4b3587ca) (w 0x28da59bc5c50b8e 0x2cdc2d4841f06da 0x9fc1dc896a946f 0x174c2a781ed0352)))) (q (q (q (w 0x25ae2f985510baa 0x89459cc4d10aa1 0x8f411f8b109677 0x2cfe48a85e8967b) (w 0x13c2087c053021d 0x1792278c55f0a76 0x157a5a0c59f065e 0x27742e485db036e)) (q (w 0x1e5c48a893d088e 0x13ac2a385cd0f3e 0x27764e3848e927b 0x278a5a1c7971421) (w 0x1e7c3cb89dd0b3a 0x167c2e14b45927a 0xa2c48a85e6968f 0x13a42cf879f0f2e))) (q (q (w 0x2c442cf8b470b8e 0x1f744da4b45968a 0x13a42de879f0f2e 0xa2c2e247dd968a) (w 0x26d25a4c59f168f 0x1e5c3cf8b4b8a56 0x2d262cf8b490bca 0x2d145a4893d1621)) (q (w 0x2d2c2f1493d8fba 0x2d0a5a4c79f0f2e 0x2d0e29c855f0a56 0x1e345a18b3d0a01) (w 0x2d242c9859d0a7a 0x2d262ce89c69687 0x1e341bb83e70a01 0xe4c29e855913ae))))) (q (q (q (q (w 0x2d143cf87971686 0x179a2acc93d0fba 0x24f42ac859f168e 0x25643d045598fba) (w 0xfb61f683768f1b 0x1b8a3eec10908b9 0x13ea371c5f30a1e 0xce42f5493d8392)) (q (w 0x238438649d7890a 0x10fc3a248e1893a 0x2ac1394b439032 0xfc25a2c2890aea) (w 0x9ca5a3c36d06e2 0x9ce15882ad0146 0xdc423c85350bd5 0xe5e1cb803a969b))) (q (q (w 0x24421e8c3d100b9 0x14025a7c36b13f2 0x4ec54e4b5187de 0x2d4e027805e953b) (w 0x3ba485c4711215 0x2b2c38f4b558166 0x16862d083769597 0x1bea255c35f0955)) (q (w 0xd743f546fb86be 0x177e21185de8fd7 0x14da372c04f0dc9 0x12e451a45378976) (w 0x294e2fa8a52946b 0x1f524d4c5f31351 0x17c433947d58022 0x268e2f989a28ce7)))) (q (q (q (w 0x29224a4c4891291 0x17c453c44898912 0x29e60ae8af09493 0x27ba578c5f71675) (w 0x256c5214b3b922e 0xc9e1ba832692b7 0x73a345c4b50d15 0xdd423941cf82b2)) (q (w 0x290e4b08b3688e7 0x23924ebc17313ad 0x17c44f648e58bee 0x2a2e2598a8a93db) (w 0x2a12509c4b11425 0x12cc2914a858bea 0x6160ab81848a47 0x28424ecc4b113b1))) (q (q (w 0x11043f14a11922e 0x2b664cc8ad88fc7 0x17fa3e6c5f10f99 0x5dc3ea45ff8be6) (w 0x129e2f984a68fab 0x2b9257bc5f515ed 0x17ec5774ae58016 0x28362fa8a0c95df)) (q (w 0x29d2585c5f51615 0x7e429a4a758bf6 0x180c30c8078966f 0x1b7c2d5857880f3) (w 0x186624e84c28b57 0x2d5e442837d116d 0x15f25acc1991485 0x2d6415840a98152)))))) (q (q (q (q (q (w 0x18dc33582ce96b3 0x19ae2328a50859f 0x294645b84d11195 0x137a5adc6450311) (w 0x132c2bc4aa7954e 0x2d7e27185c496bb 0x2d862e28289055d 0x2d8e45984d1118d)) (q (w 0x2d9645784d11179 0x1c00680110d69 0x160444a46b59152 0xfcc0564b679122) (w 0x2dae050830496d3 0x1b02513ca270609 0x14b42f446c184ce 0x16ac0ca86f296db))) (q (q (w 0x2af25b7c2670fa2 0x17a22d2c52d0b4a 0xa8c1814b7188de 0x440b24b73842e) (w 0x2dd625b8007001a 0x57a5bbc25d0fa9 0x106c2d44b798022 0x1cdc1ef88808837)) (q (w 0x23142c088c096f7 0x2dfe0f38a9a96fb 0x206233ac63b0ce9 0x2d0c4054b818b02) (w 0x2e0e21189b69687 0x182a5c2c4d10b6d 0x117a07ac0f501e6 0xcc45bb4b878212)))) (q (q (q (w 0x142a5c4c30b060e 0x99c18144a98952 0x2e36050830a9717 0x99c3e88029055d) (w 0x64c5bb82ae971f 0x1eb42d340298052 0x15b23d6c0871626 0xe4c2e4478d8f1a)) (q (w 0x6e410b4b91872a 0x2e5622580d89727 0x2e5e133825d0b51 0x2e663d681fd1625) (w 0xab25cdc63716b5 0x28243394b9d8332 0xdf43cc46738be2 0x2a861be8aa09413))) (q (q (w 0x17225cfc53f0f45 0x16d25d0c5c507d2 0x17c45458a130876 0x2e96128829c9747) (w 0x2b425d3c32f0609 0x1c0b04ba983aa 0x1c3e04bab8022 0x2eb643c8011001a)) (q (w 0x2ebe43d81831011 0x17125d8c0690029 0x12342f14bb38b26 0x12f45a44bb58b86) (w 0xa6a5a4c55f176a 0x12740c1893d131e 0x1034541498f84a2 0xe2c0d684e1076e))))) (q (q (q (q (w 0x131c27e85710ada 0x7244c782110986 0x1b3c46f8653093a 0xa6c33086e70cca) (w 0x1d42332c18304a2 0x20924c7c0d10182 0x2a0e3a387910186 0x263c3a280c31015)) (q (w 0x2ede0068014976b 0x3400880070d11 0x445874bb99132 0x2bae57585ee961f) (w 0x2eee40c81831169 0x2ef639c80650f51 0xa7a5dfc5f30e19 0x1045714bc181a2))) (q (q (w 0x3dc54e4ae38422 0x2f16112834c9787 0x2f1e15e81430695 0x5a25e4c24f0541) (w 0x2f2e25a81a50502 0x1e6c24580f711a1 0x12f425c85c2979b 0x26841138846979f)) (q (w 0x22fc3888844844f 0x17ec2fc88c297a3 0x2f56287893c97a7 0x2f5e3ab81430f41) (w 0x256a538c2bf14e1 0x2f661af835d06d2 0x113a5edc2670af5 0x14240f04bdd883e)))) (q (q (q (w 0x5c41724bdf8df6 0x17cc1ef86e085cb 0x202c5da892897c3 0x80c0fe80849253) (w 0x7f62328126810b 0x298a471c8e30b6d 0x1040e94a638642 0x2f9632586f097c7)) (q (w 0x163a5f1cbe30421 0x9ca5f2c28117ca 0x1adc2504be78ac2 0x16042c68b2297d3) (w 0x84400e818c9647 0x2fae010818a831b 0x2fb616082b90c19 0x1f124c3c98710e9))) (q (q (w 0x16bc2ea4bef831e 0x173c2a84bf18aa2 0x18fc0c64bf38b6e 0x60c261418d8c0a) (w 0x2fde36784fa97eb 0x171a5fcc0fb0bf9 0x18e428e4bfb8896 0x18e62a0888c8a3b)) (q (w 0x2ff62878bf7177d 0x185a50dca1b0bdd 0x300637f8bff8916 0x30162878c038baa) (w 0x2c2a603c53d111e 0x4d417a4c098916 0x197c3368617174a 0x224412883150bea))))))) (q (q (q (q (q (q (w 0x124c23d8b34826b 0x29bc4fc8c0b892e 0x4fc3958777181b 0x1d44607c139028a) (w 0x304633d8bc70696 0x301a609c53d111d 0x17d437985790afe 0x150c279883d062a)) (q (w 0x4d46084c078c72 0xc542fa88551112 0x161c34e83fa826b 0x3e42b685710c76) (w 0x2c2c46886e7038a 0x122c18a85f5140e 0x127409a82bb056e 0x20f43e188871116))) (q (q (w 0x202c44882510f36 0x19ec096834a826b 0x1a7630b88d111ea 0x20f418a85f50916) (w 0x202c44882510f36 0x250c2bf8c049617 0x1d4422585c90b8e 0x2c2c15a892b057a)) (q (w 0x18e46038135097e 0x20f418a85f51016 0x22246074135904a 0x250e0a1875110aa) (w 0x2342602c2311201 0x5e410b4c078916 0x2f1a608c2a1181f 0x1d445da82bd123a)))) (q (q (q (w 0x8a44b6491d9016 0xd3406382bb056e 0x184c33d81370696 0x19c4336806300c2) (w 0x19c618a85f505ea 0x1cac33880f11215 0x22244438853181a 0x125a338c8550f86)) (q (w 0x3342fe4c15966a 0xc542fa891c982f 0x175c23289dc9833 0x8c42bf8595111e) (w 0x54c225872b0b8e 0xd2c1a682b51256 0xbd4336867b0dfe 0x30640a7877701ee))) (q (q (w 0x91442a88890272 0x20f418a85f5026a 0x19c260dc8250f36 0x28e2338c79b0916) (w 0x112c24985c708ca 0x1bfc1a582b51256 0x3dc17a866d0cf6 0x91440586710eee)) (q (w 0x20f418a85f5026a 0x250c60d88250f36 0x209460c879b107a 0x1e6c41e8135048a) (w 0xe740a9803a8cdb 0x112c07580e90b96 0x28c04e816d0512 0x247415a892b000a))))) (q (q (q (q (w 0x19b4585827504de 0x17d409a82450f36 0xee412883d062a 0x3a619b83390f89) (w 0x19ea075c5431115 0xe761a5813597fe 0x29c2336c4d111c5 0x19b2338c5f90916)) (q (w 0x222c2bf88931256 0x1bec2a18b211276 0x122c29e888f0bf6 0x20f401d889510aa) (w 0x238e2458a9c8cdb 0x23d248ec5fb1825 0x27e251cca0305d6 0x149c3794a9d8792))) (q (q (w 0x28e452d8bc69617 0x202c3a882bd176a 0x103620685909473 0x124a2c8c63f0c09) (w 0x334150463f8896 0x181444585fd030e 0x3ec17981e50a86 0x19bc33482b701f2)) (q (w 0x17bc46a869d11a2 0x1f0c4438853140e 0x30660d0889104a2 0x112c17084eb0b95) (w 0x17e42fd8893111e 0x3a42f345cb9832 0x28942b745cb8b96 0x281c46886e701e2)))) (q (q (q (w 0x15fc405889104a2 0x122c3cd85cb123a 0x202c01d8895107a 0x127407545cb904a) (w 0x281c373856d0c72 0x224412885e70afe 0x225448e830d1016 0x172c412883d0076)) (q (w 0x2f32075c66d0916 0xc4c405889104a2 0xfbc24c4a25907a 0x21d4033872b02a6) (w 0x17ec449888f0896 0x1ddc5128c198bf2 0x19b43cd883d01d6 0x105405740eb904a))) (q (q (w 0x2094495869c815f 0x1056122883d1016 0x11142bb84e71615 0xb844f180ab1766) (w 0x179c19b80e904da 0x172c20a8593145e 0x225442a88890916 0x3a601d80eb0f36)) (q (w 0x20f4495890711a1 0x8044dc433781ee 0xcdc2c98a2f0bce 0x22540748777144a) (w 0xec07582450f36 0x1e6c41e8c19104a 0x17ac0a683d081d3 0x5c414481250252)))))) (q (q (q (q (q (w 0x9bc00580a7013a 0x80c1e8426f84ea 0x494094814d0407 0x2b7c00580a7013a) (w 0x179c2f48573168a 0xc34189877704de 0x225441280eb01d2 0x2242074c83d0076)) (q (w 0x209412282510cda 0x17b451c40eb9016 0x24743a8880b176a 0x544101426f8f36) (w 0x29c04e81250252 0x15cc5a28adf0016 0x225433685e70bd2 0x9bc1898777061a))) (q (q (w 0xec07580e9107a 0x2a4c494409d904a 0x15fc2b783f30916 0x2e9433086e70bce) (w 0x9bc186809d1122 0x3a43a88bb5057a 0xec44a880b104a 0x276075879b107a)) (q (w 0x272074c4810eed 0xee01d889508de 0x167404ecb350931 0x250c01d40eb8896) (w 0x124a01dc83d0f36 0x4aa101c4910882 0x110c59a412b8842 0x179a137c493092a)))) (q (q (q (w 0x94446842758b26 0xf462fb8b84866f 0x283220ac48b1785 0x261c3f74421844a) (w 0x138201dc03b088b 0x138626184c70716 0x29e22b7c1330541 0x2fe22b9c18102f6)) (q (w 0x5ec30285cb81f2 0xc642b7831b0302 0x185433482f905e6 0x31c60b431b8bde) (w 0x198623689b48bdb 0x2442336c1c91329 0x26d424b469d936a 0x125c23f89b491a3))) (q (q (w 0x10342b8447f892a 0x1bc424f840d8ada 0x18f6302860d0c7a 0x5a424f85850ad9) (w 0x1ac30446b78d6e 0x704108490780e2 0x9b6055826c923b 0x137a494c5990bcd)) (q (w 0x7c42aa8551071e 0xfbc53644df83da 0x265624085e8930f 0x5a24dccbb50f35) (w 0x2a7454c4a25920e 0x28e623784950926 0xc3418980e904e9 0x2a4e48a849281d3))))) (q (q (q (q (w 0x2a7629f84ab0999 0x2c2e16b82db0f89 0x19f21f6c3e707d9 0x19f617b82f30126) (w 0x28de5218289146d 0x1212521cbef04e5 0x19045d982750732 0x13bc1cc85c6890b)) (q (w 0x21a52cca590b3e 0x2d160b8859f050e 0xd2a2cdc25f0b35 0x2a5c2904bc38cfa) (w 0x2fbe1db8520952f 0x14825fcc22511a9 0x13f430683b70dae 0x167c0434c17927a))) (q (q (w 0x23a626888e89833 0x127450386cd09f9 0x307636584e09837 0xa2c1564c1f8c1a) (w 0x11c45364287850e 0x30864838ac294db 0x14b44da8b0b1281 0x308e42a88890a56)) (q (w 0x17e426887bd1671 0xec5858a428f7b 0x91405d86349487 0x1fba31aca030cf6) (w 0xc542fa854317f2 0x11942d14b0b904a 0xbdc33980f11836 0x86c33d86151786)))) (q (q (q (w 0x185c2f781c9043e 0x1fbc445888d141a 0x221c29e853b0a72 0xc542fa803b0526) (w 0x19aa2d1c893104a 0x1d444d186e302a6 0xd2c2a082cd111a 0x19ec37f87ef0e56)) (q (w 0x283430b84210462 0x223c585888b09a2 0x209418a85f50b46 0x22542458893107a) (w 0x19ae29e84448b47 0xac2585c9b50925 0x198424b4bc38176 0x11ac2494661892a))) (q (q (w 0x19841f28b35136a 0x21d42a08ac88cc3 0x2094506883c9593 0x129c2344c1b912a) (w 0x2ec26786ad13fa 0xa045ac85c50c96 0x268c2ea84130afe 0x17bc36d86ff11d6)) (q (w 0x143c18a85f50c2e 0xf944da44a7856a 0x296c253834a96b3 0x17d401d87c3110e) (w 0x2b244468875062a 0x8943f78895104a 0x223c41e8c1b0b46 0x129e245879b0cd6)))))))) (q (q (q (q (q (q (q (w 0x1b6c18689931671 0x223c445861711aa 0x224c2fc853d0a86 0x20f4253846f088a) (w 0x9be0a9826e8b47 0xb341a58a190b6d 0x19ec37a826f0ea2 0x8c426886170e56)) (q (w 0x14f42a1888f1116 0x17e423788551112 0x20f42d184451126 0x1b4427e45a3894e) (w 0x1a942e0839f0fca 0x22442ce849d13ba 0x28bc2f181c9061a 0x1fbc445888d0bd2))) (q (q (w 0x14f429d85391846 0xec41288551112 0x17ec46a466b88de 0x28442978a428da3) (w 0x27842f4859d0b3e 0x1504368830d01d2 0x223c237883d104a 0x111425385a30cd6)) (q (w 0x156c2de848e81d3 0x21546118b490bc6 0x185c31a8bcc8a5f 0x1e6c07b83130076) (w 0x19840a88777104a 0x223c2fd82310e56 0x168c07482190a5e 0xec42a888908de)))) (q (q (q (w 0x3a624584a7107a 0x11fa253c9430f35 0x20f2297c47b138e 0x3a607484a7894e) (w 0x96a2d1c2bf0ed5 0x19c41d425b8cba 0x1976111897a8c6b 0x265a330c1db1565)) (q (w 0x5dc0088007001a 0x2a3c14e466b96ee 0xc2c0fa833e8da3 0x188c07f47e5860a) (w 0x1dc44246238c06 0x220a412c7ab0fdf 0x1dc3ba494380ee 0x264e539808292f7))) (q (q (w 0x265e1a983570869 0x96e0ad809304b5 0xaec50cc22d069d 0xcae33a832a9487) (w 0x19d6183804d0251 0x25e252dc3250ee9 0xadc3024a7386fa 0x1b403986229567)) (q (w 0x2d2627685c89593 0x1e4c31ac6350e45 0x306e0328714979b 0x308e38a80670ee9) (w 0x309644080670e6d 0x259a613c423172d 0x1e3a614c6170cf6 0x1dc43f4c2b94ba))))) (q (q (q (q (w 0x25d43ff8744985b 0x25d44d287488fff 0x2ed4062873e92eb 0x26be4d78722934b) (w 0x30be44080770f4d 0x2eae0bb800d1755 0x167e2cf82df0b8d 0xabc16c82d50cd5)) (q (w 0x60c1be88e08cd7 0x30ce03b88509863 0x2c3a513ca270605 0x1dc5d64b0f914a) (w 0x30de1998b6c986b 0x30e639c82bf0e3d 0x28b261dc0770f49 0x141c5514a2d857e))) (q (q (w 0x57c156450780aa 0x30f603b87c09547 0x2e261fc2251619 0x231204dc09b084a) (w 0x1ea205cc781064a 0x19aa516c78f145a 0x1dc3c84c4196ee 0x2bfc5014c439046)) (q (w 0x1dc4114c4580ee 0xce619c8b6c988f 0x2e9a271c4e30b91 0x1f025b6c00d16ee) (w 0x2eda5d3c10d0216 0x171a5dbc0070022 0x58c5514c498b3a 0x25de4bb88bc9547)))) (q (q (q (w 0x19aa625c3331479 0xe3c345466b84ce 0x17e41128a708d17 0x2fe62fd8bf894e3) (w 0x131a626cb970b8d 0x266c2e44c4f86fa 0x314602086089337 0x314e198832d1621)) (q (w 0x315643e850f10fd 0x220a2d1c5a30f09 0x1ad262bc809057e 0x1aca3d9c7b3057e) (w 0x1ace00680070022 0x3400380110d61 0x227c43288dc8023 0x7fc09148dd8fa6))) (q (q (w 0x2bcc5764c59867a 0x2c343f34af384a2 0xb4e31982d298b7 0x18ce1cf846508c1) (w 0xfa262ec3f50d0d 0x2d862e485c516c2 0x18620f9c1f31755 0x30ec43f4c5f8306)) (q (w 0x318603b87a09877 0x20ca631c0690e61 0x3196415882f170a 0x1eaa633c28f0af1) (w 0x1c52634c73b00ce 0x1c4a635c72101ee 0x22840084c6d80ca 0x31be1be88b08023)))))) (q (q (q (q (q (w 0x2eda638c2d70fe9 0x2bfc4f44bb78e5e 0x31544424c738e9e 0x9ce143827298eb) (w 0x22544498b670bad 0x31de3ea893a96cf 0x230263cc07710f5 0x22fa63dc8c513da)) (q (w 0x230a63ec8350392 0x1c5bc4c7b98f6 0x1aa2006c00d02ee 0x8740b4417789a2) (w 0x28f437986c096f3 0x22e45be8afa98ff 0x19c39c4b7d9182 0x12744bf4c819106))) (q (q (w 0x320e2878a0a92ff 0x1aca02bc05703f9 0xf2404241fd8ef6 0x26a042c5330a62) (w 0x81c113409b8522 0xa460ab8bca844f 0x3012299c2931349 0x28c5b546b38bf6)) (q (w 0xd961b28b4e8147 0x2ce2478c5fb11e1 0x11e438349a58bee 0x1c1e2588aa688f3) (w 0x2a6a2d2c1710b49 0x5645bf4a9b82b2 0x2c8e0ae8b22954f 0x303228ec4b30a39)))) (q (q (q (w 0x12cc54b4b39829a 0x59e0b384de952f 0x30c226fc15b1389 0x115418349c5890e) (w 0x2d3e0b68b6e88ab 0x109a51bc961146d 0xdbc1b244278bf6 0x11e62cc847886cb)) (q (w 0x19722ccc4b51645 0x17cc370465d8bf2 0x121e2438aa08dc3 0x2a864618b7d1161) (w 0x101420c83711355 0x28243d04419964a 0x2826033874e9357 0x15da591c0c313f9))) (q (q (w 0x249c2274b6b86ba 0x27b45284927892e 0x4ac2494b6f8d52 0x4ec3c0412b88f6) (w 0x239c352447b8f4a 0x27e424b48e7892a 0x9bc235846d166a 0x2dfe06b80e496fb)) (q (w 0x2f2e24984430921 0x214a602c50f1349 0x81c2a24997932e 0x30c62378494981b) (w 0x58a642c46f123d 0x2dbc5b14c8784ca 0x3dc4f44b6f8d52 0x2c044f487a49913))))) (q (q (q (q (w 0x46a645c88f0eb6 0xe5c077411b8a7a 0x2dbc63d40ef892e 0x1df459187a0872f) (w 0x222e445882b0eae 0x1cc223dc47b0eb5 0x19c39a4b2380ce 0x25ae545896a96df)) (q (w 0x1fe263dc0670f4d 0x3dc17a4c8d9876 0x288218ec31d191f 0x31cc3cc4a7f94fe) (w 0x30fe61f821098e7 0x16ac3e8821513f5 0x99c37d8b210d82 0x27044e54c9197b2))) (q (q (w 0x1b045514c9384ce 0x291264acbd902ca 0x152a64bc2b30156 0xccc5b6454b9382) (w 0x75c5b649c1860e 0x9940b049c19382 0x1d8a5b6c307060a 0x9941854c99820a)) (q (w 0x11dc22e4c9b83ba 0x5a400d8c50993b 0x327e23b878498a3 0x15c2543c269150d) (w 0x152a650c15b02ba 0x2384422454b84ca 0x2862651c8431092 0x28542be4a198596)))) (q (q (q (w 0x19ec4c0426984d2 0x1ff45b646178c2e 0x25fe4bf88448ffb 0x2b324afc0ab12bd) (w 0x25fc42449818512 0x2c6441d497f9086 0x2c660f28258959b 0x3172054c0a70151)) (q (w 0x1b045c74b6d87f2 0x32960a1874e98bb 0x329e1b58527147d 0x1c12654c1db0615) (w 0x43422f470586e2 0x150c28143a98752 0x14ce29989b89957 0x23f24dccb831379))) (q (q (w 0xffc59d4b838306 0x10fc3a74cad86e2 0x32c619289a2995f 0x5d40b782e312c1) (w 0x223c65888949967 0xeba65ac777111a 0x219c1bb4cb7877e 0x1be46564cb99142)) (q (w 0xd740098ade9977 0x25d44014cbd86be 0x17dc2f888c492eb 0x28b62458a2c997f) (w 0x33062f885f31185 0x330e0a2813f0e29 0x140a479c48b11e5 0x122c5064cc580ee))))))) (q (q (q (q (q (q (w 0x1d2409d8792941b 0x50c39e4cc78ede 0x332e0a188389993 0x1c8a666c53d1989) (w 0x33463c98ccf80ce 0xa7a669c4eb143d 0x26f266ac2c102fe 0x17d442349bd979e)) (q (w 0x2cc43d24cd78be6 0x332609f8cc89663 0x222210c48b0841 0x283a01ac4f1006a) (w 0x51439444f187d6 0x220a507c83b0f32 0x211a66cc83b0bf2 0x18124a3c94717a6))) (q (q (w 0x8941a44bd3858e 0x337629287a099b7 0x235247bc8f7108d 0x51c3b148d58916) (w 0x331e6638cc90e7e 0x213252dca5b1109 0x2c32664c787027e 0x1c7a412c8250bea)) (q (w 0x1f5266fc7310306 0xc1c182826303aa 0x144080816099c3 0x1f02671cb8b156e) (w 0x2132672c1050202 0x582581ccd71606 0x60c40a4cd783b6 0x122c3854ce79162)))) (q (q (q (w 0x2ef62fc8bbc8e17 0x1e7a674c077127d 0x1c5a675c77b027e 0x330c3b18ced8292) (w 0x31de5ba8c7699df 0x14655b80511715 0x4e424b83ef19dd 0x2c9e593888299e3)) (q (w 0x10ba09bc48b026d 0x122c219442f8916 0x10d624584348867 0xf5a218c48b0861) (w 0x122c4a643d78916 0x27b624589ec929b 0x23d24fec48b13f9 0x122c50b48f58916))) (q (q (w 0x236e24588da942f 0x17ba3e6c48b0f99 0x122c50345ef8916 0x1c36245870c940f) (w 0x280a17cc48b05f1 0x122c54f4a038916 0x1b8e24586e2953f 0x13fa470c48b11c1)) (q (w 0x122c47244ff8916 0x282e2458a0a91cb 0x2f82339c48b0ce5 0x122c5df4be18916) (w 0x2ff62458bfc977f 0x1b82336c48b0cd9 0x122c18d46e18916 0x2bae2458aea8637))))) (q (q (q (q (w 0x29c250dc48b1435 0x122c5fc4a718916 0xcde245833697f3 0x5da1cbc48b072d) (w 0x122c64141778916 0x222e245888a9907 0x1aa208dc48b0235 0x122c62246a98916)) (q (w 0x265e2458996988b 0x328a614c48b1851 0x122c4744ca38916 0x2496245892491d3) (w 0x2492245c48b0c2d 0x31ec39b46178186 0x30bc3fd492587de 0x157a617c53d0ff7))) (q (q (w 0x2d2e4e389dd1696 0xddc1afc35f16d5 0x247c51785930a56 0x31ee381843296d7) (w 0x14ce5da85330f1d 0x2dac29e88250231 0x2d442814119888e 0x46608c853d091e)) (q (w 0x209644285f51075 0x2dae3d585f50f25 0x156c08c8441091d 0x4642ca84410b86) (w 0x1dc5b54119985e 0x209629e88250a06 0x20925b5c37d0869 0x1e5a08cc11908de)))) (q (q (q (w 0x2cea679c85100ee 0x123c1b8855b1456 0x245c29c8bcf13ba 0x33d648c89989457) (w 0x1e9a67bc17909c1 0x26ec2a84c25984a 0x43456e82169377 0x11944d14add83b6)) (q (w 0x2324192878299f3 0x33f6118873699f7 0x2e2267fc1fb042d 0x2c06c4b898212) (w 0x2543434d018006 0x69410846878816 0x341616d8b0e9a07 0x2322683c1af0e0d))) (q (q (w 0x340c0c64d098bd2 0x3740468136831b 0x23ac2f7408d817a 0x343660085d89a17) (w 0x2ffc34186ff084d 0x343e2fa83150bde 0x1cdc42481450f4d 0x4fc59c87829a23)) (q (w 0x212443588a50f4e 0x38c0444d119a22 0x1e9a044c05b0246 0x2124688875d0286) (w 0x34460e482f881c7 0x1262245c5f90915 0x11542544d1393f2 0x2f6e1f98bda9a2b)))))) (q (q (q (q (q (w 0x1d225c6c2651719 0x2945924d178282 0x42c64d8d198216 0x33e61868cf89937) (w 0xabc0cb826502bd 0x16044264d1b8562 0x2f6e2bf8bda9a3b 0x261456d816b033d)) (q (w 0x26161ec83d6833f 0x22f268fc5590f51 0x20945814d21893a 0x2c0e37c848e904b) (w 0x348e46085fb1091 0xb7e17082df1755 0xb8600885fb1629 0x111c4a34d258516))) (q (q (w 0x34a649184309a4f 0x17ec420883906ed 0x17ec3c94cb99972 0x17ec3a44d2b8f4a) (w 0x17ec4474d2d8eb6 0x26d466c4d2f907a 0x2ef44d74d3190a2 0x14f428183ef0882)) (q (w 0x3c0098bb0935f 0xfbc69889c70012 0x2ec61f1853d0a06 0x2ec25dec91f1049) (w 0x12362468bbd135e 0x107420b85391675 0x33a466c441d86e2 0x1ffe3ff8974935f)))) (q (q (q (w 0x20944bac46f1421 0x1c7623e871c9763 0x209438e85391761 0x10745d8471d883a) (w 0x1c0417e89e49763 0x29fc3ea81b104e6 0x5520d8c1fb06e6 0x1562139c825066a)) (q (w 0x7ec29e850300ee 0xd9c51985bd1696 0x17a420e871d06e6 0x20945d8852b08fa) (w 0x9cc3328822977b 0x1d3c404823f057a 0x21dc427887d175a 0x7ec28185471076))) (q (q (w 0x17042d681b1177a 0x16f45a58c2f0a76 0x262c2f4853d1466 0xdcc1b389530a56) (w 0x20945d8847d091a 0x6c620e871d0896 0x21ec5dc823f18c5 0x140c5a581fb0362)) (q (w 0x262c2f4853d0b7a 0x14ec23e852b1466 0x20945d8837306ce 0x6c629c871d083a) (w 0x6c42b08119135d 0x22c20d8c53d0a06 0x4da139c8430bf6 0xfcc07884311246))))) (q (q (q (q (w 0x10761e18a2308be 0x140c24e854304e5 0x1a8c37380770ad6 0x28bc69183f30862) (w 0x50c20e85e30afe 0x34ac2258d2d0186 0x32e423e84371a5e 0x251c4128d270882)) (q (w 0x150c662448d8362 0x3c430b837d04e6 0x34ac0a1848d13ca 0x112c6968d2f086e) (w 0x349c4a384411972 0x72c61f42738362 0x182c2a181790a06 0x18c434684cd0ca6))) (q (q (w 0xde41bf837b159a 0x10dc0618617026e 0x20fc1d8844b1a5a 0x9cc42388370f6e) (w 0x239c09c84f30956 0x1c142f185bd06e6 0x349c2208cb908fa 0x348c1fa83f9104a)) (q (w 0x34a40d889471a5e 0x3c469580c3026e 0x34b4697843713ca 0x11f447381390896) (w 0x11046938cb906e6 0xde60d88947104a 0x1b9c03b8cab12fd 0x10c435386a30d9e)))) (q (q (q (w 0x34b469784370186 0x110465c847d0896 0x6c44a388251a4e 0xde41f984571a56) (w 0x110465c847d0d4a 0x20942798d27128e 0x1072139c1b104e6 0x254c09c8d2b0186)) (q (w 0x10dc1398a2f0792 0xdcc2258d2d1a5e 0x110465c847d06ce 0x20940d88d27128e) (w 0x20ec2fd887e84e7 0x10762a0850286f3 0x22e4695848d80ee 0x6c41bc82730bf6))) (q (q (w 0x149c51783a68957 0xde413984ab108a 0x349c2208cb908fa 0x6c641281b1128e) (w 0x9ce24081510925 0x12ae4208b35199d 0x1734484848f1072 0x3492266c1b1104a)) (q (w 0x11cc54485c713c6 0x251c0d884cd0b3a 0x11ce41285cd1212 0xfac1f2853f0899) (w 0x20e44208947104a 0x2bd22e0c1b1091e 0x16745a389e102a6 0x124c2478947099a)))))))))) (q (q (q (q (q (w 0x6c441285cd1212 0xebc29f83268c2f 0x251c02983bf099a 0x20942e68909091e) (w 0x2c52318c4730362 0x10142c9870f1512 0x2b342e089f5168e 0x116456783f3086a)) (q (w 0x18bc49086170c62 0x4e42478947026e 0x20942e689090926 0x34bc23980f10362) (w 0x9bc5a384cc88e7 0x34bc23980c30e92 0x242424788391082 0x11ce0d888250b9a))) (q (q (w 0x34aa266c2510541 0x2dbc695447388e6 0xb822e0c4730bf6 0x178c226828b0a52) (w 0x278c4a388250bce 0xf9459a859d0b8e 0x219c4a3882507d6 0x17040d8848f1142)) (q (w 0x209423784730bf6 0xf964888a9285c3 0x11ce1708ccd127d 0x11cc2e0c46f1455) (w 0xb8641282e10362 0x2772239c7f10abd 0x209443c885111fe 0xb841bc8cd90362)))) (q (q (q (w 0x123c4ee859d0aba 0xde4428887919b2 0x11bc41281b105c2 0x2ffc55a41b1904a) (w 0xde60a58c2885c3 0x51c55e830d0739 0xb744eb874f0eea 0x170c2e384e9056a)) (q (w 0x31c45d6852d10a2 0x5f4575455d99a6 0x13f41db8a97043e 0x281c36681c9127a) (w 0x5f429e87ec82fb 0x12742b6824b02fb 0x1c2c374853910fa 0x78c3df85470b9a))) (q (q (w 0x9142df8a208c2f 0x8f41f6856d08e6 0xde438587290dd2 0x21e429c887d093a) (w 0x14f43f6852d0bd2 0x220430b88230666 0x15742bf859d0b26 0x334c6388bad10f6)) (q (w 0x14b459f437990a2 0x21446698c71175a 0xad42e484e910f2 0x6c429d883b06f2) (w 0xccc0be882287db 0x14e443e849d07da 0x151c2e68379058a 0x22040f1887b0f7e))))) (q (q (q (q (w 0x6c441d855d0b26 0x14ec6698c71175a 0x15b4374870a82fb 0x14f4510824506f3) (w 0xb7429c887d093a 0x334c43d817d0e9e 0x15742c988810afe 0x5f60d8853b1076)) (q (w 0x1b6a0ffc1ff0105 0x11ce2ab83ed97fe 0x26648a80370131 0x3443a7866b1011) (w 0x157643c80bb0186 0x10c230bcc571075 0x1552317c43f0186 0x50c50146318462))) (q (q (w 0x19ae0a189e88ccb 0x28ea351c7030869 0x6c447946a78666 0x1c7609f87748e1f) (w 0x1fb618683310696 0x281a3f8c22505c1 0x30044d1482595d2 0xd945528bca91ff)) (q (w 0x222442a8b389223 0x24fe367870c9247 0x251e28785f31805 0x9c24bfc14f08fd) (w 0x1124278498b8156 0x26be137891509e3 0x181a3f8c5fb0fe1 0xa7c13d8607811e)))) (q (q (w 0x1a0c334834b0536 0xb842f7822f0456 0x167404c80ea93af 0x2660a9859f0b8e) (w 0x172443a84cf0d65 0x167e29988f481d7 0x32d4515c46504dd 0x222442a844b0132)) (q (w 0x1d443958a3b9246 0xad449582bd0462 0x129c186834b069a 0x13cc41e85471016) (w 0x2a4e0d886ff0cf6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073959),(8,1080962878159519856),(10,657604719695413264),(20,68915671629080378624761991),(23,7674638261116055158919),(26,41210956514417442177399991615158886540),(29,12483739734),(40,1094478076094898315),(43,56825417187140971892138077),(60,193138595101796551330933850118),(64,53199082463666751790989448),(66,9298240007368015610001),(67,9335151511563211866284),(68,36558171682014199202284711022618157201),(70,708186330525489717430808944659),(76,5132066192780178321908753073643665),(77,134700644655253),(78,68916889258320375925964945),(81,103366643605651),(84,133605830647955),(87,10183021592041931055122),(92,9298239962829606625341),(113,16241279009),(116,1523798),(117,911199132516133057294022221841),(119,534845713757813220527819587718),(122,123615100178952994481725446),(135,914332989407846546),(140,136905371951218),(141,1974318),(143,282282369181081190045405478946),(149,959370085461631116),(154,2629760),(155,1288047087694594070),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,911232676960712175905661231149),(180,14905419600110310195234),(187,4722911480553876947000),(190,9335174030109896532046),(194,2089335797133173826439968242941962),(196,10846928735012546469894),(197,10847144907794660253702),(198,411078048925822023393198867443441444667426),(200,788223404620783751),(206,1035923583082487942),(207,623978908260229533159916798086),(216,129),(231,163425616307353245215308726278),(232,10994736874783114616842),(233,10994736881380184383498),(240,1053937981860438154),(249,1026919682966642856),(254,810742502202245148),(255,7674696811761380761736),(257,9187564041576644100256),(275,131951059410991),(281,2271877479334687806636249575604240),(288,131953275027600),(289,1053968764360220736),(299,11289668611578937106450),(300,282280554095039643588122443794),(301,282270278373146871828672757766),(308,8966153571994233585811),(309,1094478076094660755),(310,950361788171845811),(311,1026941674339901585),(312,1089971177462849682),(313,139102717714577),(314,1139547611231649980),(323,103916131229862),(328,1819518574713471015),(359,2028399433919380983149711151349784),(360,614054529363309102598229131288),(361,2434136759790973803798492227059736),(367,9187505471138766872729),(368,576496490189815840),(370,136351858401432),(375,7505387856700126030729720984199195),(380,576493191252230170),(396,11585118260682304167978),(397,174245343079359018887799839951105105870879),(398,11585118260681968443421),(403,9335174029561080512725),(405,2515266397298923014271456770277404),(411,4722884429816101527578),(412,1139543211641249949),(431,16376553667),(433,14942313105852063088706),(434,132504641339545),(444,576524531696156722),(449,12027664488512367419398),(459,5111781311528574055189794104475704),(462,576496490458316832),(466,16980312272),(467,16242270413),(468,120960037904523),(471,128656552321162),(474,1630361895557636173),(480,9335174031210683580598),(483,1026942225639678146),(488,13872496542763753201720),(491,1504246261309063238),(498,9335137994166052077728),(500,1135041812513890484),(502,3022976),(509,1522263958689046546),(510,1522279351851835410),(514,133055135768722),(518,921139219441970303187357696050),(522,10551803352778528759833),(524,1089999763020071050),(525,1135041812513841332),(526,1925166),(528,4612194960923368480800),(531,4237577169922119083631047376055497164277121058),(535,1540279456911474758),(536,1540279456911474710),(537,1540279456911376406),(538,1540278906820018198),(546,1425494),(550,5132066196407620016681475903127746),(552,12483428410),(554,995407130697097386),(569,576522881690370096),(572,9335147007963584700620),(573,1080949682677350433),(575,9187505483784626897053),(578,626472924476817976968210743453),(579,465561775529117575319551556915063255744546),(580,12618090908207934595091),(581,76472675203001665288863776),(582,15771230239),(584,8892357585203552075936),(591,194620672491619),(592,194621209362531),(593,194621209395299),(595,704545),(596,1090000867967975594),(597,7822360846232900337695),(614,11437499272096353927190),(623,2028404386284037923462673126735878),(624,891425031574052344718489354278),(625,1121528813870317752),(631,1080992019110232232),(632,13490135185),(634,1121530462131069129),(639,576524531696156754),(640,1179695),(641,1425454),(643,15906463915),(654,277331515939561726010775109666),(655,2515288693821595256373964144181282),(656,13429788193594314162220),(657,2535600817311215543840439949131810),(658,13208413754460270772294),(663,75264524628596418225111197),(664,1135039063399416012),(665,12215058455),(666,1080994218401956012),(667,1135037413930541228),(677,69520134534379144305860742),(681,139104530301141),(684,1139547611097038878),(686,73449143398539259633983511),(695,11437229051169768464411),(697,245128752427198072621331791882),(705,76473745632148872733720770),(711,13724918087124272185396),(712,10884029392041627942946),(715,1121529913046163637),(716,37783396502000237560561704),(717,1139544311555612853),(719,6715299460346139828274),(720,76473598022154291630325941),(721,9150404801458388541468),(722,9335169527061702738093),(723,1117027414004367540),(724,1135041812513849524),(725,9298276039463032750258),(728,1053958323832209555),(736,139104932995288),(741,117570471193471488694116358),(751,134706416558269),(758,117570471175457090184601610),(759,3539072),(766,14351864145614343323654),(767,616559428347343398083389521968),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397719),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,1896072624640409638),(776,2434178864865468816020628893401122),(777,3514655),(778,3547451),(779,136351656296505),(780,13208386729564038815782),(783,3514649),(784,3547417),(785,163425615864559321056148537350),(787,3318043),(789,3383583),(791,12618117929806504124441),(792,111225898279994890608189457),(793,115459056443467),(794,9664200735),(795,14499591230488700059682),(796,11744919638),(797,14794739135668052885538),(798,4125806661722910743014263376384913609589063714),(799,136903962919065),(800,1139547611231617208),(801,11031603344631304355874),(803,626472622208501129054197973186),(805,123616834470152191827386402),(808,3383599),(809,3481903),(810,3547439),(811,13208413748962376736809),(812,3186995),(814,96718529974000387191210001),(815,3383607),(816,846779546028187787),(817,3449143),(818,4722659233889599561750),(820,3547447),(821,10551929459065653248025),(822,4722848401019082522671),(823,3416379),(824,544971292731113504),(825,563016481593065532),(826,66497856896835771717288075),(827,3350845),(828,80273610948638),(830,52174511276858908223245567086349860904),(833,3547457),(834,14647165200672710262850),(835,16617236416925606785221221818539524102),(836,1035908187906162790),(837,2434178864865653283477311055216692),(838,15052993570294320398402),(841,1121529913046376658),(842,1094477525197996179),(843,3481935),(844,3514703),(846,75264524628587072846315680),(848,3383639),(849,1932092074401251350),(850,133055672647882),(851,1139531665762640045),(852,576527279736946744),(855,1089951383434608754),(856,1080944184179867760),(857,13577312602188029632529),(858,1116991675178483832),(859,549957784193497929607120731413282958934050),(861,3383655),(863,3449191),(864,76171477315281164759933111),(870,3416427),(871,3481963),(872,93698687838109396166205462),(876,1053922586415644778),(878,13651153631026661179442),(879,133605831123122),(880,563012083009585200),(881,563012083009781840),(882,111611974123661),(883,3416435),(884,3449203),(887,13355924648406880313355),(889,15705358563),(891,3449209),(892,125359158264002),(893,1859759),(894,136355885244595),(896,8929278090550621724846),(897,3514711),(898,133056813564109),(899,297137347494716228791800496162),(900,96718677800186443045756969),(901,3440768),(902,3473536),(903,428),(904,11806479192865622130736),(909,10551929453568162258970),(910,702604427185627167),(929,9335151511563212128465),(947,9335137994166119309506),(965,122408203798455938494070850),(966,916148777717380206680179359774),(982,626472622208523650349258932396),(983,783706608773414958),(985,74960116241692341310070841),(988,80273610948672),(990,7627097171416228316220263823319101),(992,80273610948686),(994,98967590600790),(996,64080595611984007657504902),(998,37783396497502685851615297),(1000,1094477526137757862),(1002,1026919683100868776),(1004,96718788228419618752167965),(1006,120960373448861),(1008,1135006073687965820),(1009,9187568545176070209730),(1010,9298001285247925452954),(1013,116009685147786),(1014,6490839071027049626344087322296351),(1015,138546786983967),(1016,508942495779250208),(1017,2150183023526277184971203076702218),(1018,1139547609419415733),(1019,626472924513747514806054297794),(1021,16241770610),(1022,58639839069354977142194310),(1023,136351656902713),(1042,576524531696025650),(1093,86446682442475195184496672),(1126,196819561537571),(1127,1135041812513849533),(1128,9187505483785298264224),(1129,2629919),(1130,576496490458251296),(1131,11843386222601269084216),(1132,13872496542763753201752),(1133,576527280542253112),(1134,594245071879327059109264850984),(1135,3481959),(1136,4722884455657577693222),(1137,10551785325185745502233),(1138,544999334170386520),(1139,8929251073351306870944),(1140,4722911480553876881456),(1141,3547423),(1142,11142297321521979711530),(1143,103366643761179),(1144,11806425149669892284448),(1145,3506304),(1146,576491542320398358),(1147,1080949679992578107),(1148,101167351095319),(1149,8965991420966902775942),(1150,11437526296992653131814),(1151,4722929494952654897212),(1152,111225898279992691517685777),(1153,13577348635934796931113),(1154,1103501219409182857),(1155,14942159963120948469778),(1156,14832074816),(1157,1026927378407071898),(1158,1139547611231568050),(1159,80273610948694),(1160,8892357570906410950809),(1161,1134987379708313724),(1162,1139536064882999490),(1163,1802435),(1164,107214867234971),(1165,36574286084320138514333728),(1166,11142099159290017587238),(1167,16980418780),(1168,3449175),(1169,86321931624534),(1170,1090003615001493583),(1171,1117007070220255384),(1172,1139544311153205436),(1173,136351656362041),(1174,1040432131183337622),(1175,3416445),(1176,1121496924475826326),(1177,16980418748),(1178,133606032556210),(1179,16309330098),(1180,846779546229497995),(1181,1139547611231699122),(1182,13355929156955920621615),(1183,2973824),(1184,9335174030109896622264),(1185,136347495292959),(1186,1139547611231748312),(1187,563013732679901244),(1188,12617969311018801094687),(1189,1134992872366907451),(1190,562985690770702365),(1191,8486340029205837258813),(1192,8929061886975671803965),(1193,9335174022962534170784),(1194,13208413754460270542886),(1195,1053905541636317214),(1196,1089999759597133854),(1197,9298276039463033012434),(1198,1035930179346415643),(1199,116010826260627),(1200,16711983288),(1201,842274297670213779),(1202,3481969),(1203,96718788228417968880746513),(1204,102816753819802),(1205,2329668603827925542803029412029136331589442111276283396130),(1206,2028404384168011861222355525255174),(1207,2170465435547780508135207559380998),(1208,1135043453391888414),(1209,1117021357562339383),(1210,1139543762336907468),(1211,9150639005139001606187),(1212,13208332681418425950255),(1213,85765061337116),(1214,113643749955255696299327544),(1215,9187505483784626872473),(1216,139102986346675),(1217,66524279136286),(1218,1504317179809054790),(1219,132505916383377),(1220,120960373448851),(1221,1089987120515678387),(1222,11585073225236054728730),(1223,83566574952471),(1224,134706416476306),(1225,6490886100053603915788347133886496),(1226,139104060145821),(1227,22951780374),(1228,1597594),(1229,108208048306936699987705926),(1230,1134973634403524686),(1231,2150183021712667094620374800023562),(1232,1080943079768596527),(1233,14020088508102268911676),(1234,13577348635934797389872),(1235,79170139324463),(1236,13577366650333239574576),(1237,126449676247070),(1238,702630265642000443),(1239,1139536063070675089),(1240,9039931536143424225474),(1241,1058448728716075162),(1242,1121521666105114818),(1243,5111783787408652626005325860470984),(1244,5111783787408652626005326196048072),(1245,911199132516133065542171721776),(1246,9187577558973267247304),(1247,1035929630799093894),(1248,76472970648196653763477643),(1249,8486326530506415587462),(1250,316947410622438421332469669935),(1251,1085492868750647490),(1252,9298280542513307254996),(1253,1094477526070509718),(1254,14497194144),(1255,100617260679225),(1256,1026941675548270752),(1257,1094477526070542490),(1258,14765596832),(1259,174243515654620321212117155498786189230112),(1260,2454431560583041301546289728946210),(1261,120960843423946),(1262,8892357585203820658882),(1263,133605831123098),(1264,16980541628),(1265,136905573990569),(1266,14094540954),(1267,851278746333962378),(1268,10551929440923711389721),(1269,1094498968359362743),(1270,563016481593032760),(1271,1053963273178284226),(1272,11806479192865420607517),(1273,131955892592797),(1274,1121523315305275561),(1275,13356005721448725102666),(1276,1026940025743884441),(1277,134702725243050),(1278,10551803340134145040406),(1279,1099011914909311159),(1280,1103514961828012178),(1281,576478346570055702),(1282,8966176068551893532811),(1283,3408000),(1284,83564964282385),(1285,576529479565672540),(1286,562985691509030944),(1287,9664315425),(1288,1089999767449796812),(1289,2535600816102142132265419658395682),(1290,1035943925054292115),(1291,4722911466257004249113),(1292,96718788480624495413166097),(1293,576493741612023834),(1294,9335151511563212128460),(1295,1121523865061089449),(1296,8486331036855090659496),(1297,15906521293),(1298,2028404384168122559704495900844050),(1299,8633923006042299809964),(1300,15906570445),(1301,1026927377937211485),(1302,74960116007446329566691358),(1303,1139547611231781084),(1304,9335169527061367455956),(1305,1139544862318362829),(1306,1080992019110232231),(1307,623997044361407791257462661287),(1308,76473708765682322407424153),(1309,7707932216071381962327555612262465),(1310,8966176069101918019757),(1311,9335151509363786055874),(1312,8633918497494601515146),(1313,96718788228417418722279441),(1314,8929061901822569136274),(1315,7302553858654636807934968194465862),(1316,11806479223652350337056),(1317,1121530461929537689),(1318,96718788498638895130804256),(1319,11437373169657520209951),(1320,9298276032309361516649),(1321,11806479192865622065184),(1322,963152109616575732607795412998),(1323,96718788228417419192041497),(1324,626472924366146514227314466984),(1325,1134992873239355453),(1326,100059182391327),(1327,8194979881215310306588647251050566),(1328,123615100291544634567647238),(1329,123617277192009961460531234),(1330,14764630043),(1331,1139539913106481325),(1332,16617114724944771795730637837180223498),(1333,1040432681274515591),(1334,13959930001),(1335,13758603409),(1336,4464621008333423632416),(1337,108202661326189092844003375),(1338,299615645461891771489036132384),(1339,12507189738243388162054),(1340,29922832695026112912244742),(1341,145657470096019569166547312004427082432546),(1342,1085488470569877698),(1343,8486331036855090684078),(1344,8929070911221921120426),(1345,102264782405655),(1346,114859759342597481028821024),(1347,133605830877331),(1348,139104597278893),(1349,2535581007851665260734022372622370),(1350,103366643630131),(1351,103366642786331),(1352,117269494144196338226946082),(1353,15200968397129385861206),(1354,544757697290793403921059741836),(1355,307042983687456028022492430370),(1356,9335169527061367455961),(1357,247605539200129040543652315146),(1358,1089998668676251814),(1359,1504253408134668358),(1360,7505115550093248009750285254524978),(1361,7158165463545855164550),(1362,1026942224498704541),(1363,247606446115881703097323814922),(1364,129207381745803),(1365,1058466872805515403),(1366,103366643826845),(1367,1135043461982617789),(1368,8929066404872709161106),(1369,960671696029278924051612762146),(1371,1094478076094898330),(1372,1121529911972421813),(1373,6494033124652764766344),(1375,96718788228419618550841369),(1376,73450729886136926427529384),(1377,122105197422654854925770786),(1378,102816485294234),(1379,819734302320672799),(1380,195614475623089176797392363538),(1381,100065222246431),(1382,15435620416),(1384,103366643761299),(1385,544755278406032920444406988938),(1386,9335079437474217869466),(1387,13651113095330338922551),(1388,1026940026146586778),(1389,1135011021960126620),(1390,6899906539067949637771),(1391,8966135548799832473746),(1392,96218677297201),(1393,3367548648892260790728930442054176270729756678),(1394,8929066404873044705419),(1395,15369437304),(1397,576487143736950822),(1398,11437499272096421175334),(1399,96718234826095207838384153),(1400,111225640025577860217970735),(1401,6369444173129812637842476311650351),(1403,96718677547955175890878481),(1404,13577744960948678787120),(1405,13651113095330943262770),(1406,9335174031210079281335),(1407,102265051004955),(1408,1080966175620202523),(1409,1026939476256555202),(1410,13577366650333306880080),(1411,1425552),(1412,62127641862191),(1413,9187505490382368030880),(1414,524335),(1415,1089970077414260850),(1416,98967590600734),(1417,9335169527061367193780),(1418,98967590600768),(1419,824256600088977543),(1420,2312442299146564760276648040136722),(1421,102816753819818),(1422,76473487157030168680571050),(1423,6973711534709368283305),(1424,1099011912761753775),(1425,1035907085978165279),(1426,128656954572938),(1427,1135043461780512846),(1428,1974499),(1429,1139547611231781052),(1430,819711762869313590),(1431,8486321992267675230262),(1432,1080992561818869790),(1433,14765260889),(1434,1026937277300359313),(1435,1080994218401956011),(1436,1026927378205712529),(1437,128657626120396),(1438,1085466478122246174),(1439,9335115476166841483452),(1440,1139547610761617589),(1441,1116992773347287094),(1442,9335174029561348661427),(1443,131955691233424),(1444,1121515067961442473),(1446,76473561182725833286451372),(1447,623996742166819330510323900585),(1448,16174948399),(1449,918845935957803149),(1450,65288783476248604570755208),(1451,1135033558256771143),(1452,9187505488733436133521),(1453,14462490573459618586630),(1454,1099011915244781735),(1455,1121530463808970936),(1456,76171514204269010885206166),(1457,9150675058121249792105),(1458,9150639029324163661929),(1459,940910601334199732606021058620),(1460,6567734527056520831059),(1461,12618036865013211848726),(1462,19109680895795185690677187267669344262),(1463,1080943082922958879),(1464,16980476092),(1465,56826413437437686773571754),(1466,124806650757288),(1467,8412557571359201657000),(1468,1000289707586574404256400736290),(1469,1089950282312196177),(1470,1026927378407039121),(1471,55617339931263982684405895),(1472,9150404784419448447030),(1473,93696215596106098189680687),(1474,113643749955257346237980728),(1475,120959836577949),(1476,8412557571358597644445),(1477,1094478076094898346),(1478,842273747041968275),(1479,1094477526137757831),(1480,136903225057464),(1481,1049434931854647462),(1482,1121515614361501830),(1483,9298262511619103187123),(1484,626472622208523650349258932401),(1485,2028374673607142817089751238328326),(1486,1040432681274720431),(1487,15503015966),(1488,9298280542513306992820),(1489,4192710258614144095408718211193115768867061794),(1490,11437499272096421175318),(1491,102814740168782),(1492,846779546028318867),(1493,1026919682631098536),(1494,98967590600782),(1495,1035927975088218151),(1497,1139547611231748280),(1498,100065758928919),(1499,810742502202146832),(1500,1035926881885814886),(1501,9150620988537844391975),(1503,28455182449),(1504,11437373169657520111647),(1505,101167352037399),(1506,96718788444595699669393440),(1507,96718788228420168440864793),(1508,11437247068317056942099),(1509,8892357585202343837849),(1510,1179712),(1511,16711983320),(1512,96723363782084074471358512),(1513,960678044181140015910979174434),(1514,109412398870107956040917039),(1515,1035911484024561697),(1516,138555110088899),(1517,1094477526070108243),(1518,1117027412326547608),(1519,124806113878154),(1520,4612194984014454849553),(1521,747805852612901954708832616486),(1522,19940793260981850140194676532354359330),(1523,6863017558368784269427),(1524,222109000056931),(1525,10847144907794660253719),(1526,123617129618052973334986786),(1527,13429788193594314154028),(1528,63145794043468081231188187460934246448),(1529,62481180045575623294736281731837919280),(1530,13208337187768711438383),(1531,1914089222441812010),(1532,508942496047685664),(1533,136905573728409),(1534,563012083009732650),(1535,3383424),(1536,3121280),(1538,111225787635561995961163824),(1539,576493741612089370),(1540,562985691509047338),(1541,8412688181794434162833),(1542,131957100691503),(1543,96768768688167),(1544,93698245062271103771492374),(1545,11744968790),(1546,8412688191692320538769),(1547,33067857343278268256500813882572209388418291269666),(1548,76473745650166568704188588),(1549,702640709861367836),(1550,1010267275345448851108805279782),(1551,487304290122605574901487157182466651111458),(1552,2028404388097315963414624241704978),(1553,85771570896924),(1554,16241524850),(1555,9298262516566905512115),(1557,12214255663),(1558,131948911910943),(1559,16242319474),(1560,16980246688),(1561,13086613535),(1562,810742502201352223),(1563,1139543211641364653),(1564,9150404794861318774800),(1565,16107044911),(1566,657601420891381791),(1567,1360149213027319846),(1568,68915671624570731414888598),(1569,12482723887),(1570,56220806572717846978355222),(1571,102258474082335),(1572,1139547609419653304),(1573,9335147005211651268781),(1574,623997043402050974995499638963),(1575,13208332681419566997542),(1576,2028404384168011874736454016098322),(1577,851283145185796126),(1578,1080992561818869838),(1580,5111711970866114490478215791067284),(1581,1425472),(1582,76171477315281164759916679),(1583,108203104088588605979025455),(1584,126450682945583),(1586,7626800101776549144912080545464376),(1587,1094498966950027442),(1588,138548129792079),(1589,6862891436128740794384),(1590,684626311351885848),(1591,8855473044873370263623),(1593,86445058993886516537311264),(1594,1135039063197065294),(1595,76473745663674068514472104),(1596,126450682683423),(1597,1932092624492609558),(1598,9298212957725321977899),(1599,5111781311830436386093232746324141),(1600,136349106503711),(1601,4722929496602325114972),(1602,2072805),(1603,7158178974346951868550),(1604,86441406101644783734988825),(1605,86447051377356669375610912),(1606,16107552880),(1607,11584825526706189361181),(1608,9298276039460415529135),(1609,73450729886136376067539078),(1610,623996742166607659126263726214),(1611,8929174493463661822102),(1612,842258351797813276),(1613,6899906538516583178378),(1614,139102315061402),(1615,1139547059998621724),(1616,203417369329699),(1617,73148646198809848877416486),(1618,684590028676145183),(1619,9335151508814030282946),(1620,842270998598467723),(1621,1892398),(1622,133606368051413),(1623,684613669787197518),(1624,114852565058373786924490781),(1625,136904567079064),(1626,940910601039015814022812057665),(1627,128656887865482),(1629,8966171587494268174530),(1630,133603750527158),(1631,138554572284025),(1632,136355549028477),(1633,702640711069343775),(1635,10470228001),(1636,1134992876326101023),(1637,107204598554649),(1640,9664323648),(1641,1121528812863414441),(1642,11437526317883373985814),(1643,7158178969948368552070),(1645,96718788444595699669467183),(1646,108207346902780901425987614),(1647,8486322008206566809616),(1648,73450656103665879947215002),(1649,73449401725068868234485894),(1650,842259452384034894),(1651,8855473083357954695207),(1653,125904550895649),(1654,648554082684092445),(1655,85771571175457),(1656,1085486267921604641),(1657,1597487),(1658,13087752348),(1659,891425033308082321392344514600),(1660,14020520895449146466411),(1661,9298248970028995584061),(1662,8928872712701510950961),(1663,851276548451680422),(1664,10201784459),(1665,11142090152090762821673),(1666,75264561328408890006929522),(1667,297137347494716231541116469282),(1668,8929287102146378956914),(1669,2351232),(1670,576529479028670524),(1671,20771641885506027784754795814830170146),(1672,4722848400468722704410),(1673,68916889222287180860489881),(1674,73148720008355277063020714),(1675,684582329947250705),(1676,1053945127276535946),(1677,58639802162356030840946826),(1678,1134973634403524672),(1679,1139543208419590174),(1680,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576199,get4 s2576199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a55ac1711831 0x3fa195c32b04f6 0xa745018093007e 0x5a4313879b0a66) (w 0xaf41a589f10642 0x129c3e188870ea2 0x19a401d82e71016 0x8ac11781b10bde)) (q (w 0x215451540ff907a 0x151c4918cb51112 0x3fc52b459f907a 0x202c253859f0ea2) (w 0x19ec279883d0362 0x1dda07fc8950dfe 0xc941ec875112fe 0xd344d4892b057a))) (q (q (w 0x3fc3958231069e 0x202c2538855112a 0x19ec41e81b11112 0x112c07540ff8db6) (w 0xad449582bd0ea2 0x202c2538231069e 0x6c436d867b107a 0xaf451d875081d7)) (q (w 0x151c40582b51256 0x21544d7459f907a 0x1b4447146279112 0xec405879b0a66) (w 0x189c19586270ea2 0xb841a5822f0456 0x1734075872b0b3e 0x184c3348a9301fe)))) (q (q (q (w 0x1f0c44388f30bde 0xec173880b094e 0x19ec279883d0362 0x14343de403b8dfe) (w 0x2ffc01d40eb8afe 0x304c22286390362 0x3fe0a789108077 0x1382195cbff0de9)) (q (w 0xec222459f852a 0x2d7c1f484e28077 0x4d609a89f0888b 0x14e45948c67144d) (w 0x124a271c26302e2 0x149442146278df2 0x6c0e2896c8c73 0x19bc50182f70082))) (q (q (w 0x25f440842f7940e 0x1a32368c8190bee 0x2352395c3dd07b6 0x31ec47947518462) (w 0x25b2405c37d0f87 0x6ac00c81ed0506 0x37c1a7808d01ba 0x6ae18a8d0c811b)) (q (w 0x2f4a0f6c5811415 0xd341a58229045a 0x1164087845c907b 0x215609f87d8821f) (w 0x2b44443c10d0d61 0x22260cb88670ffa 0x228444481d51881 0x10fc46d4911831e))))) (q (q (q (q (w 0x211c46182cd111e 0x21c55a857f0362 0x7740ea8bab0eb6 0x63c45088891222) (w 0xcbc19980109113 0xaba444c18f1112 0x22845bb80110516 0xad409a4911831e)) (q (w 0xbf43d2813f055e 0x211c0d88889118a 0x4d648883310f02 0xabc1228a371541) (w 0x1ba4341834b056a 0x248e186870b0bde 0x24ae3c0813f0f49 0x4d44e985411246))) (q (q (w 0x7d419881b1108e 0x4d644481991222 0x4d40cb88670ff9 0x244405388869223) (w 0x4143584887832e 0x330c4a641018202 0x2dcc10c8235108e 0xaba491c1d50f02)) (q (w 0x22244628923110e 0x244408087a5026a 0x42c3584887832e 0x22844438b771272) (w 0x65c4888135031e 0xd22443c2b1026b 0x19ec42381b115c2 0x6c418682b517fe)))) (q (q (q (w 0x244608687fc9113 0x2e6438586e91541 0x24e61db8a969247 0x22845bb8b1f0f59) (w 0x1ba4550888704ba 0x15042a181b10e16 0x25b612281351396 0x7541998923042d)) (q (w 0x1c2c3748aa112da 0x4d44e585430a82 0x25b60d8825d048a 0x1e924becae105c1) (w 0x211c0d8897d0286 0x75416e875b056a 0x221c4b682db0022 0x42443c13504ba))) (q (q (w 0xaca4b6c2d505b2 0xd2a09ac135110e 0x184c33d808d811a 0x2ffc501803f0c3e) (w 0x21943d2814311e6 0x211c0d8889f0fa6 0x187c21f888e8c3f 0x230c09a82b50176)) (q (w 0x4230fc96d0eb6 0x4630f82d705b6 0x440ea88890605 0x4609a82a7054a) (w 0x4fc50142a7855a 0x1e043d281b1108e 0xa9c0cb81010c3f 0x4d405d830b01e2)))))) (q (q (q (q (q (w 0x2c9410c8adc8203 0xcd43c0813f11aa 0x1ba42b88aa107e6 0xc3409a87a50e16) (w 0x150445c88b1093a 0x150c42381b11182 0x40413382fd048a 0x3c4330861e854f)) (q (w 0x6c44914887860e 0xaa42a18541042e 0xc0c5c5824504ba 0x27aa153c135054e) (w 0x1f440cc87eb0de6 0x10620ccc1db03ba 0x85415682650602 0xa9c0ee81db0332))) (q (q (w 0x266a10ac011026a 0x1c2c40586bf086e 0x15f2153c37d093a 0x230413387d10fd6) (w 0x1bec43f88b1054e 0x4409a80bb0a86 0x6c444788b9042a 0x6c450347eb8a82)) (q (w 0x15b4491c6e71113 0x150445c849d12db 0xab412288c11162 0x25f600887d10afe) (w 0x150c4be8b930b89 0x4410a87eb03b6 0x85467f8b76842b 0xab43f581db1142)))) (q (q (q (w 0x76c44340118022 0x1fac09a80bb0022 0x1fac0ed81008023 0x4600881350552) (w 0x13f2080c13f1299 0x4fc4224135927e 0xafc40e42158efe 0xb843c947eb9066)) (q (w 0x4fc3c248878362 0x10ac4aa493f9096 0xbe612882f892fb 0x21824bfc2250421) (w 0x266e1aa835909f2 0x17542c7c4130b1d 0x2ffc37f83150356 0x28ee18781689417))) (q (q (w 0x17b417a830f0c09 0x172c5594a578266 0x137c52b8a0311ea 0x137e0d885ef0c2a) (w 0xc4415d806d00e6 0x2ffc33d834d069e 0x4644634a578362 0x4662f985f11182)) (q (w 0x2c08585b11649 0x2a4e0a789d48b63 0x1252550c23115f1 0x191a559c481029e) (w 0x362323c4430892 0xe646264abd97f6 0x99c5d084ef06da 0x12741bc439984ba))))) (q (q (q (q (w 0x19e461e87ae86f3 0xa9c48744ef84ca 0x150c34480bb0362 0x13bc2a086d90f82) (w 0x99413386af054a 0x280c373878c89df 0x1e8a344c1b11112 0x1e9c3cd87a1054e)) (q (w 0x240438b46d98362 0x105c2e3478d8f4a 0x1e623d7c41b080a 0x8944d446d98db2) (w 0x29bc0a88b0a921f 0x2cc42a849a9954a 0x280c567c7a50f56 0x26a46638bff0db6))) (q (q (w 0x150c120830701e2 0xe640f981fb09ca 0x2ec10c81b9000e 0x6c44b080d70012) (w 0x99c5d084cf09de 0xfb2120c25d054a 0x3c459243ed8362 0x2ba60d88a0315bb)) (q (w 0x2bd609c847f198d 0x6c42a783d915d2 0x1d6456e866a95d3 0x2ba4287888d108a) (w 0x6c44b085ef11d6 0xf145a9488d87da 0x4461687f895bb 0x20c0fb81e08ff3)))) (q (q (q (w 0xc3439d83d9060e 0x8945fc80650aae 0xa9c45b41f78a06 0x3c40fb8543110a) (w 0x213445f81431406 0x223446488950ec2 0x2405d83ed0ff2 0x1ebc0d8802701ae)) (q (w 0x2e84267826509de 0x90412e82a504ce 0x140c2a186d883ef 0x2cc44b28551044a) (w 0x1e943c987ab0e1a 0x133c0d880bb03ee 0x97415282671742 0x2454353844c83ef))) (q (q (w 0x2a7427384e5000e 0x11f435342418012 0x280c10988ee854f 0x254c2de8139037a) (w 0x21c2f483c91452 0x2c921f6c2a708fa 0xa9c3ea83ed05fa 0xfb60d88371080a)) (q (w 0xfb44da832712e9 0x7dc12085450db2 0x2ec12e826504ce 0xac01380090552) (w 0xae27782a512c2 0xc9c1bb8b910749 0x7de4b08009136a 0xf1462d899302a9))))))) (q (q (q (q (q (q (w 0x12a466383bf13a2 0xc3417d83350d06 0x11f429385e90bde 0x6c44b081f706e2) (w 0xf4c219879a83ef 0x2e452d855700ee 0x2484386896511aa 0x1fe43d240b98e16)) (q (w 0x316c05c82250483 0x10dc28089a9198e 0x25840048371136e 0x13b426785030362) (w 0x14fc0fb8ba10732 0x35c013802b0a82 0xa9413380bb09de 0x8943fc40b984ba))) (q (q (w 0xac2a0850318b6 0x1e941128792878b 0x150428183c507a7 0x11cc12043c58056) (w 0x26e424783d9078a 0x133c27680b9136a 0x14fc0fb8ba10732 0x974133802b0a82)) (q (w 0x258401380d70012 0x9e27781b1054a 0x6c450180f10831 0x2e844b0855b15ea) (w 0x2ec12e826504ce 0x13bc15280d70012 0x552015c0270a72 0x1f5419a855f047e)))) (q (q (q (w 0xa9c4a985e90b7a 0x1d9c48a852b1466 0x25844a08447136a 0x111401586d88173) (w 0x35c01385390172 0x97413384ef0012 0x1e6a013c2a50176 0x130c2c4818507f2)) (q (w 0x14e44ac856d0ae2 0x78c3d3879d0f2a 0x222438686e711be 0x1f5429e81b10a06) (w 0x1eac26784eb0f42 0x9741228ba1088a 0xa944b08027007a 0x8f4676402b84ce))) (q (q (w 0x15fc25482050d12 0x3c40298c990096 0x75c4e0853b0bca 0x1e4c0b5852d0666) (w 0x9143d3802b0ab2 0x258401380bb04ce 0x112c077402b854a 0x6c45018139198e)) (q (w 0x41404d8205047a 0x27042f280f10096 0x5ac296833303ae 0x1cc201ec9610006) (w 0x194399873706f2 0x157a025c1b1047e 0x241401c852b07ce 0xe60de839b01c2))))) (q (q (q (q (w 0xe411c804b0a05 0x13ac66985c50afe 0x99c122803d0faa 0xc15480bb04ba) (w 0xa944b08027001e 0xae29c853b0056 0xc01cc3e91579 0x99c0158265004e)) (q (w 0x29f201ec25d054a 0x106c6138b9706e2 0xac007803d0b8e 0x9c152826704ba) (w 0x9c00180d88057 0xc488403d84ca 0x12e2818027001e 0x150c10b81b90731))) (q (q (w 0xa9412e82671742 0x9c0ed802b0552 0x27042768ad480a7 0x2584013800f05fa) (w 0x2fec4c8850300a6 0x112c2e4826704ca 0xf602582a5007a 0x17fa025c1df1a29)) (q (w 0x21fc442883b14b6 0x2aac62a405380ee 0x14e0298077110a 0x1dc04dcb0910fd) (w 0xe42e3841b00a6 0x2aac59840538006 0x1eac19282250bfe 0x14c3d287930ec6)))) (q (q (q (w 0x309c20d802b007a 0x9c00180390b8e 0xa94133826504ba 0x1094082867480a7) (w 0x171c5cb8c2700a6 0x97413282670072 0x14e0138003054a 0x4a4093814f016d)) (q (w 0x1360828307009a 0x9c180805508bd 0x1b6c2a8861e816f 0x89c0d884cf17fe) (w 0x2ec22580990b92 0xc1c07880d912c2 0x1674286804d016e 0x97413285e70bd2))) (q (q (w 0xa94013800f0006 0x136029802b007a 0x176c272804b0a89 0x245422385c70b92) (w 0x3c1338053009a 0xa944b0802b004e 0x2af2025c03d040e 0x12a2026c0030bbe)) (q (w 0x106c22e40538756 0x97400180390b8e 0x9941528027009a 0xe602582fd04ce) (w 0x1512026c4411891 0x27d4276837700a6 0x2af42ee8b950b92 0xbf401c89c1009a)))))) (q (q (q (q (q (w 0xf4103804b05f6 0xa94132826712c2 0xac013800f0006 0x1e844ac896c804f) (w 0x914603402b8f4e 0x305201cc0bb055e 0xe3c683403d979e 0x6cc4b48baa8097)) (q (w 0x2661cf89f680a7 0x2de1c3838b0a9d 0x232205cc0c50865 0xe450140e18232) (w 0x3be0fc8b708073 0x16aa013c0270561 0x7cc2af85bf01de 0x28842bc8b8b03f2))) (q (q (w 0x16aa082c26702d6 0xccc0fd855f0b7e 0x5ac51081050402 0x157a082c2670af2) (w 0xb6c0dd85ab0bba 0x277208cc579036e 0x177429b8b4f172a 0xabc53f81b50abe)) (q (w 0x2eb408c8b8f0fa2 0x138c29c8105144e 0x15e429e853b04d2 0x99c59486df138e) (w 0x28a082c85110f2 0x1e6208ccb8d03ea 0x10fc48d4129994a 0x6de37087aa836b)))) (q (q (q (w 0x7d40298b751269 0xa2c0d9826713a6 0x5941ae89ea80a7 0x2e2c051816582c2) (w 0x4645ef89ea8147 0x4660058b8d014a 0xabc1598053156d 0x132c649405384ce)) (q (w 0xacc02980a90df6 0x46613380050232 0x4fc09b80c910e9 0x10432686030f32) (w 0x18ac328897f17c6 0x78c198867b0eea 0x8941868b750692 0x21fc41d8b8b1636))) (q (q (w 0x13cc284884f0f7e 0x140c4df86f3002e 0xb9c0d886fb0996 0x6cc15a8179020a) (w 0x3c413382b3055e 0x142c2a241b980a6 0x14c17f820108ae 0x12f4003819b13d6)) (q (w 0xabc0d98579051a 0x15120ddc2670566 0x66c00381bb147a 0xa3425e82b30366) (w 0x66e13382af0af2 0x4140cd810d02bd 0xd7415980530232 0x66e13381b913d6))))) (q (q (q (q (w 0x14c0cd8197174d 0x2e3a0cdc2670566 0x19ec3f68ba7056a 0x1e6409f81370c56) (w 0x3c40d8883b0eea 0xccc13383310fca 0x6720d9c0bb02e2 0xa1c1af8b2116ba)) (q (w 0x1f020cec16d051e 0x15120dcc10d0232 0x274c0b28a0503b6 0x59608281190372) (w 0x6543e882d91a01 0x6740b28bad0f82 0x66c0d9811904ce 0x246c5ed862e82cb))) (q (q (w 0x220c33d843f0d42 0x89416d81430692 0x2eb43cc874f10ea 0xad40d8887f1076) (w 0x220a0cecb8f0a06 0x15fc16d8143036a 0x2eb43cc874f10ea 0xa2c0ce8b211076)) (q (w 0x245c780d7056a 0x99c18681b302ca 0x1d3a082c19b020a 0x6c441d87990cca) (w 0x35c55b80f10176 0x66c08280510146 0x210c1bc8848820b 0x2c720b2c1b1108a)))) (q (q (q (w 0x2cdc29a819b82e2 0x287437e830a833b 0x117422f83a900aa 0xab20d9c10d08de) (w 0x6d616d8027804e 0x107c47341938326 0xcd455641b98926 0x1e4c09e87228377)) (q (w 0x15da0deccef0ede 0xdc423c41d78b26 0x7de09d8c8883e7 0x2f12113c5f51499) (w 0x14405142398bf6 0x8f61b98ca68147 0x152a11fc3cd0e09 0x2c68c4241800a))) (q (q (w 0xa3e2fc8a1884d3 0x322a152c933167d 0x5644cf437988f6 0xe6e0058c9a8733) (w 0x14c21d5c44b0c8d 0x17cc641419d833a 0xf9e2fb88e8878b 0x2221f4c3570d0d)) (q (w 0xd5c5b64089829a 0xfb62fb8bf2829b 0xd321cbccbf072d 0xd9c11e441b8362) (w 0x5de2fb8176847b 0x7b21b3c1b11945 0x17d40d541ed8be2 0x107e16b8a588357)))))))) (q (q (q (q (q (q (q (w 0x188a1cbc5ad072d 0xcbc5ba4425807e 0x43465444458666 0x115e4c1878e889b) (w 0x96a239c0d116d5 0x261223cc03f003a 0x105c53e447d873e 0x245c48f849107c6)) (q (w 0x63c28144919862 0x139e62c812489c7 0x13ae3a382cd1065 0x1ea2277c27904b5) (w 0x1fac400450988ae 0x211c15f88c28a17 0x2e143d44527902a 0x80451745318f42))) (q (q (w 0xafc113420184ea 0x1e9411887168a6f 0x20d22a5c7930a8b 0x156e4a5876d064a) (w 0x21fa2d5c37d085d 0x3443d045bf98de 0xfcc21845c79022 0x23601f808c8bb7)) (q (w 0x10bc4a48b2d0b8d 0x177621789ab0862 0x176454281ef0c09 0xd361a6834b0352) (w 0xbcc02281e50731 0xb343d445f185ea 0x7845c545f38e7e 0x2e3c649405180a2)))) (q (q (q (w 0x8d411b8b1083c3 0x17d619a8cc6846f 0x14d22fcc1091215 0x12042f4853d14de) (w 0x17fe2fa8541198e 0x17fc3cb879f135d 0x3004658416b82d6 0x1e943d184650ec6)) (q (w 0x14f42a0826f1672 0x5ac3d587970f3e 0x17e20b5c7930362 0x202a2ffc7970f3e) (w 0x187e3cd8533087e 0x17fe09c85ff198d 0xfae23f83eb1351 0x1e943d1846511fd))) (q (q (w 0x1e7c29e854104de 0x26bc3d583250f2e 0x1e4c0d887970f3e 0x17fa311c5ff0ec6) (w 0x1be424a416b82d6 0x1e7c515462b89e2 0x112c28446478f2e 0x2d5407280bb053a)) (q (w 0x19e4385802d0cc6 0x97413082850f1e 0x2cc0d88139048a 0x5ac6298661155a) (w 0x212059c5ff0c46 0x75402c82050a7a 0x4e405982371622 0x188c0b58c530a82))))) (q (q (q (q (w 0x21c14481ba810b 0x314c29e854102e2 0x19e40168aba8167 0x2cc11b8b111752) (w 0x188c62980850cc2 0x21609c85ff02d6 0x26c2059c61f0e7d 0x396240827313aa)) (q (w 0x1be20b5c54511a9 0x2fea0ddc79f0f2e 0x1274292420585ba 0x143c582423786fa) (w 0x1dec3b9891484c3 0x139448a42858902 0x13962c989e28513 0x17fe3ba83131075))) (q (q (w 0x187e3b9813f1071 0x188e50180d11595 0x2392328c1c91435 0x134439846618afe) (w 0x230435987368ccb 0x5ac3c946759092 0x8e4293416b8362 0x3372343c1b10696)) (q (w 0x1a263d287a91356 0x25d2318c3df0c61 0x299c54482a70b3a 0x299c15389ee8d43) (w 0x17a40fc83030dfa 0x1a842d383690666 0x15520fcc1711512 0x11bc0fc42a7844a)))) (q (q (q (w 0x7e40778b8a83f3 0x10fc39f40ef8666 0xb343b741f98f52 0x4a6094883a86d3) (w 0x1ce22d3c71b01d1 0x51c0a4875f135e 0x1cf2350c8a910de 0x2474302436986d2)) (q (w 0x1a9e15b82bb1522 0x13e236cc0cb1791 0x130a1d9c3b30776 0x31da382c1af034a) (w 0x19042728bcf0516 0x120c494476784ea 0x19ec14a87108907 0x7245ff866d15d6))) (q (q (w 0x2bf419d47af862a 0xcee2cd820104ea 0x1fae416849d1055 0x23b23f6cb2f1025) (w 0x13c437c47f98392 0x1d9e1008766911b 0x2fb4354842b053d 0x237c26184a30d72)) (q (w 0x239e2f786690e1a 0x1e92474c4d118bd 0x23be4238735028a 0x150c1a2866507d9) (w 0x1b6c37a86ff084e 0x30e439d8bff0cf6 0x1cb439287190e72 0x3fc68b43ed828a)))))) (q (q (q (q (q (w 0x199642088390e46 0x1c4c393872f01fd 0x19940a1814511ff 0x11941c283ec8ccb) (w 0x1cbc3938aa50902 0x23bc0d88b07028a 0xe1631a81bd0cca 0x14c21f6c2cd02ed)) (q (w 0x301445d466592e2 0x1c9e45988c71192 0x1cbe3af81430f51 0x24160b9837300bd) (w 0xb3421f88d711e1 0x2106675884091af 0x125c13783cf13f1 0x189e2788626879f))) (q (q (w 0x162c46d840f0ba5 0x19ec1a48a630d1a 0x154426d8bff0dfe 0x17522e9cbff0db6) (w 0x25aa488c3490a92 0x246e16382cb0b66 0x24762e6855b0edd 0x1374509827b0d6d)) (q (w 0x16042fb85b7170a 0xb9c19444dd8a36 0x137448d827f123a 0x146434683630cee) (w 0x1b6c37f86e90a36 0x2ffc385867303da 0x17dc3b887650ef2 0x1dda194c581078a)))) (q (q (q (w 0x1ae424f84ff07ea 0x9fc28d8a130c1a 0x1d943bc867303da 0x16041e285f70ee2) (w 0x17dc2dc85b5035e 0x17dc195858111ca 0xd043b7432b8f0a 0x136c1c685b70aae)) (q (w 0x10e43bb43638bee 0x1b6c37a83630652 0x17dc1958bff0ce6 0x1df2194c7850b02) (w 0x23542e887bd0a86 0x1dbc03282310ed2 0x4e40a987630e2a 0x17dc5ff86f50db6))) (q (q (w 0x125455087148657 0x17443b9877b04de 0x17dc5ff86db08ca 0xe9c4fc43638656) (w 0xd8c4a3877f0926 0x11942b087730ef6 0x1e142c083290656 0x10fc3bb43298ede)) (q (w 0xca41b4873d13da 0x25f435443298f0a 0x13441608cd502fe 0x5fe2fb85ef0cd2) (w 0x724476890717d1 0x8741108a248583 0x282a110cbd50582 0x192c2b282c18de2))))) (q (q (q (q (w 0x143c18c84fb1812 0x17bc30a8bbf0d9e 0xb02195c315128e 0x4b414e42c18c96) (w 0xadc1238227180e 0xc542f786690d06 0x1594345855086c7 0xc6427d8c090656)) (q (w 0x18545df86cf12ca 0xc544a384130bde 0xc6628781ab0772 0xee418c838f14f5) (w 0x1c4437085510576 0x17bc3418bbf12ca 0x6ac18a89470826 0xf5c44143198a1e))) (q (q (w 0x10ca1c6c69909ee 0x2541fd86090036 0xe2c1c8838d0ae2 0x229c43687db0d1a) (w 0x281c37388f30e06 0x251c20985471982 0x73428781ab062a 0x1c1a0e6c69f1066)) (q (w 0x7341b083b5093a 0x6ac5df86cf0a9a 0x330428782c10c96 0x8ac0b488330a8e) (w 0x736453822f0fb6 0x734371872b1105 0x192c1608251131a 0x21b43ed83190656)))) (q (q (q (w 0x33042f78615114e 0xc544a384130a8e 0x20cc45e850f0356 0x7341b187a8839b) (w 0x73641985471982 0xcae09b80630b95 0x39409580591699 0x120424a8a6f166a)) (q (w 0xf6411886e080b3 0x22941f5847f0e6e 0x33f442440e590d6 0x30c405412b82a2) (w 0xd9437c8bca86c3 0x11b434e86f886c7 0x11dc5c3438d8406 0x87c16482e0871f))) (q (q (w 0xfee2a087fa8723 0xa0c00c82eb04b5 0x37406f829d007e 0x23ac31086690e36) (w 0x205c06880e310d2 0x147a00cc43f0f4e 0x141c2f440dd8776 0x280c175829c81bf)) (q (w 0xa0e2f786690182 0x1e9c1ddc1b11405 0x127e05d80e301e2 0x6c44248ae111a9) (w 0xc2c18382a9061a 0x127c3fd81db15ca 0xfec13442a981c6 0x4da154c2a90d5e))))))) (q (q (q (q (q (q (w 0x39223cc86908f2 0xc20c449f829e 0x6c450180f1000a 0xfec15487a70176) (w 0xb0c14f42a981c6 0x13762a187fa8587 0x16205cc43f0171 0x151c43588a50256)) (q (w 0x754077819a89ef 0x1eb40c781b48337 0x21c18189fb16ee 0x1fec4358d1a836b) (w 0xa3468287ac8a3f 0x22940da81db0a3e 0x6d62a380870ff6 0x275c06084790539))) (q (q (w 0x1e9c0cd81b5102e 0x2544189831f0552 0x26bc27b875d0f06 0x8c433186130e6e) (w 0xfec170870b11e6 0x21ac45288a30fae 0x6d618685fb0ff6 0x298c4a382810739)) (q (w 0x30bc460431f8c96 0x1fd42768b0e88f3 0xbac47a44f78b92 0x147e0d88a03073a) (w 0x229448a8aa519f5 0xc94684454d90d6 0x1534249814f0f06 0xc3415e875d0896)))) (q (q (q (w 0x6c446388d505c2 0x23022b2c0e30ce2 0xaec30845b98a7a 0xe742038517057e) (w 0xddc54285d70bb2 0x124c4e684650a9a 0x21ac45288a30fae 0x19ec42488bb01c6)) (q (w 0x15360d88bff0dfe 0x8c45b18b590e6d 0x21ac45286e104c2 0x22422e8c3d909ba) (w 0x271c4408407090e 0x153421b85d11182 0x21ac45288690fae 0xf6445d84dd1166))) (q (q (w 0x1a645ff86db1092 0x121e0d888f30e06 0x1aa22a6c4910925 0x110c4638b630ffe) (w 0x10dc0d884dd0882 0x1cdc11885648bef 0x17dc1bb8b350792 0x2454249854d1182)) (q (w 0x21ac45284871192 0x2a3a243c8490526 0x2f1c47a8831061a 0x30447182bd082a) (w 0x54c3d387830eba 0x23ac5ff867b02a2 0x21242438c250bde 0x112c3ae44158362))))) (q (q (q (q (w 0xb8433882bd118e 0x2c0a243c1b101c6 0x153620a886b114a 0x2ffc37f8cb11091) (w 0x2a9446480e10f06 0x21ac4528465122a 0x159661788c11176 0x30447182bd0119)) (q (w 0x1e0c0a987a70eba 0x23ac118812b0e6e 0x17bc243867b0c3a 0x12540d8884917fe) (w 0x1f5c2a684370aca 0x105407188a310d2 0x231a046cc2f1182 0x54407288910032))) (q (q (w 0x6d446489f10f06 0x13c43ae82bd073a 0x23445d829301c6 0x665ff867b0bde) (w 0x396192849f0f05 0x13da20ac4811525 0x232420a89510336 0xaf4463875d01ca)) (q (w 0xb843388487056a 0x6439b823111aa 0x23445d80e30ff6 0x25d200cc84908f2) (w 0x234070836d06d6 0x1d7200cc3fb0032 0x26d44fc88c707da 0x1374459886b114a)))) (q (q (q (w 0xa92046c4371092 0xad4186850d1722 0x21ac17088d50aaa 0x1b6c1ec884901c6) (w 0xc9a070c1b117fe 0x8c439b8b350882 0x137443588a501c2 0xe72070c5471092)) (q (w 0x1d7416680e5836a 0x231c5b18675135e 0x21ac452854701c2 0x2ffc36d884901c6) (w 0x38626e88810362 0x220407089251181 0xb3421f848a81c3 0x6c407180e4836b))) (q (q (w 0x26bc3ae40e59092 0x229426882cd0cea 0x212426e88b310d6 0x1f8a152c5471102) (w 0x22441be83d7073e 0x22cc440886b114a 0xa9446383a509ba 0x2ffc36d80e101ca)) (q (w 0x16e40d888f30d32 0x3841d240e58ff6 0x22441b087a681c3 0x2dec4d782a58eba) (w 0x22040d8886b114a 0x10dc07284dd1166 0x3863fd85b901c2 0xb3439b826f0eb9)))))) (q (q (q (q (q (w 0x231c39383970462 0x384424886b114a 0x23045ff86db086e 0x251a072c1b109ba) (w 0xd0437889a30b1e 0x38c45187d7063e 0x1bfc07088c91092 0x2d82193c1b117fe)) (q (w 0x154441884cf0552 0xb141648327141a 0x1b6c42480e3056a 0x6440b81b117fe) (w 0x16b407088c90a1e 0x27c409587828033 0x112c3ae8019069e 0xfec33d88bb01ca))) (q (q (w 0x6c407188c117fe 0x30bc07088c91092 0x11b40464019892a 0x6600c8c2f1182) (w 0x1b6c2e885411175 0x6c43fd88c117fe 0x6407088c91092 0x22044fc82a4811b)) (q (w 0x10dc00c808d07c6 0x1374459886b114a 0x143c4dd40198362 0xad42a088bb0e4e) (w 0x212407187fb05c2 0x1b6c00c80e11192 0x137461788c117fe 0x32c43c1408d8362)))) (q (q (q (w 0x123c24b846502a2 0x4ae238849281cb 0x6407080e51191 0x1cdc0d88bff0dfe) (w 0x30bc460808d0462 0x1fec2a088bb1092 0x1a342338cb081cb 0x101c4f984d30f06)) (q (w 0x3941ec8b350dc6 0x150439b88bb063e 0x1bfc0468231045e 0x6461788c117fe) (w 0x6c442480e11192 0x1fec07184dd1166 0x21a445188a510d6 0x150c3f340198fae))) (q (q (w 0x3861cf82ee811b 0x6fc22f8cf9060d 0x143c4fb84fb073e 0x9341fb857081c7) (w 0x1b4c36a85fd0d0a 0x6b42a48521152e 0xe2c021801f03de 0x1c3446f861915d6)) (q (w 0x4d41db8a070dce 0x109409b40e5893a 0xa962c08946849b 0xa263b382891289) (w 0x2832154c4810925 0xe72164c231028a 0xc9e3a481b10ffe 0x621b0ca090e25))))) (q (q (q (q (w 0x72418d436d8782 0x91c12782208637 0xc6c32a86cf04a2 0x2092110c5ef0e1a) (w 0xbe612882f914ca 0xf06237849107c9 0x11721f2ca731045 0x15f400c43ed88de)) (q (w 0xfee237891687ef 0xfda203ccbb0031 0x10561f9849b0ad2 0xc5e18b824b05e9) (w 0x10964ea8bdd0bcd 0x342a233c90d0031 0x17ba23cc71b0362 0xfcc35144878362))) (q (q (w 0x6cc0d8895b11e6 0x224c068837d13be 0x274c40c88b51106 0x1ea429e85410df6) (w 0x17bc3348c108367 0x34444944918362 0x6c446a82190922 0x91440c87a9061a)) (q (w 0x12464e983070616 0xcc439c81910d69 0x212c248893f028a 0x23ec3d48307158a) (w 0x6ce437830b0366 0x12464d1863313ed 0x232c248853d1185 0x1b3c2b883f307da)))) (q (q (q (w 0x2ffc38686e90dfe 0x150445e849d0e16 0x22d41228307061a 0xc2c0d881b30032) (w 0x124634a80188367 0x213442282a5108d 0x1e4c2a28886893f 0x235227bc50909bb)) (q (w 0x20bc42388f71256 0x112c31345218362 0x210409c8b7c8a8b 0x153641c8cc7037a) (w 0x331c42088390a89 0x15122b2c139037a 0x21042b2813f0ee6 0x159609c81bd198e))) (q (q (w 0x331c42087970a89 0x15162b28139037a 0x189a2b2c71d1075 0x21040de8cc70c3e) (w 0xd1c354457d8272 0x136c21d83dd0aae 0x19ec36d86ff084e 0x1eac323832517fe)) (q (w 0x1e943cc87a9135e 0x1e743ca87890f26 0x129c2be87630f2e 0x151466381bd1082) (w 0x6ec13743dd8362 0x6f44208797084f 0x112666383dd0892 0xb1c1658a8b17e1))))))))) (q (q (q (q (q (q (q (q (w 0x18aa2a2c1b10692 0x110c224861f166a 0x6f4420813907ba 0x192c2a243dd998e) (w 0xd9421344438d1a 0x210409c84278f2e 0x11261ee8cc7037a 0xd411d897b0a05)) (q (w 0xf3c22589f9079a 0x4fc1b2826f19e2 0x210409c84490c3e 0x6f41ee83ef198e) (w 0xd441c8362806b 0x4e44208cc707ba 0x1cc40a28842806b 0xd8e565878e8477))) (q (q (w 0x1e4c3d587110f21 0xf360d88cda86cb 0xf3e38b81430e25 0xf3c0a581450e7d) (w 0xf3e19487808297 0x211a1eecb651171 0x149441544498c72 0xadc2f84545905e)) (q (w 0xea2bec1a904a2 0x97c00c458f81a2 0x98e131801884bf 0x622bcc5790031) (w 0x15ec00c45778aee 0x129625280188af7 0x622d4c5610b51 0x6c41a745b991f6)))) (q (q (q (w 0xd260d88348869f 0x62138c56104e1 0x6c42dd45938b26 0x16d60d885b48b77) (w 0x622dbc1b10b6d 0x158420243ff87fe 0x100e2018018880b 0x15522bac5750031)) (q (w 0x6c42a745558362 0x17460d885d88a9f 0x17522a8c1b10aa1 0x6c42eb45d58362) (w 0x99e13380188baf 0xd2a2cac5950031 0x6c42ab434b8362 0x17662b089c88aaf))) (q (q (w 0x23d22f7c9eb0031 0x28bc00c45f78362 0x18464e580188bf7 0x6230ec1b1142d) (w 0x7cc00c45538aa6 0x18862b08a3083e7 0x236a319c1b117fd 0x6c438546398362)) (q (w 0x19d60d8870c8c8f 0x284233bc6df0031 0x158435246858ac2 0x1a5656080188d17) (w 0x2a621d3c561074d 0x15843f1469d8ac2 0x1a960d88abe8d3f 0x62357c5611489))))) (q (q (q (q (w 0x158457245978b2e 0x1ade2b088ce8d6b 0x23822efc5610bbd 0x9ac00c46d38362) (w 0x13fe0d884fe84d7 0x6236ac1b11201 0x2c8400c46df9276 0x1b0636080188e0f)) (q (w 0x622d2c5610b49 0x27fc00c470b971e 0x1c763e880188e1b 0x62393cb4f0031) (w 0x2f6400c47379656 0x1da62b08b128ebb 0x2e623b8c5610f59 0x2ecc00c47778ac2))) (q (q (w 0x1e9e55c80188f07 0x301a3d6cadf0031 0x6c45e347d18362 0x12a62b084a88faf) (w 0x19b23f1c5611471 0x6c446a466d8362 0x9d613a80188fcf 0x62320c6410031)) (q (w 0x166c00c4485890a 0x1fd62b08a368b37 0x2baa0b3c1b102cd 0x6c451647fb8362) (w 0x20c60d88966902f 0x290a424c1b11435 0x6c44e248698362 0x15840d88b6690d7)))) (q (q (q (w 0x221e2b08a809103 0xcda448c1b118c9 0x15841cb43378362 0x224e63f8018872f) (w 0x3112354c1b10d51 0x324400c48a38362 0xd9e2b08366914b 0x62459cc930031)) (q (w 0x158411f48bb950e 0x23062b08c96847f 0x62463cc5d0031 0x2a400c48c9992a) (w 0x233e65680188153 0x6246acce30031 0x312c00c48db99c2 0x23ce65e801891c3))) (q (q (w 0x1c0247ac561164d 0x274c00c47018ac2 0x10662b0841891f7 0xb82480c56112e9) (w 0x75c00c42e18362 0xd7e1af801883af 0x2802486c9450031 0x6c442a491b8ac2)) (q (w 0x6660cc801890ab 0x1f6217bc1b105ed 0x6c441e47d98362 0x15762ae8018907b) (w 0x4d2405c1b11015 0x2adc00c41358362 0x6762b0819c923b 0x623e1c1b10f85)))))) (q (q (q (q (q (w 0x6c401c4105820a 0x5962b081648073 0x6205bc1b1016d 0x28c00c405380a6) (w 0x1e360d8878c8147 0x2ac248fc1b1159d 0x15840dc49258ac2 0xeae2b083aa8373)) (q (w 0x62015c5610055 0x6c441241198232 0x24a649b8018904b 0x62349c6930031) (w 0x6c431142018402 0x14602880188c47 0xe723a8c1b10ea1 0x6c4059439d8362))) (q (q (w 0x18c60d886308167 0x14c2499c1b11a21 0x139400c45318362 0x7860f0801889cb) (w 0x621a6c1b10699 0x6c41c844838906 0x235e0d888d68723 0xc62328c1b10ca1)) (q (w 0x6c433243198362 0x24460d889108ccb 0xa9a3b3c7670031 0x6c42e942a78362) (w 0x24d62b0898a8ba7 0x623d7c1b10f5d 0x6c4160433b8676 0xa0e0d882828583)))) (q (q (q (w 0x66a473c1b111cd 0x6c418f419b8ac2 0x3960d880e4863f 0x622b0c1b117e1) (w 0x6c418d40198512 0x8860d882208513 0x1c8a0d8c1b105f1 0x223413742f99872)) (q (w 0xbc40f2841a8637 0xadc14b86050622 0xbc630a86830576 0xc1a446c8f7105d) (w 0x1bfa135c26b19ae 0x16042db48f78c66 0x24ee15e839c926f 0x17da2ebc57f0bad))) (q (q (w 0x14ac2d0493f84a2 0x14ae0ba85e90bce 0x168633a849d17ed 0x19ea4a2c87b10fa) (w 0x1b4c41549498c66 0x255c49e494b905a 0x18624a8c7a10f46 0x12c2a8495989a2)) (q (w 0x5b420f404b8aaa 0x20ac62f880082db 0x9440b2441f905a 0x317c401495b9006) (w 0x25a6376840c92cf 0x259e42189671089 0x18e2499c2511265 0x200a4b6c57b0afe))))) (q (q (q (q (w 0x276c3454975828e 0x25ee18687e68d17 0x6d411f89f90e89 0x201c40788190d3a) (w 0x14ca4bec46f0076 0x51c4be49838896 0x8fc4fc87450ed6 0x201c407846f0d3a)) (q (w 0x8fc4fc853292fb 0x201c40789830d3a 0x25f4401498588de 0x150c037850292fb) (w 0xdfc1bd8431029a 0x1c3c3e188110e06 0x26d41d888091016 0x1ec4406898512fa))) (q (q (w 0xec21b8807101e 0x3c41dd878e86f7 0x25d421883f308ba 0x26d4236844b0e8a) (w 0x1c3c381880f100e 0x260c3b5803b086e 0x20541f1855e86ff 0x175410c85490a1a)) (q (w 0x40626783250202 0x200a1f1c2a51029 0x27b2080c9f90202 0x206c1bf88190ffe) (w 0x1e3c080843706f6 0xdfc40c8b810b6a 0x206c31986f50dfe 0x201c407876b06f6)))) (q (q (q (w 0x29bc5654101886e 0x203c4fc81010f1e 0x16b44f687ff100e 0x26a4565437b886e) (w 0x203c1bd8819088e 0xdee3c78101100e 0x203c40389a906c5 0x200a1bfc101088e)) (q (w 0xfcc22e80f10cd6 0x1c3c30987030c5e 0x1d14240878f0076 0xdec40d837f1032) (w 0x26bc56541018202 0x1e3c1bd881b0202 0x191a080c807101e 0x9bc38f437b9242))) (q (q (w 0x1e3c09d813d0e8a 0xdfe3b58807101e 0x201c40783c70c4d 0x1d1409e871f0272) (w 0x203c1bf862b0276 0x4ec3a2813d0e3e 0x1e3c3b58139100e 0xdfe4a483488277)) (q (w 0x4ec403880f1671 0x2d4090809c8277 0x16c03f8d12813b 0xd8a01bc037154a) (w 0x274073407f8276 0x200a02dc05b13f2 0x1fc3a2878f0286 0x2761f9857680ff))))))) (q (q (q (q (q (q (w 0x1b4205ac1511815 0x39e31986f50ffe 0x203c073853f080d 0x2cd440a8101100e) (w 0x2ce45a1839307de 0x201c05a815107d6 0x11c424a40e7901e 0xe72073c15101ce)) (q (w 0x39c5654121862a 0x25ec13a40e78f1e 0xd8e11582588277 0x11721c9c8df0ce9) (w 0x10ba1e3c7ad0152 0xec31c82bf159a 0x101e32389210526 0xd2c35380750bf9))) (q (q (w 0x20cc03786d90d42 0x1e144418bbb1096 0xa4c43688a70fb6 0x121c33486550d06) (w 0x101c21b89dc8c4f 0x140c0b9803b0c4e 0xf1c1f982930a7a 0xc3419c85531652)) (q (w 0x30dc4798a890afe 0x14b423785e90526 0x1fdc2af43398a76 0xd7c0fd858309d2) (w 0x8042c9873708ea 0xce629681730672 0x208423080f1066d 0x27741afc35d06b6)))) (q (q (q (w 0x30dc29685e9061a 0x16f40b9859d0672 0x157a1e3c46f1512 0x16741af83c7138e) (w 0x30dc544830d03f6 0x14b40b9846f0bd2 0x4e41e0435f8672 0x208440e850b073a)) (q (w 0x21145c188ae878f 0x944179866d12ee 0x121c3348615078e 0xa4c29e85390a06) (w 0x1694199830d02e6 0xce629d833906be 0x210a142c2850bd5 0x167c206435f97ea))) (q (q (w 0x18ec30686ed0d96 0x307a1e3c2b70576 0xe7440e4407843e 0x806237820088c3) (w 0xa7614e8beb0535 0x2bca040c02d0101 0x51c3bd4345868a 0x5240fe44758eaa)) (q (w 0x2b1a0a4cb15176e 0x14cc40788070636 0x13a615f834a83fb 0x212a296c6a30e1d) (w 0x26b4426449f893e 0x23dc4d145538ab6 0x10ec15c896a8b07 0x12b447283d10872))))) (q (q (q (q (w 0x1bdc26888570f8e 0x19d44b28889125e 0x5fe32386bf02fe 0x22b22cec50f0b41) (w 0xc3418a8313050a 0xa1625d84bd06de 0x88c2af83ef176d 0x5cc0b781750432)) (q (w 0x89445084bb0972 0x12ee0f581d28973 0xf86032807707c1 0x46a2cfc3d90a9d) (w 0x5d40b78b150972 0x25843d945bd82e6 0x5cc0b78175056a 0x32cc2258bce8c4f))) (q (q (w 0x1a861be88788c57 0x1a8e41482850739 0x1a8a01cc2b50071 0x5bc58a82930c4e) (w 0x2c52351c17302ea 0x5d40b9816f073a 0x34454685f68da3 0xc943bd81091622)) (q (w 0x32143f086d1061a 0x2c5414986270d46 0x5bc0ba81730f8a 0x228408480e28d47) (w 0xc942de86cd0ef6 0xe7417088890dfe 0x2ee444e849d0c66 0x1f8458a85430a82)))) (q (q (q (w 0x12dc25e870d190a 0x5bc0ba86a3101e 0x12e417040e382e6 0x5d458a80e30a06) (w 0x1012071c17302de 0x1f72368c37512be 0x1234342474588e2 0xdd41b98b1110f2)) (q (w 0x1c340b7817502e6 0x25323d6c4b7097a 0x32143f08b150972 0x1dec0ba817302de) (w 0x38c15a86d10e8a 0x203c25b84bd0e1a 0x16f445047b38d46 0x150444e85830fce))) (q (q (w 0x1eb423287b30a06 0x1b443a2877b064a 0x32143f080e3056a 0x2c5425e84b70e1a) (w 0x203c0b7817502e6 0x1a844aa40e38d46 0x2f9c450817915ce 0x1f9c15a86bf0b7a)) (q (w 0x150c5dc839d0c8e 0x20a414286a3101e 0x5d40b987c5162a 0x1f9a350c0e302de) (w 0xa1435085030972 0x5bc58a80e31052 0x1f9a350c17302ea 0x5cc58a8829050a)))))) (q (q (q (q (q (w 0x1a8e0b780e302ea 0x1ab41dc858b08d1 0x192c1308583128e 0xb1c268889d063a) (w 0x259457385411622 0x222433a82b50cde 0x22842a18bb9073a 0x1a8c25c85bd0a06)) (q (w 0x321449487e1048a 0x38c41482850d42 0x5bc58a87c7095a 0xeba071c17302ea) (w 0x117c3bd8127009e 0x4e41b984650226 0xa140d587d101e2 0x24a4414833d048a))) (q (q (w 0x2c5425e84b70e1a 0x1f8444e850f01c6 0x5d40b9816f190a 0x1dea089c53d1142) (w 0x1a1423284711962 0xdcc2a0889d0226 0x22244978b1506ea 0x5cc0b78c850fc2)) (q (w 0x44e29e88a102ea 0x5220d5c4370b69 0x124c24b847107de 0x27b40bf84371142) (w 0x5cc0b781750b02 0x1e7a0a4c0e30272 0x198c4948245149e 0x22a40a4880f0c8e)))) (q (q (q (w 0x44c40786270c56 0x1f1464287e1162a 0x44e0b7817502e6 0x44e08985431131) (w 0xeba0a4c131053d 0x5220bfc3730a7e 0x13c0bf8bb90306 0x11c422f81271622)) (q (w 0xc94414877b0212 0xdfc331830d050a 0x4e440786270c8e 0x12e464287e101c6) (w 0x5bc58a81130a06 0x10120a4c17302ea 0x12f425b870d142a 0x9143e8417f86ea))) (q (q (w 0x10142188929025a 0x35c07684370f8a 0x27c15a87c9005a 0x20a427382850e22) (w 0xdbc0a1875502fe 0x4e442d837506e6 0x12e464287e101c6 0x5bc58a81130a06)) (q (w 0x191c490814902ea 0x11741f986330cf6 0x5cc22f86e515ba 0xcf4093409f8f3e) (w 0x38c09c884102fe 0x3b60ba8173190a 0x117c076804f013d 0x13e0a4811308ba))))) (q (q (q (q (w 0x1d5415a802d16fd 0x20a43e481430e22 0x17408481031622 0xdbc0ba8905023a) (w 0xdd41b9817302de 0x15e2016c13910b6 0x71c0e0860514aa 0x5c13c82cb048a)) (q (w 0xa1438887d11092 0x42408188290f92 0xdcc25e836f096e 0x215c3e384ad06ea) (w 0x5bc64287e110b6 0x3c425c817502e6 0x5bc58a88a91082 0x140c071817302ea))) (q (q (w 0x5e319867b0226 0x11d454a81090679 0x12f40168017040a 0x1f84071813906ea) (w 0x44c28184b9190a 0x5cc0ba816f162a 0x5e319867b0292 0x13c00b81071081)) (q (w 0x2104071401781c6 0xb42388016805b 0x22741ec86e0802f 0x4e4450853f092a) (w 0x12e464287e101c6 0x5d40b78b150a06 0x14ec016847102e6 0x245a00bc113002e)))) (q (q (q (w 0x26ba016c91908e2 0x4aa027c01707f6 0x152c0db405d82a2 0xdec218409f8f4a) (w 0x20bc3f8881c81c7 0x154c2ad881c81db 0x47658083ba8227 0x26f2093c3c50f55)) (q (w 0x14243f8412d8b26 0x1e4a0a4c7a50f26 0x5c1bb416f902e 0x5d600b891482e7) (w 0x27e20bfc0171369 0x5c00341b7802e 0x71e00b8a3e800f 0x1a7a130c01712a5))) (q (q (w 0x5c3ea4285802e 0xcf600b8ad8863b 0x27721b7c0171669 0x5c5bb4373802e) (w 0xa600b802886eb 0x12121bbc0170fc5 0x5c1374405802e 0x11a600b847e84df)) (q (w 0x2eaa23ac0171671 0x5c46d447f802e 0x12b600b86f8890b 0x2e2216fc01705bd) (w 0x5c07f44b7802e 0x12e600b89ae81ff 0x3225ec0171351 0x5c485400d802e)))))))) (q (q (q (q (q (q (q (w 0x6e600b81b88aa7 0x17e21d5c0170755 0x5c1f5455b802e 0x16600b805887d7) (w 0x80a1c6c0170719 0x5c00c4203802e 0xc6e00b831a8033 0xf02213c017084d)) (q (w 0x5c46843c1802e 0x14be00b852e8b17 0x16a01bc017006d 0x5c05a405b802e) (w 0x2d606282c2802f 0x102404a8a7707f9 0x1cc1be880b0a5a 0x2f92161c3bb007e))) (q (q (w 0x160c1ce87e70826 0xfcc23343fd928e 0x17dc38182450862 0x106a062c0c50e1e) (w 0x9a233c7930a96 0x16f60b882d70052 0x17e63ca8077109d 0xd5428181c90269)) (q (w 0x1dc3ca462786b2 0x265c06887948c57 0x15f4529469f90a6 0x1fca350c315044e) (w 0x17e43f446a383ce 0x191c490869e8bf3 0xf5c1ec83a48d3f 0x15c21d2c35506a6)))) (q (q (q (w 0x18ac08246ad9246 0x1a7c4028627103e 0x150c29f88610fd2 0x12e4166874a8c4f) (w 0xf7c21b87250b76 0x21c442783a507ae 0x1a6436686f513ee 0x134436186bd0d76)) (q (w 0xd441aa83530a4a 0x14f4432883706b2 0x17ec286899a86a3 0xd544fb887108de) (w 0x22221aac86106b2 0xd4443683550d9a 0x217429e886510c2 0xd462fc85410c4e))) (q (q (w 0xd441ab83590d59 0xd561898c8e86a3 0x265a1abc5430bf1 0x131c0bc82b30176) (w 0x191c38182450d7e 0xd5c42e870f06a2 0x1a7c402835906a6 0x16f40c9847e86a3)) (q (w 0x1e0c9800686a7 0xd5e09b88d30695 0xd663a7866b10e9 0xb8211ac235042d) (w 0x12621d2c231028a 0xa40b043df88e2 0x2eba014c1df03b2 0x2604138416198c2))))) (q (q (q (q (w 0x2f0401f84ee84e3 0x23ac334871b0542 0x5043c944ef86a2 0x5060a587490e46) (w 0x17e63cb8ccb0e99 0x482313c54b0f19 0x87c54b462b857a 0x1a1a335c1ef044a)) (q (w 0x1fc2343c6330cf6 0x142234fc87f0c2e 0x1ab634f87f100ee 0xd4403a806f0bf9) (w 0x23c13d8a9100eb 0x149c14f829b0ce2 0x1f4c40a8ce71186 0x198c34f86ad113e))) (q (q (w 0x13ba343c6870c8e 0x121c1708071041a 0x101446244ef81a2 0x13041c485b4880b) (w 0x16f400344d789ae 0x57462787ca800f 0xe41ce45bd82ae 0x29a234fc0f70073)) (q (w 0x26cc64646ad86a2 0x211c446839c8d77 0x148410588488d7b 0x270a361c88d105e) (w 0x29c0508005040e 0x28645d86fb0a06 0x92c0f281a918a1 0x1f4442486bd0a42)))) (q (q (q (w 0x1e9444f87d30776 0x211c495888d105e 0x22c050852186a2 0x286081810b01e2) (w 0x1e940788479111d 0x1cd2050c0a1102a 0x1e9423d813d0636 0x4c050813d8f02)) (q (w 0x30ec65540a18206 0x19f2050c0a108f7 0x185420d834b0352 0x44520467d8d06) (w 0x2c9424687a48da3 0x284370c00b10fe 0x4f408e46e58806 0x11742388378823b))) (q (q (w 0x61c30443798c26 0x34452782a10522 0x2ac370429186a2 0x99436846e18142) (w 0x2c0429042658016 0xd4461087fa8a43 0x140c4d98b248da3 0x1be6050800b1876)) (q (w 0x16fa35dc0a10d75 0x2054068843508f6 0xfcc3d286bb04ca 0x1c3c38186f9111e) (w 0x22e2132c6e10142 0xfcc1bc447b893a 0x2da21bcc8250e1e 0x22c29088250162)))))) (q (q (q (q (q (w 0x1b8437282650142 0x1b94050837901aa 0x100435b46bb84ca 0x11c4056812506ee) (w 0x24c429080b1029e 0x1b94050808b0026 0x1ade06a86e104ca 0x15a437cc60914bd)) (q (w 0x10fc46f80fb00e6 0x19d41dd852d087a 0x1f4c45885bf1016 0xd44061887f113e) (w 0xfb421185a88ad3 0x2e74052828d08ba 0x1dc2818569125a 0x1aec35b875b0286))) (q (q (w 0x21fc050808b0afe 0x1e943728265105e 0xa36423888f0dc2 0x3ec03985630df1) (w 0xde421e843f11be 0x202c33a83bb0a5a 0x22c45885bf0ad2 0x21fc050889f0fa6)) (q (w 0x30c3728265105e 0x1e943ad8143111e 0x140c2a18351108e 0xde63d2887f00ee) (w 0xddc273828b12bd 0x53c23880ad024a 0x22c00985210162 0x1b8413286e50142)))) (q (q (q (w 0xdc02d40ad81aa 0xde410280ac806f 0xf2c24a405b851a 0x11c4091803715a6) (w 0x2c00980b1029e 0x19bc1aa88468017 0x1e0409e89fd0c5a 0x29422e40378f4a)) (q (w 0x4c01b84710016 0x2e132882f0142 0x230c03383eb0e69 0x2054128887f0c3a) (w 0xdc0a88b6e806f 0x2c3ad811d10fe 0x16c40a825101a2 0x1b94132882f0026))) (q (q (w 0xd12005c88f0f4a 0x60c05a4037868e 0xc3418a840480b7 0x2b61a8896e8143) (w 0x180a058c3510f15 0xd4400040b586a2 0x3561a886088003 0x1a3208ec3510c15)) (q (w 0xd442fe412386a2 0x4f61a88600824b 0x2982132c3510a45 0xd440e7428b86a2) (w 0x6161a88184839f 0x3d2146c35113b1 0xd445d140f586a2 0xde61a88ae2868b))))) (q (q (q (q (w 0x17b21e5c351120d 0xd442e5440586a2 0x96e1a8825a89cf 0x343a291c3511591) (w 0xd4417b456386a2 0x137e1a884de85ef 0x1caa2b4c35114ad 0xd4403c45a986a2)) (q (w 0xc661a8831880f3 0xcaa2e5c3510ba5 0xd44110432b86a2 0x3961a880e48443) (w 0x110a126c3510499 0xd44144444386a2 0xb0e1a882c28513 0xf021a8c10911f5))) (q (q (w 0xfec1bb43c187f6 0x80e297820286ef 0x2832297c2b5069d 0x1c5c3c887ab0446) (w 0x17b607b88488ba7 0x1f9c1a582311871 0x20b429b88bc8bfb 0x180645f8813108a)) (q (w 0xa82301c6731179 0xbdc45f460984a6 0x1862305c7df1156 0xfac39343938726) (w 0xa4198832d0fc2 0x1c74385896311aa 0x2472014c35110e6 0xb643f081f50212)))) (q (q (q (w 0xd4439d802905aa 0x50c01a81450ec2 0x1842014c84d0272 0xe720fac8350996) (w 0x14602882d5861a 0x7d406b82d50145 0xad4172884d106a 0x28e41a86c10de6)) (q (w 0x213405188a500a1 0x4da028c835056a 0x3c444a80770aba 0x184c1868893123a) (w 0xad4426870f073a 0x20d402886c1094a 0x1463d58051083a 0x244a051c7ef0a05))) (q (q (w 0xabc0cc8b8d089a 0x35e05182670e16 0x3c41ab80c31129 0x75418188fb061a) (w 0xb7416d87e10ec2 0x35c15a805105ae 0x28c426826705ce 0xa43d540518f56)) (q (w 0x1b4356402980a2 0x1f7c45583b10f86 0x22141fc83f5086e 0x10dc439817f01c6) (w 0x236586808c80a3 0xb8419182cb0c09 0x18cc33d8a490fce 0x35e03b81288147))))))) (q (q (q (q (w 0x148a071c2270e75 0x1b0a0ccc37d0912 0x15fc04e41f59602 0x1bba04ec8d90b56) (w 0x11417a42d58746 0x11d43ad404585e6 0x219c49588ef0286 0xeea16cc8470f4a)) (q (w 0xe62172c7d1052e 0x49430242f58082 0x2e941a182f286af 0x191c24386630c2a) (w 0x3942d0439984a2 0xb601689988747 0xec648b847719e9 0x5a21fac0bd01a9))) (q (q (w 0x4f434744a58796 0xf3e1e78786827b 0x1eaa2aec6650f49 0x4fc3c8462d9992) (w 0x734465468d8eda 0x540a287b8839b 0xd0c49f40158cf2 0x85c281468f866e)) (q (w 0x1ade397884a8d5b 0x16da30fc61f0f2d 0x51428446bb9222 0xaf414f42f985f2) (w 0x3b414187a48d83 0x19ec15e893b15de 0x183c32346c38c66 0x1cc145460f91ce)))) (w 0x7400f86d28517 0x1b960d48d028dc3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,1121499123834781831),(5,16107331696),(6,98967590600871),(8,1080966727188471920),(10,657604719695413281),(11,118760276205713),(12,9335174024612338483314),(19,1121499123901980838),(20,1135009922716500082),(21,8634112118189757710366),(22,1597626),(23,7674638261116055158919),(26,1277985),(27,6369444173129997105282663248683041),(28,55310754594347282367504410),(29,1491030),(30,9187451442788121706641),(34,1414163272303001611),(37,61146921975065661993044060364001869858),(38,139104932765880),(39,16979796113),(40,623997043438548106786780733462),(41,842273745968218226),(43,56825417187140971892138077),(44,626470204061529325038050975889),(45,93696215596118192817561625),(46,14496800913),(58,1751943688910815250),(60,23575750736072334194589702),(63,12214255649),(64,435806883542358035070301847687),(66,842269347316768798),(67,9335151511563211866284),(68,4462667441652123926058495919726737),(70,1892416),(76,13356357008817132494946),(77,131946630225967),(78,62480652945560966867165760774480781391),(79,9298239956232201437214),(80,41377089627486734568253672773764227131),(81,960679253881880512021227913248),(84,124255217016946),(86,264949393471234821048244518918),(87,10183021592041931055122),(88,14942407690241203429452),(89,6715299456501003444254),(90,1787947744971800582),(91,1657386792527667271),(92,12618117929805699014681),(98,626472919716927443170583044121),(106,1823976541990764550),(107,83566038097951),(110,2515288693821595278891962281033762),(111,1139531665628430507),(112,7505387883296789250697935456788507),(113,792357792782234157216927318032),(114,168799163856272483143475468774585410043938),(115,12215099446),(116,1523798),(117,7627097208897392872371151748735037),(118,8855274856800871374880),(119,139100771770541),(122,15089589791726120427526),(127,132504171552921),(128,119309226369078),(130,102816619053134),(135,990907379225952402),(137,138550948626493),(140,102816619323506),(141,1974318),(142,1841990940500246534),(143,282282369181081190045405478946),(144,562985691509096480),(145,1837523629186318408),(146,1751918947952836614),(147,9297681492835977363486),(148,10201186337),(149,14496825501),(150,76473745650164371560136818),(154,58830449360938),(155,1288047087694594070),(157,76473745560028597203632160),(158,1472695771055865862),(160,10201727009),(164,9150666024529219026974),(165,83572547919905),(166,2332724718724998253256490438705158),(175,873790146729820294),(176,1035927976698830887),(177,873796743799586950),(178,8634112118189757825074),(179,111234457600773039487164461),(180,14905419600110310195234),(181,1080943079432912926),(182,9335174029561080242357),(183,1116992767172804638),(185,116561924391106),(186,139103053611202),(187,544997684231733304),(190,9335174030109896532046),(191,136903761952962),(194,255045873156951779398740230154),(196,10846928735012546469894),(197,10847144907794660253702),(198,411078048925822023393198867443441444667426),(200,788223404620783751),(201,1121499123834757255),(204,56826829551951518652948251692926992411),(205,1139513521807401075),(206,72544293987523164351414387),(207,623978908260229533159916798086),(213,1693472765024043112),(216,8117089873214856159274),(217,74961887160650264221007992),(218,76472675203001115532853273),(219,119310703411353),(220,134704939663475),(221,14832697374),(222,10470162465),(227,1139544861982654658),(230,623996741834561727563032961079),(231,17531121683048928624328710),(232,10994736874783114616842),(233,10994736881380184383498),(235,1139547610090717298),(240,69520134538887693346193522),(246,563016481593196636),(249,1139542662825287794),(250,1080966175620202543),(251,10551929455767118389273),(252,1116976276444995614),(254,819698566514860055),(255,7674696811761380761736),(256,139104932438130),(257,1121528811386831005),(258,136905573720217),(266,1053928081825472543),(272,2535581007247792588184223685558303),(275,11806479192865622130720),(281,2271877479334687806636249575604240),(282,788225053955506321),(283,886401642377635721902182555727),(284,11806425149670160719904),(285,1035907085977788447),(286,139104597401805),(287,15906480243),(288,8486344547653704138899),(289,1053968764360220736),(294,5800912757965985043332850650333190),(299,11289668611578937106450),(300,282280554095039643588122443794),(301,34456525915544701768908806),(303,100617462112370),(304,1139547608882626720),(305,102816485367922),(306,309521584144435491191459741730),(307,102816619585650),(308,128655411044499),(309,58639839069350577686233202),(310,950361788171845811),(311,120959299428497),(312,9335043393282626437235),(313,139102717714577),(314,1139547609687883890),(321,18438295717155610491609113),(322,1121515617784447091),(323,103916131229862),(324,2535566149850188328264132368547871),(325,15089792469102850465819),(326,299613227610234533879222730786),(327,11806461178465904492561),(328,421969577030705656456758333513648002187274),(334,767611684168065468537604784168),(338,4612231017211802509372),(339,13577312604387119996975),(340,139102717739165),(352,170161124192880507379636556270046649131042),(353,282281462007011051268118667286),(356,4612194960923368349713),(359,2028399433919380983149711151349784),(360,614054529363309102598229131288),(361,2434136759790973803798492227059736),(362,13355924648407215857675),(364,16107044897),(367,1121498023584948377),(368,35737886392352),(370,18136064266755552825303066),(375,7505387856700126030729720984199195),(376,589433529093262897542433812401564720250903),(378,32040223802814887383883816),(379,145657469609199642671983077534381105168402),(380,9150404794861318774817),(395,11585073224685896048666),(396,170161124172583240076370522944585802842146),(397,13020373137),(398,98968060395688),(399,67959316865511071794822338479277752352),(403,9150404799259029536792),(404,9150287690829002579996),(405,963203790936997240536834424849),(411,517946946456313882),(412,139104395567159),(413,76473745587108477003858034),(414,119311106113690),(418,511805451490984386646572047264783700131874),(420,1441187618913452080),(421,1441187618913452064),(422,64475265903537215234865257122017591328),(423,1441187618644951072),(424,842273747042017394),(425,9187320822454533054599),(426,11584848044704326213661),(427,247603725516224686323537100806),(428,10552222200190539653146),(431,108207346826211459141656623),(432,83572547641368),(433,18943791099827918721764524534394060818),(434,11807051216538550272030),(435,8634112117636982112294),(436,702645112874147868),(438,9335174026812032729202),(439,116562259886225),(441,1085488470972596418),(442,842273747646120104),(443,1139547055905251443),(444,411077715827796721407849408258558233034758),(445,343),(447,35738154893360),(449,12027664488512367419398),(450,9150580456142808555551),(454,136905372483744),(455,139101778436253),(456,292759817054060569),(457,517972787999858726),(459,76171182108771461058199608),(460,34759015656392788417978390),(461,842273747377512595),(462,35738154893344),(465,20605366676720917908702815054700265506),(466,508942495779119121),(467,15772262515),(468,120960037904523),(469,9335110966519497171059),(471,128656552321162),(472,16980140218),(473,1630361895557537869),(474,1630361895557636173),(477,17594266632214),(480,16980517024),(482,563013732679901276),(483,276899572657911084732245871725231149004965029429477410),(485,1823983689890258962),(486,11806425149670160793647),(487,9298276037809067155484),(488,13872496542763753201720),(489,131944684052510),(491,1504246261309063238),(494,9150666053128802877545),(495,118761215754397),(496,12396576850888909774879),(497,594266229594006014790428229686),(498,886421286979415036864695296047),(499,544997684231667760),(500,2028471242300489109506482273075206),(501,1121502970581852305),(502,16980263066),(506,122404993754203550075928582),(507,124258908258418),(509,2072771),(510,20771621605576233774097302412956287008),(511,14295916658),(513,14161174642),(514,14351814606019314769930),(515,32702437332454480851705718958408879864043574444066),(518,921139219441970303187357696050),(522,97863179329587),(524,1053926984999059571),(525,1441187618913386528),(526,1925166),(527,7261682063565781206096727329161263),(528,4612194960923368480800),(530,76473708666597082888667288),(531,1085455481395355678),(535,1540279456911474758),(536,1540279456911474710),(537,1540279456911376406),(538,1540278906820018198),(545,284383376665048475588053373827342429686508180879081506),(546,1139535512979595432),(548,108207716328559133046915136),(550,102816284008587),(552,12483428410),(554,995407130697097386),(555,100063678767134),(560,837702519932518432),(563,11806997150253545947166),(564,1121510669444972701),(569,103366957998188231465033759),(570,106663165239441),(572,391843406298734618),(573,8855491060922825105507),(574,1504317188130594886),(575,98967590625448),(577,1139527816330846322),(578,6936818041063652671602),(579,432),(580,12618090908207934595091),(581,76472675203001665288863776),(582,15771230239),(584,842266599142613106),(591,76171477301774759091503164),(592,194621209362531),(593,194621209395299),(594,247603725626923168463912689682),(595,704545),(596,1062978718233084019),(597,7822360846232900337695),(598,14832697538),(603,842273747042107549),(604,139101241286801),(605,10994750418568285085706),(606,1121506271398437009),(614,11437499272096353927190),(619,113652235457531251960594505),(622,1080943079164477470),(623,136123747942639491146247041674998074916870),(624,891425031574052344718489354278),(625,100616656707630),(626,1139547609419292786),(627,14351832620417824284678),(628,11806461178467179749408),(629,9150422813657874776121),(631,2312410116030310727779912348074015),(632,13490135185),(634,1121530462131069129),(635,9150666024535728586782),(639,63779392733266),(640,1179695),(641,1425454),(643,15906463915),(644,136351656124446),(645,1116994974383554617),(654,277331515939561726010775109666),(655,19647221536770239666315286),(656,8855274910680901091346),(657,23878424912840908148531218),(658,13208413754460270772294),(659,1117024661197946937),(661,76473450412170705508991157),(662,47834259308566),(663,1441253589946597408),(664,113648177664727395913367582),(665,12215058455),(666,1080994218401956012),(667,96718677800160054364004384),(674,886437612163849164542370693178),(677,131951059410974),(678,10469507105),(679,1657386792527921232),(680,1657386792527921200),(681,106663366598810),(682,1657386792527724592),(683,1657386792259289136),(684,1139547611097038878),(685,106665178562717),(686,931007081019907739284209598494),(688,7708226811039945284971416212938800),(689,2535600816101810032318700593831970),(690,85767141728287),(692,2028436574538595664740951072702495),(695,11437229051169768464411),(697,245128752427198072621331791882),(698,134704335839346),(699,134155586912370),(700,134155586650226),(701,134154512908402),(702,427413762655321143917864083924467887513646),(705,563012083009683516),(709,1121510670116339872),(711,100059249369111),(712,10884029392041627942946),(713,139104933027954),(714,136905641074802),(715,1121520564580032626),(716,37783396502000237560561704),(717,1139534962821079154),(718,4612203994514123972650),(719,1657439569421631592),(720,517973337956999210),(721,9150404801458388541468),(722,9335169526508390031475),(723,10552375309931271938074),(724,15053052125886106181711),(725,12618036865563303231567),(728,128655411232915),(730,1693419988130267224),(731,1693419988130267192),(732,7158178972145177116786),(733,1693419987324829752),(734,1612415116274950179),(735,1080990361923018823),(736,139104932995288),(739,1035927976699158551),(741,170161290326085189071339062072786997805090),(744,1711436585126035516),(745,76169189473071141583323166),(746,1711436585663037500),(747,1711502556964552764),(748,9298280537014675341427),(749,1540347076943732758),(750,12618608874393092939858),(751,134705007009907),(758,270248416054075421),(759,1017928977057505394),(760,52174349017582079009859655311515041832),(761,1116976274834137118),(762,1139514622124163105),(763,30790016974870),(764,13087473697),(765,1139547610761887858),(766,792356585258722906247658962976),(767,85767141957691),(768,792357796619918102712984354848),(769,74962034455346687356141628),(770,14315123789751604543522),(771,2312442300355490579888528234397719),(772,11437499269896189689875),(773,343043508290350041451459899711208093335570),(774,15089887040847405711394),(775,164715609238867092016240209018022726516770),(776,842273746773524594),(777,3514655),(778,3547451),(779,136351656296505),(780,13208386729564038815782),(782,544983387359035417),(783,13087506465),(784,9335169523761758765171),(785,6715263409007521685530),(787,13577884581332616077342),(789,4611978784842451255321),(790,138548935098401),(791,12618117929806504124441),(792,13577312604387052888081),(793,413),(794,9664200735),(795,14499591230488700059682),(796,66528238829624),(797,14794739135668052885538),(798,4125806661722910743014263376384913609589063714),(799,136903962919065),(800,1139547609419415666),(801,11031603344631304355874),(803,420),(805,123616834470152191827386402),(808,481918149437284378),(809,3481903),(810,3547439),(811,13208413748962376736809),(812,3186995),(814,96718529974000387191210001),(815,3383607),(816,1103448436743397464),(817,3449143),(818,931007081019862640065883078686),(820,3547447),(821,307042075775556668590215520290),(822,481918149437308975),(823,3416379),(824,544971292731113504),(825,563016481593065532),(826,424),(827,124259109585010),(828,80273610948638),(830,71946777714161043026866710741162213408),(833,3547457),(834,1053963273312501875),(835,74962256289190363632361504),(836,108208011521560232057298974),(837,120960843333747),(838,837755296960430113),(839,34759015656392787813941270),(841,1121520566325100658),(842,69520134538887693346340978),(843,3481935),(844,3514703),(846,9335169523761758806131),(847,55310754594347282367504413),(848,435613604393221749886849273765242627014688),(849,2150183024433192946639856491315210),(850,11806208973589042167833),(851,64473683330876377718920003313610309666),(852,66527433523256),(854,96768433111086),(855,6863013045421294633075),(856,1080944184179867760),(857,13577312602188029632529),(858,6899902034917157068915),(859,136349643374625),(861,63145956778113885530151118148204986424),(862,8855274910680699306016),(863,3449191),(864,11437274089914821189654),(865,72542411658437385938796569),(870,3416427),(871,3481963),(872,2028401908288043979935647336226834),(873,517972787932479526),(874,13577312602188029493265),(876,11437373171306787553299),(878,13651153631026661179442),(879,1139547610090455154),(880,63229100089351),(881,563012083009781840),(882,1360118426701742121),(883,3416435),(884,3449203),(889,15705358563),(891,3449209),(893,1859759),(894,136355885244595),(896,8634031105628100214899),(897,3514711),(898,1612345298024603689),(899,1098984973653106802),(900,96718677800186443045756969),(901,842274297670066290),(902,1099002566443196530),(903,428),(904,11806479192865622130736),(909,10551929453568162258970),(910,842274297670320242),(923,1139547610761625714),(929,9335151511563212128465),(930,14094393501),(936,508942496047562769),(942,138555109695602),(947,1139547609688113266),(948,9335169523759611019379),(952,626472622134709627167352127603),(955,626472622134709627167352168563),(961,1139547610493157490),(979,1121511768487010418),(983,37782879758955350617096239),(990,7627097171416228316220263823319101),(992,80273610948686),(993,48384350666774),(998,37783396497502685851615297),(1000,32989308665882),(1003,11806208974138932191257),(1004,11806208973589243494429),(1010,9298001285247925452954),(1011,35738154827808),(1013,8634112156672665083962),(1014,8634112154473641828406),(1016,508942495779250208),(1018,623997044287575753677247668339),(1020,91277847448039477437923375),(1021,26391433527334),(1022,58639839069354977142194310),(1023,136351656902713),(1029,463919145969901590),(1035,9150404751430273728542),(1042,63779392602162),(1048,11806208971939372072977),(1054,7870367244415686452791706793541649),(1060,32989308600346),(1066,11806208973589243486237),(1076,11806208971389213605905),(1077,34760565381070958293868591),(1088,114857251139358856892301372),(1091,6936818044912748806259),(1092,416),(1093,86446682442475195184496672),(1094,1080966175620202557),(1096,931005871798895159290219675704),(1105,6862891382802493988886),(1113,69520134534379144305754226),(1117,124257096065138),(1120,7785363769252576936051),(1123,76171477238698530349047922),(1124,623996740100554288130782445682),(1126,196819561537571),(1127,128657626144882),(1131,299615645498780756036223762457),(1132,13872496542763753201752),(1134,594245071879327059109264850984),(1135,3481959),(1136,9335110950026084720754),(1137,10551785325185745502233),(1138,544999334170386520),(1140,886401642377635721902182293551),(1141,3547423),(1142,11142297321521979711530),(1144,11806425149669892284448),(1145,107214867447922),(1146,1135043453391888462),(1148,101167351095319),(1149,842273747041992818),(1150,11437526296992653131814),(1151,1085453831522942992),(1152,1139539362813935731),(1153,13577348635934796931113),(1156,14832074816),(1158,1139547610493419634),(1159,111225787599529898595065903),(1163,1802435),(1165,1103481976277581939),(1167,111230473644551594096066590),(1170,6899902032168378056819),(1171,1117007070220255384),(1175,3416445),(1177,4243233054552609906714),(1178,950359589014364275),(1179,13872514559911175979064),(1180,307042983687451524422865059874),(1182,13355929156955920621615),(1184,9335174030109896622264),(1185,136347495292959),(1186,8634112117639532363818),(1187,563013732679901244),(1189,70730646787462470421659686),(1190,562985690770702365),(1191,8486340029205837258813),(1192,896339319089083022074815307806),(1194,13208413754460270542886),(1195,1053905541636317214),(1196,108203325485551235583762470),(1197,70730646769448624687939643),(1198,1035930179346415643),(1201,842274297670213779),(1202,3481969),(1203,886435798775101724901966872623),(1204,990463861641951598581708652594),(1206,7748434218219788238904),(1208,1135043453391888414),(1209,1117021357562339383),(1211,9150639005139001606187),(1212,13208332681418425950255),(1215,11142342363015744405542),(1216,139102986346675),(1217,136903761772567),(1219,132505916383377),(1220,120960373448851),(1223,83566574952471),(1226,139104060145821),(1228,1597594),(1230,1134973634403524686),(1232,1080943079768596527),(1233,14020088508102268911676),(1234,13577348635934797389872),(1235,79170139324463),(1237,126449676247070),(1254,14497194144),(1255,100617260679225),(1258,14765596832),(1264,16980541628),(1265,136905573990569),(1266,14094540954),(1267,851278746333962378),(1268,10551929440923711389721),(1270,563016481593032760),(1271,1053963273178284226),(1272,11806479192865420607517),(1273,131955892592797),(1275,13356005721448725102666),(1278,10551803340134145040406),(1286,562985691509030944),(1287,9664315425),(1294,9335151511563212128460),(1295,1121523865061089449),(1296,8486331036855090659496),(1297,15906521293),(1299,8633923006042299809964),(1300,15906570445),(1306,1080992019110232231),(1309,1000285777286429109445917474850),(1312,8633918497494601515146),(1315,7302553858654636807934968194465862),(1316,11806479223652350337056),(1317,1121530461929537689),(1319,11437373169657520209951),(1320,9298276032309361516649),(1325,1134992873239355453),(1326,100059182391327),(1329,123617277192009961460531234),(1331,1139539913106481325),(1333,1040432681274515591),(1334,13959930001),(1335,13758603409),(1336,4464621008333423632416),(1337,108202661326189092844003375),(1338,299615645461891771489036132384),(1340,29922832695026112912244742),(1345,102264782405655),(1352,117269494144196338226946082),(1355,307042983687456028022492430370),(1357,247605539200129040543652315146),(1359,1504253408134668358),(1361,7158165463545855164550),(1363,247606446115881703097323814922),(1364,129207381745803),(1367,1135043461982617789),(1369,139102180843673),(1370,9335174029561348718773),(1377,122105197422654854925770786),(1378,102816485294234),(1381,100065222246431),(1382,15435620416),(1384,103366643761299),(1387,13651113095330338922551),(1389,1135011021960126620),(1398,11437499272096421175334),(1399,96718234826095207838384153),(1400,111225640025577860217970735),(1401,6369444173129812637842476311650351),(1403,96718677547955175890878481),(1405,13651113095330943262770),(1407,102265051004955),(1411,1425552),(1414,524335),(1416,98967590600734),(1418,98967590600768),(1419,824256600088977543),(1420,2312442299146564760276648040136722),(1425,1035907085978165279),(1426,128656954572938),(1428,1974499),(1432,1080992561818869790),(1433,14765260889),(1437,128657626120396),(1438,1085466478122246174),(1440,1139547610761617589),(1442,9335174029561348661427),(1443,131955691233424),(1444,1121515067961442473),(1448,16174948399),(1451,1135033558256771143),(1453,14462490573459618586630),(1463,1080943082922958879),(1464,16980476092),(1468,1000289707586574404256400736290),(1472,9150404784419448447030),(1480,136903225057464),(1482,1121515614361501830),(1485,2028374673607142817089751238328326),(1487,15503015966),(1490,11437499272096421175318),(1495,1035927975088218151),(1498,100065758928919),(1501,9150620988537844391975),(1503,28455182449),(1504,11437373169657520111647),(1505,101167352037399),(1510,1179712),(1512,96723363782084074471358512),(1515,1035911484024561697),(1520,4612194984014454849553),(1521,747805852612901954708832616486),(1523,6863017558368784269427),(1527,13429788193594314154028),(1532,508942496047685664),(1533,136905573728409),(1534,563012083009732650),(1540,562985691509047338),(1542,131957100691503),(1543,96768768688167),(1547,33067857343278268256500813882572209388418291269666),(1549,702640709861367836),(1550,1010267275345448851108805279782),(1551,487304290122605574901487157182466651111458),(1553,85771570896924),(1557,12214255663),(1560,16980246688),(1561,13086613535),(1562,810742502201352223),(1565,16107044911),(1567,1360149213027319846),(1569,12482723887),(1571,102258474082335),(1578,1080992561818869838),(1581,1425472),(1583,108203104088588605979025455),(1588,138548129792079),(1589,6862891436128740794384),(1590,684626311351885848),(1593,86445058993886516537311264),(1594,1135039063197065294),(1596,126450682683423),(1598,9298212957725321977899),(1600,136349106503711),(1603,7158178974346951868550),(1614,139102315061402),(1615,1139547059998621724),(1616,203417369329699),(1621,1892398),(1623,684613669787197518),(1624,114852565058373786924490781),(1627,128656887865482),(1635,10470228001),(1640,9664323648),(1643,7158178969948368552070),(1647,8486322008206566809616),(1650,842259452384034894),(1651,8855473083357954695207),(1657,1597487),(1659,891425033308082321392344514600),(1664,10201784459),(1678,1134973634403524672),(1679,1139543208419590174),(1680,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10520eac1d50a05 0x60c53982a1048a 0x636188818c882b 0x1bbe41d880b1085) (w 0x4a4377880b17ad 0x1a4e1ff86928ddf 0x1f0a37cc2bd0189 0x35432447259356)) (q (w 0xd042be418b8316 0x344266457d974a 0x192654880a2899b 0x19bc319867b0d41) (w 0xc541fe466f9112 0x1c9e18a88168d43 0x2022395c2c10631 0x220a0fec0d103fa))) (q (q (w 0x164414e472f8586 0x164639387aa853b 0x1ae233ec21b0cf9 0x263a251c4a3023a) (w 0x206464087278972 0x344074474b90de 0x1db625c87208eab 0x20f414783111475)) (q (w 0x96a147c12501aa 0x17dc030806304f6 0x2b0a031c39d0776 0x19f4506427b8796) (w 0x3fc2b2467d890e 0x18122b2c12910a2 0x12cc2a8477b880a 0x2e43a4478b8962)))) (q (q (q (w 0x1e3606a864e8173 0x8bc14e41d183a2 0x137a3cac311061e 0x8ac117806d00e6) (w 0x311c281479f8ad2 0x1e5427447ad8a7a 0x1ece0e282f28f2b 0x3dc18982e510a9)) (q (w 0x1f4a3dcc6330cf6 0x1d723e1c15712fe 0xa2c1dd43b18762 0x334063811c8517) (w 0x2d4408d475d8516 0x228c02e85008f8b 0x1404137874e8f8f 0x3a40da87c980ee))) (q (q (w 0x140c4a1846f07f6 0x108444247d58a86 0x1f543eecc3b00ee 0x14ec2a18503188e) (w 0x1d0c618408d811a 0x6e623783c10372 0x154c3458107196d 0x41e23884950926)) (q (w 0xf6e1ed89030b95 0x4fc1e7802d020d 0x140c58681390372 0x23429f853b0a86) (w 0x12541b785008b97 0x233c2a185030272 0x172c1d8803508e2 0xbda046c53f011a))))) (q (q (q (q (w 0x20343d88279011e 0x3dc3dc835513fa 0xe743f385a30352 0x185438786130226) (w 0x3dc2d345cb890e 0x2622d3c81d0ede 0x3c435c845f0942 0x73204cc3bb0516)) (q (w 0x17b20e6c527057e 0x327c22f45ed8626 0x382345c0f101ee 0x303c28140e187e6) (w 0x1f5612a81848e87 0x19c415f8a710f29 0x225c3e5881104a2 0x198c319867b1162))) (q (q (w 0x139c30247958c8e 0x71428b84fa8fc3 0x92c0c286d08fc7 0x194433680fb01f2) (w 0x1f6c453850312ee 0x2fbc09a4185917a 0x1bc420682e909f6 0xc3c188860d0dae)) (q (w 0xfb2368c6470dd2 0x92c17b86d781e2 0x13fc2b683f304aa 0x191c37487db114e) (w 0x7140f784fa8fd3 0x1fbc29e81848fdf 0x229c38286d10fce 0x22f424e85470fb6)))) (q (q (q (w 0x14e432386bf116a 0x68c1c947f39066 0xe7417086d1035a 0x1b343f981ad893a) (w 0x151c29c88bd1112 0x23445a87db114e 0x30c19547f39066 0x5443af873901d2)) (q (w 0x135424a8ab30c0a 0x14342aa855107b2 0xd043c284810bd2 0xc34189830f0622) (w 0x154641987db114e 0x1b6c2a88bf90839 0x154638786130c66 0x120413981510849))) (q (q (w 0xc3439c87850972 0x15441ce83a50fb2 0x18cc33d883310de 0x6c02180d4884b) (w 0xbac17483bb026a 0x5a4378840d04aa 0x1ba418783110c1a 0xe7c34542eb8c8e)) (q (w 0x9542b382f705de 0xa0432586f1081a 0x1c1417587e70fd2 0x1afc46587db114e) (w 0xbbe24e86470dd2 0xe74170822f05d5 0x109445e849d05de 0x1fcc46188890d9a)))))) (q (q (q (q (q (w 0x1f6c45a88331196 0x1d5a177c08d114e 0x3521cfc77d01fe 0xcac05f80bd00c2) (w 0x2f60b486050466 0x1cec119c437002d 0x10964c78ba48657 0x202a2a8c85f073d)) (q (w 0x13040c485b30042 0x1d3c24e837d0da6 0x1d0431b80e90c8a 0x191c35f87590ea6) (w 0x308a010c2070aa2 0x3fa2aac7730972 0x234010855507f6 0x155625c87148043))) (q (q (w 0x194428874f1566 0x84281807716a2 0xc4c15f82cd0596 0x305a010c311061e) (w 0x1de42b3c49d0392 0x16ce3bf877d0eca 0x1cc438c872d0acd 0x16cc24089870e66)) (q (w 0x14f42818223043e 0xc3c188802105c2 0x14e42a382ef0626 0x1eb404688890d9a) (w 0x16cc10585ec8043 0x151c29e85030436 0xe7416582c70fce 0x140c11188fe8acf)))) (q (q (q (w 0x159c24089870a7a 0x841ce87e7059a 0x23444486cd0f5a 0xfb2010c53905de) (w 0x24e427e456787e6 0x140c63e8391127a 0xc4407f853d0ec2 0x20d42a38113061e)) (q (w 0x1b3445f88730fbe 0x95430545b39112 0x3fc3c380f706aa 0xb1c16682cb0ec2) (w 0x121c30a85b3073a 0x22dc43988bf093a 0x23429c8021106a 0x7c406e402185de))) (q (q (w 0xb2c1a089a50aae 0x278206ec4d1058e 0x182e44885b38afe 0x1bd436d830d01ba) (w 0x20bc3da88270c66 0x23441582ef0042 0x8c43b6468b89e6 0x20841ce87e709d6)) (q (w 0x144c0328b9a8de3 0xd0425c89a50e42 0x13ac15f82c70596 0x209c41086330db6) (w 0x9430586f10f6a 0x20b43f589590a8a 0x20bc378830d0d16 0x1bd401082ef1056))))) (q (q (q (q (w 0x23432386bf0c66 0x1d0406e87568a27 0x1516166875b0ea6 0x1df41d5814f0551) (w 0x1de406e460b90be 0x219a345c88d0eca 0xeac2bf850d0f7a 0x53c15485e70bd2)) (q (w 0x1514305868b0902 0x3a21d5c30d09e6 0x1df43ab8481036a 0x2234478841c836b) (w 0x13644d080bc8a8b 0x9cc3e9889f0eb6 0x15fc21b83d10b6e 0x151424085e70916))) (q (q (w 0x18cc37a867b036a 0xc4c186870f0c26 0x6d61708311061e 0x22343b983a50aa9) (w 0x53c599848a8a8b 0xeac0da85450902 0x18cc37a86db0626 0xbd617a85ec836b)) (q (w 0x12541d5c50d0b3d 0x120413981510d3a 0x8ac38982f506d2 0x1d5c2688231044a) (w 0x18cc36d875b0ea6 0x122e16582cd058e 0x1e043b982310aa9 0x6c12a81d08aab)))) (q (q (q (w 0x56410581e50082 0x184c2f689fd06aa 0x74624386150e1e 0x7442aa814f06ed) (w 0x6d41ce87e70916 0x23401082ef09e6 0x2c433041b58a26 0x120428685110bd6)) (q (w 0xda44d280e902d2 0x1d6c3a987410eae 0x1940c443698eb2 0x149401287150c8a) (w 0x12744ac84b90c6e 0x1dfc3b987650ef2 0x191c35f888d129e 0xb2c1a08369057e))) (q (q (w 0x18cc36d830d059a 0x122e0a781b886ef 0xb2c1a0836906ee 0xc3431986db059a) (w 0xda6188830f0626 0x13041bbc02516b5 0x8bc4ac849d0c6e 0x1d943bc84d111e2)) (q (w 0x167e446894f0efe 0x2f202cc15100b1 0x1644d08735045a 0x219c3e9889f0eb6) (w 0x217c02c8730845b 0x123c1d585ea8c17 0x5dc1e884370afe 0x8b41d2860b09a2))))))) (q (q (q (q (q (q (w 0x19ec212859f0902 0x184c31986f50db6 0x191c35f86630e1e 0xc441878313061a) (w 0x1512116c36905c2 0xc4c1b4822d0916 0x18dc1bb8524845b 0x12744ac87ef044a)) (q (w 0x1d6c3a987410eae 0x256444b43698eb2 0x85c29082f702f2 0x5640df82550a06) (w 0x17b41aa81d10ca2 0x191c35f855501ee 0xb2c16384870c2a 0x122c3f38219073a))) (q (q (w 0xb1c16682cb06d2 0x8b41ce87e709d2 0x841778513036a 0x191c35f86330cf6) (w 0x6d604688890d9a 0x3741cb83a50655 0x22dc31986db0226 0x231443987df1156)) (q (w 0x11d41e7421789e6 0x8c40e887610e76 0x85c1ce87e7059a 0x20d404682ef09e6) (w 0x840da88c510e6 0xe1c1f0818883a3 0x155c34d86450a22 0xd043068637134a)))) (q (q (q (w 0x18cc36d82bf0596 0x22fc46287df1156 0x20d4188830f004a 0xecc288854e8313) (w 0x10441c48122842f 0xb841cb83d10c96 0x18cc37a830f0312 0x25643ef88ab106a)) (q (w 0x22dc45f849d0a4a 0x62646286470d7e 0xb1c165822b1735 0xe743f384e917f2) (w 0x149401282170312 0x74445f849d12b2 0x22ac3ef88c514a2 0x1afc36681b5116e))) (q (q (w 0x191c444867b0db6 0x84177808d0c66 0x178c1d5848e8043 0xf442dd857f086e) (w 0x19fc34086f712ca 0x2f2012c4d10696 0xb4205ec1a9058a 0x1e1414980f7062e)) (q (w 0x2f43af80ff0b96 0x1b343f78185040e 0xe740d486130c2a 0x1c3c24e84871112) (w 0x20cc45e8315141a 0x229c3ed886f116a 0x151c01085cd011a 0x145c31d40bd8a72))))) (q (q (q (q (w 0x95c089865b0baa 0x13ac15f82cb01fe 0x1ed441388210b9a 0x14541da81ec830b) (w 0x16dc1918409051a 0x25c0c2839d13da 0x1ba43668a490ada 0x13fc33d86f50dfe)) (q (w 0x1fac31986471112 0x16043da882b105a 0x123c26781aa830b 0x175428687c50abe) (w 0x1bd437f821908ca 0x16043198a0d0ce6 0x14e405e8185062a 0x107205ec021011a))) (q (q (w 0x61646188330842 0x48c26980b70981 0x251c18f83b50b0e 0x22f4287849d0b06) (w 0x237c36781a9030a 0x2efc506839d12ca 0x22d441988c3062a 0x3a205bc8a70fb6)) (q (w 0x146c0b481858162 0x1f3452482cb0a32 0x134433d86f50b6e 0x20ac41788e50c66) (w 0x6262c088270f6a 0x15240b481850b69 0x7bc25988b10f96 0x6ae3e9851c830b)))) (q (q (q (w 0x2334207834501d1 0x6140d584d111b2 0x6a432386bf0dea 0x19cc1de839d058e) (w 0x18cc37f85d503de 0x283405b8581062a 0x135c20588dc830b 0x143c458849d09fe)) (q (w 0x17541de81ef030a 0x1bfc35f81a9058e 0x28341ce86730dea 0xc542c086330c8e) (w 0x23405e80b70312 0x1dec16740218042 0x12417681e70776 0x1afc38284f90b42))) (q (q (w 0x117a05bc27f0c8e 0x2fc1fa40bd81e2 0xbb40f383bb02d2 0x13e42d080b70092) (w 0x9fc32386bf0e0a 0x2fe48485e8816f 0xbda05ec46f0179 0xeec3e8808f0496)) (q (w 0x2f407083ec830b 0x16cc0b240bd81e2 0x211442185a105d2 0x2fc42640e1861a) (w 0x207418680e10a1a 0x844268539011a 0x1ba405e881c817f 0x2f644486cd0c8e)))))) (q (q (q (q (q (w 0x2fc05e86510235 0x207429c8243108a 0x2f6010884d011a 0x2fe010854118b5) (w 0x3861218acd0891 0x2f432386bf017e 0x2f604680211096 0x6260108b0d0235)) (q (w 0x127c1e8850f016d 0x90c4228189108e 0x222437a86cd017e 0x207441f87b70c66) (w 0x16042e6808d1086 0x86010884b017a 0x5441b789d5124d 0x278205bc4810972))) (q (q (w 0x1bc418685e901d6 0x1bd43d6882f08de 0x20d441586330db6 0x320205ec08d1066) (w 0x1e1464e83ff016e 0x3dc07889991196 0x1cf425c8c1a817f 0x261c07f8c6c81d7)) (q (w 0x34428f40eb81d6 0x46a0c4c5a30ed6 0x3a4317846f01d6 0x3c44cc83ed07e6) (w 0x3ae387870301ee 0x11741f9862f01d1 0x1e1c07f84710ec2 0x1c0c07b899901d6)))) (q (q (q (w 0x3c405e80bf0e1e 0x1b542ff40eb8042 0x12e42aa87150fce 0x1e044ae873d09a2) (w 0x6ae31986db01ee 0x154c05b814f06c1 0xffc4cc808d0356 0xfcc01080e90c5e)) (q (w 0x1c3c38180f107da 0x3ac01080bd017e 0x3ae09982c2817f 0x22dc3ef80e9110a) (w 0x2fe010808d017e 0xbc20d5c3c31439 0x121c1d28061080a 0x12e439841b58776))) (q (q (w 0x18414741d18eae 0x21dc3df80dc83db 0x1dc11c88f110f6 0x18cc36d867b1876) (w 0x1cd206ec4f3083a 0x74210bc8150e4e 0x1f2c40880c1036a 0x1ffa0dac3bb112e)) (q (w 0x13c1ac422d8972 0x1c3c03b86130a02 0x1072125c53d0a06 0x1d7a06ec0dd1286) (w 0x48a12acc81009e 0xf5c399872d0742 0x10e424783d906de 0xdf42d584370876))))) (q (q (q (q (w 0x19c03681d1023a 0x13c394406d8b7a 0x21dc3df835903da 0x2745378734851b) (w 0xfcc21489ef021e 0x6c033806d03a2 0x11bc37980c90186 0x22ec12a828d03e6)) (q (w 0x1bd433d80dd0de6 0x1afc38186990c66 0x1c3c309801b0c8e 0x92c07480c90186) (w 0x1d82036c3bb0762 0x31a407480c30636 0x2f403683bb110a 0x2fc010808d0762))) (q (q (w 0x2f63aa880080db 0x1c7a06ec7551031 0x20343d881ed009e 0x3a4299871b0192) (w 0x18cc33d80bd01ba 0xeec38786130036 0x206a05ec0bf00da 0x1b41dd80bd0eaa)) (q (w 0xb941ce406d817e 0x123441140bd9032 0x3a40758822817f 0x23441587b50042) (w 0x49456180a281bb 0x19ec524806b0796 0xc6c39040a38c66 0x13444d286e300fa)))) (q (q (q (w 0x140c29e882f0a1e 0x32405f882d0146 0xeec00d80e91506 0x1b431986db01ba) (w 0x1ed441380210762 0x1f6046882b1066 0x1f6c45a80eb1105 0xd8c45840bf81d2)) (q (w 0x1dc44b839f0be2 0x18541ce81a90586 0x191c35f85bd090e 0x12d425985d481bb) (w 0x37447c85f0821f 0x121c30a81a90526 0x26206ec39d056a 0xb0c4ae88b108e2))) (q (q (w 0x26632386bf0b7a 0x97c30281e30639 0xac415784e7031e 0x37404c80bb019e) (w 0x16f403b85030a7a 0x28340d480f901ee 0x222436686470d7e 0xe7416682c7056a)) (q (w 0xc5431986ff021e 0x126404481b68133 0xffc164872906de 0x3fc0a7845d10fe) (w 0x2643ba874f08e2 0xe7410c80bf059a 0x3c407b80e9141a 0xc5401083b1011a)))))))) (q (q (q (q (q (q (q (w 0x962044c06d00fa 0x32413c81e5021e 0x1f4442481a90dfe 0x2834319839d0776) (w 0x1f418a808901d2 0x22603680210526 0x1cba04cc47901d1 0x1f6c45a881901a2)) (q (w 0x84046808901d2 0x2fc29b80e6817f 0x18cc33d80f70312 0x1b4044807d01d2) (w 0xb1c0478b18817f 0xb943e888490776 0x1bfc08780bf017a 0x2834319839d0352))) (q (q (w 0x1b4044807d062a 0x11942eb406d8042 0x1edc07580e880fb 0x19c18d87228113) (w 0x3a416180c30e92 0x210c3db88391076 0x86046802100da 0x217c3be847517ad)) (q (w 0x234010813f0476 0x2f61dc854e80db 0x2fe163858d0d75 0x1c843a384b91069) (w 0xd1c2ab40cf9042 0x125421b83d902ee 0x134409c84810552 0xf7c23e845881bb)))) (q (q (q (w 0x10cc21a843707e6 0x4e41be813108e2 0x1c3c3818699094e 0x283c23a835881d7) (w 0xb4036812f01d6 0x8401a870f0c26 0x20ec075884280db 0x84036854d011a)) (q (w 0xaec117834e8043 0x223416e80a080db 0x4cc06180390eb6 0x1afc2de88b10586) (w 0x22fa01cc0210c8e 0x22da050c89b0cde 0xc4426f40eb9812 0x24cc5fc80fb00e2))) (q (q (w 0x4c6319867b00da 0xfcc50e8a230bc5 0x6262b685710afe 0x5743e78bfd0fbd) (w 0x7943f0418f82b2 0x302419b82bb056e 0x23142b48315044e 0x18cc33d87d3113e)) (q (w 0x62a0dbc25100e6 0x12f20c5c1a502ae 0x1f1c4518501088e 0x62c15041ed99e6) (w 0x62e1288ba501f2 0x220a125c5951495 0x27541f84255995e 0x5742514259892a))))) (q (q (q (q (w 0x31c09e838284bf 0xe8a09ec0d1019a 0x924056428d8b3a 0xa84038828f84a6) (w 0x96a162c6470cc6 0xe04056425b84f2 0x13541298249051a 0x60c20f82a11296)) (q (w 0x200441587b5104e 0x191c35f8663105a 0xa8412d829e851b 0x4dc01f818300e2) (w 0x3a212dc8eb0cd2 0xb0c07441fd83fa 0x2bfc0338c6a859f 0x11c422d42ed8776))) (q (q (w 0xd7407880f70ee6 0x208404c82ef86b6 0x39607289788133 0x21ec441899d15f5) (w 0x396072893c85e3 0xbde355866900b5 0x97c06984150a59 0xdf4539806f0db2)) (q (w 0x121c33484f30306 0x75a037c6470d7e 0x2b5a136c6df04da 0x1e443d0895712e2) (w 0xc7621b880a862f 0x140a18fc543160d 0x65c28141dd83ba 0x76e0ed8502832f)))) (q (q (q (w 0x140a109c2130a05 0x81c34a432b8df6 0xd5635a8502868b 0x140a0c8c1910a05) (w 0x1c1c281435b962e 0xd8e1038a2086c3 0x9021b4c2071165 0x1ff42814241840e)) (q (w 0xe1e242850286ef 0x1c021c4c2071481 0x67c2814397840e 0xe6e1cd8502833f) (w 0x140a1d5c207144d 0x81c2d840118022 0xece22685028763 0x782042c0850a05))) (q (q (w 0x66c28141e1840e 0x6ce0d985028337 0x140a103ccd70a05 0x8d4281426b84d6) (w 0xee625c8500846b 0x19540e0821d0421 0x60c26884870c1e 0x10dc13987628423)) (q (w 0xe740bb84dd0626 0x1e8429c87930f4a 0x1e442c882930a12 0x87614980210f26) (w 0x9ce09c82a90069 0x2fc13280bd0885 0x1bd411785630a62 0x10ec4b2892f0cf6)))))) (q (q (q (q (q (w 0x2224319837f0872 0x1e242688177177e 0x1e4c18a87a10f3a 0xd407f87a4817b) (w 0xa7c57685330422 0x1e2414984870cd2 0x129c0c187970f3a 0x1e84284841d043a)) (q (w 0x8427982930f22 0x2e656680b88423 0x87641a85811121 0x84610880210f51) (w 0x1b640ac80d306f1 0x9960c188ed0542 0x10435142a985d2 0xef63da882b11da))) (q (q (w 0xc4413287cb0c79 0x1fc413f83bd04a2 0x19ec1128bf900da 0x121c33486550c66) (w 0x15b2132c6470dd2 0x20ea1e1c4b5095e 0x1be40e884300de 0x79c0e9808f0f19)) (q (w 0xa7c020801b02b2 0x60c4768aed0536 0xc3c0bd863c87a3 0x1f2c128831115da) (w 0x8941e683d11056 0x8941e883cc82f7 0x14b40788566879b 0x121c47580d10e36)))) (q (q (q (w 0xf46415882306fa 0x1c6c00e81570fc1 0x53c31f43d7899a 0xf863b1873f0902) (w 0x331a1fac50d0c61 0x112c0bf814114de 0x194067440984e6 0x2074067c7910d86)) (q (w 0xa8439387228817 0x210c3c9818300ca 0x103e24386691072 0xa4c132c2650075) (w 0xf0c2e685ad09e6 0x104610886470dd2 0xa840328867042d 0x103c2088ce70f4a))) (q (q (w 0x1734149840b04a2 0x85e20e84870cd2 0x2fe403682b70779 0x207441780ed044a) (w 0x1954319867b104e 0x112c2fc43bd890e 0x492204c40904e6 0x60c36c82a10036)) (q (w 0x5640e0863d0c0a 0xaec15b804505e6 0xf0c253817b0686 0x102410b417b84a2) (w 0x1fc41af41c18422 0xe5413081390d7a 0x243415a8481099e 0x5fc3208767025a))))) (q (q (q (q (w 0xdb4479823d0936 0x191c35f81c10b26 0x4b61088293083a 0x706035807109bd) (w 0x85e3d284210f55 0x16b4149842104c9 0x94432386e90786 0xd7e0a883ea8687)) (q (w 0x2212205c0170e75 0x1c82207c8c50f3e 0x1e44346814507d6 0x6f2208c1391042) (w 0x11c4235841586de 0xe9c0bf858b0926 0x30ea1d3c139005a 0x10741de8b0d0686))) (q (q (w 0x4921dec4f30422 0xa8436c80d3008a 0x104440e44258d4e 0xef41d382108823) (w 0x21ec00f84c4874f 0xb043cf80790a92 0x283432386bf0592 0x3ec15b86ff021e)) (q (w 0x18cc33d822705ca 0x97c60e4079862a 0x22c443f80730516 0x1afc17280fb00f2) (w 0xa5c14a815b0c8e 0x185415b85f1049e 0x89c50681a9090e 0x18cc37f810f0cf6)))) (q (q (q (w 0xb0c01d4079862a 0xe9c149882303fa 0x163a12fc82b0f6a 0x97c3c8428b8526) (w 0x210c044883a84bf 0x1f7c455840e8113 0x7f41dd808900f2 0x8442d684f30526)) (q (w 0x1e612f83a7025a 0x18ac233831b0e7d 0x1e43c987ab062a 0xe9c14988f3025a) (w 0x1e612f86330cf6 0x1e4a044c28b03d9 0x1e40448791042e 0x107203cc211025a))) (q (q (w 0x1e425383a700de 0x52c225812a80df 0x1bc09c803507d6 0x1e41d3829311e6) (w 0xaec154406f8422 0x1f9c17088ed04fe 0x1e624386690caa 0x1f5a037c53900dd)) (q (w 0x1eac3b082bd0506 0x1892096c6330cf6 0x32c06980fd0002 0x18542fb87d1008a) (w 0xf944154001890e 0x52e07f873e81fb 0xa72037c53f00dd 0xc4418781a302ae))))))) (q (q (q (q (q (q (w 0x19a41ce82e115da 0x191c37483c3090e 0x2bcc38841a384a2 0xc5434186690c2a) (w 0x34c0c082a083db 0x12743f1840c8303 0x62c15b86eb09be 0x1c6c52784e701f6)) (q (w 0x121c33488eb01a2 0x9441e188890d9a 0x1a3a0fec6470dd2 0x69414882d301f6) (w 0x3442668a4f02ae 0xf0c25384870cd2 0x69632386e904a2 0xc5418c83470001))) (q (q (w 0x6943c987a50f12 0x1b342c087e30b12 0xfe41e1856d1112 0x191c374849d0ae2) (w 0xea000c4a704a2 0x696149879107a2 0x2a6a108c321154d 0x11843f382b70456)) (q (w 0x16744fb80490422 0x20bc03681a5106a 0x20ac3f5882d103a 0x1b34319867b104e) (w 0x21f212fc06f1112 0x1d5a141c7a30f3e 0x6d44ae82bd029e 0xa0c24e81a30f42)))) (q (q (q (w 0x1ba412883c30526 0x1bc121815d0c8e 0x6d623d88b08347 0xfec23781890346) (w 0x1bc32386e90372 0x1e5a0d1c25f04a2 0xf5c01d40998132 0x18ac3f185890e7e)) (q (w 0x19a44758293025a 0xf0c44486cd090e 0x94432386e90ada 0xa5601089708507) (w 0x48c2d484d30dc5 0xb542c383a10eba 0x2114121895b13ee 0x2134423883b0f26))) (q (q (w 0x1b3414987b71086 0x1ba412883c31112 0x1e7c43d429d8c8e 0x5740da849d0f42) (w 0x191c37482510786 0x1eac18a846682bb 0x133400e81fc836b 0xa0c18d803b036a)) (q (w 0x19ec149818f00da 0x57424386690c66 0x7f62d6829d0142 0x7f43d281b710fd) (w 0x2840ae856d052a 0x191c3748099053a 0x68c12f825100de 0x16618680588133))))) (q (q (q (q (w 0x26409c806f0371 0x20cc285821c8143 0x18cc37a82930822 0xc5a0aec0a10132) (w 0x61c1ab41a38042 0x1b4c26083f9034e 0x1f8c16a85710b12 0x2114121895b159a)) (q (w 0x1edc421884d1076 0x222436686bf0526 0x191c37482510786 0x191c37481a2834f) (w 0x1cca0d1c06f0142 0x218c10a814507d6 0x102a0dbc1390f46 0xd4000805110e6))) (q (q (w 0x4fc0a2814301a2 0x134c1f44001894e 0xcdc4d183a1030e 0xc544fb86d30982) (w 0x1e643d589ab05aa 0x1bfc24e85710002 0x222436686bf0c66 0x1ba412883c3094e)) (q (w 0x8ea000c2d90c8e 0x217c3d08bd70636 0xb640c781b70002 0x5740d184a7034e) (w 0x603780990142 0x2b431d825312d1 0xadc4bf81e70dc2 0x60c26884d50472)))) (q (q (q (w 0x20b440e882f01da 0x209c41587eb083e 0x18cc33d82930f6a 0x1ba435f84870caa) (w 0x146000806f0c8e 0x259c3fc85491279 0x210c42388450486 0x99445c40998526)) (q (w 0x1ba412883c30526 0x1b3400080510132 0x195432386bf1112 0x26445c8a71090e) (w 0x2224366800100a2 0x121c32a86470d7e 0xd0457640a180de 0x94433681830ff2))) (q (q (w 0x12c286899481db 0x1e544a782250fe2 0xc3c18880ed1162 0x72433687c3061a) (w 0x14412880990142 0x195431986db0526 0x191c35f84870cd2 0x403788890d9a)) (q (w 0x26440e40518b9a 0x191c35f84870caa 0x403788890d9a 0x15c413e84fe8133) (w 0x32c4bf842d015a 0x60c4bc84d501a6 0x107c416882f051a 0xa4c413882b0fd6)))))) (q (q (q (q (q (w 0x1ba435f84870caa 0x264000806f0c8e 0x5ec15f83cc8143 0x18cc33d88b9115e) (w 0x121c30a86690caa 0x403786470dd2 0x129c05085cd0132 0x171c1cc415d80a2)) (q (w 0x2840ae81c901da 0x19541498051094e 0x26400084870cd2 0x27dc1ea882280a3) (w 0x20b4417883512f2 0x191c35f882b0fd6 0x403788890d9a 0xd0c30040a180a2))) (q (q (w 0x18cc33d82931172 0x14404c800100de 0x3b4075415d8142 0x129a075c2510392) (w 0x7b418a8183084a 0x1f3c45f88af02ba 0x28412883c301d6 0x1ba4000809900a2)) (q (w 0x191c32a86690c2a 0x62a000c06f090e 0x34438d80fb003a 0x32ac000401d899a) (w 0x1e44208802080a3 0x5141f5873a8133 0x4e443987ab0c5a 0x179c2bf81b08143)))) (q (q (q (w 0x2134186876f08ee 0x724499866d01ee 0x21143c982510442 0x20743db883f108e) (w 0x5220aec06f00a2 0x4c445f408d811a 0x9441e1818f0842 0x22e20bdc6470dd2)) (q (w 0x1420c5c8c50512 0x1f0a067c15d019e 0x4c41f041a382b2 0xadc18983110c7a) (w 0x1b44788bf915de 0x17342d686330cf6 0x191c37482510786 0xc442b981888263))) (q (q (w 0x15bc07d80f9061e 0x1e94499866d0902 0x94409888b903ea 0x19a425f85cd019e) (w 0x404686470dd2 0x19540ae81a30526 0x6028806f090e 0x62a046cc4300a1)) (q (w 0x94410b83c302f6 0x5740d18001011a 0x191c37484870caa 0x12a000c06f00a2) (w 0x6e2067c50f0646 0x3e603780010272 0xa4c5e881b70399 0x403786330cf6))))) (q (q (q (q (w 0x3ee046815d01f2 0x24cc3d7812f0f55 0x57407c800101f6 0x23401b8051011a) (w 0x19a430a800102ba 0x1e42000c051090e 0x2d1413640378042 0x403782930dbe)) (q (w 0xdc046c32b00a3 0x14465586f281f3 0xec37c874681f7 0x1bcc00c84370896) (w 0xb0c411412f80a2 0xa4c415803b01a2 0x4c63c880010f6a 0x13ec38d80470421))) (q (q (w 0x12fc250803b13ee 0x184c28787910262 0xa4c44486cd0e1e 0x16b41fe8a630d72) (w 0x209c4168001006e 0x18cc33d806d0f6a 0x20d4417881d00de 0x31c1bc403781f2)) (q (w 0xadc15d865500e2 0x2fe4243818304b6 0x209c3da882b0fe2 0x12a023c81d044a) (w 0x18cc15b83230db6 0x29c411287f117f2 0x20ca098c4bf01f3 0x41498a71025e)))) (q (q (q (w 0x20bc40e806f1042 0x11c3c8412f806e 0x4bc41a850f0262 0x20b43da8001006e) (w 0x264417881d00de 0x11e0108792806f 0x26624388eb0b4d 0x1e4c04c80171799)) (q (w 0x4be02388390896 0x3c42a981511799 0x1e4c04c898f0776 0x1d8a04cc12f1072) (w 0x205c3cb80b70626 0x26401b802109ee 0xa4c037800103e6 0x1eaa07dc06f01f6))) (q (q (w 0x8414981cd0242 0x1bc01b809901f6 0x112c0a7812a8243 0x1de43b286a08257) (w 0x4ac3c3877f0f02 0x26401b80010f72 0x1bc07d81210b5a 0x1e243ce86a08257)) (q (w 0x4be3d587a50f46 0x1d643ad87410d41 0x4b418a862b021e 0x4bc31986ff0256) (w 0x26407d81210b5a 0x2660378001006e 0x26414980210291 0x3143e4873e81f7))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c01d8175056a 0x132421b84470896 0x14447986f30032 0x26403780010526) (w 0x88442640c581f6 0x20fc42388450f26 0x1a843c341218f6e 0x4ae3bf87810ef2)) (q (w 0x3140908089042d 0x3ec0378099006e 0x15fc1e481c68133 0x18e44ea849504b2) (w 0x1e5c21b8481016e 0x9cc01a85090f52 0x40f980990272 0x316010829300de))) (q (q (w 0x136c354408d811a 0x16641da80b10246 0x251c32581690826 0x2fc4d184bf0456) (w 0x2f41b28709062a 0x1e8c3c4879d0f56 0x14243d487930f4a 0x1b3401b82930042)) (q (w 0x1bd433d8889125e 0x1bc04c84a70c66 0xfac5a384aa817b 0x20e43c9883b08d2) (w 0x260c2fb40bf8272 0x119414082470926 0x43c2e889470e56 0x2840db83150a1e)))) (q (q (q (w 0x16b416c818f017e 0xd4444892f017a 0x4e401b80010526 0x236037808d0132) (w 0x98441d836f134d 0x4e400081f3008e 0x1bc04680991072 0x1bc04680370242)) (q (w 0xa4c00088f2817f 0x111c28681c681f7 0x1bcc1ec8019054e 0x314028859304c2) (w 0x2fc09c800101f6 0x23404c86330db6 0x604c82d900de 0x1ebc0db4019817a))) (q (q (w 0x401b82250142 0x2fc046806f0132 0xc6c3ad40518032 0x26841f58781028e) (w 0x219c46288b90f5e 0x2fc000801900a2 0xdc04c8139011a 0x6608d800180de)) (q (w 0x1d8c01bc481130d 0x14632e87d90e2e 0x19ec02881390781 0x1e4428487a90c66) (w 0x11c00080210526 0x93c03a40478032 0xadc3f3866d1522 0x70c10d88ec80a3))))) (q (q (q (q (w 0x1b443d983c680eb 0x1afc2438615093a 0x9441e188890d9a 0x23615d86470dd2) (w 0x90c0e4818301c9 0x1afc3db88451086 0x9441e188890d9a 0x11204cc6470dd2)) (q (w 0x1b6403c81250682 0x1f3c353803b01a6 0xa4c0c180ed0542 0x121c30a86690caa) (w 0x191c37482510786 0x1cc401b894e80f3 0x2644188183073a 0x40378aed0032))) (q (q (w 0x19a4319867b0b9a 0xbca01bc1a5090e 0x18ec0e285a103e2 0xa0420687050dda) (w 0x21140b288430486 0x1afc24386150f6e 0x28632386e90786 0x234188857d0fcd)) (q (w 0x34400e83d702ae 0x185433488eb099a 0x1ba412883c3090e 0x156415d82b70c8e) (w 0xce42a382930076 0x94401b80a10002 0x173402385ad034a 0xc4c336401d80de)))) (q (q (q (w 0x7403c88af0aa2 0x94401b80a1057a 0x1734000806f034a 0x9b200ec0470b5a) (w 0x7423786df1302 0x11c03782930de6 0x11a00ec0010a76 0x59200ec01d0812)) (q (w 0x17da01bc84b1a3a 0x61c06a840504a6 0x5a430286cb09c2 0xd2c190832314c6) (w 0x191c35f86330cf6 0xa44114894c808f 0x3441fc86e1049a 0xa4c2b685710076))) (q (q (w 0x1ba4243866911d6 0x24f2046c0610c8e 0x90c04c866d0b9e 0x2224366884502ca) (w 0x1e40f6409984a2 0x69c01d4079915e 0x1bc00e881d0526 0x21a403080468143)) (q (w 0x44c10181510e42 0x19ec00085470696 0x208441387b50c66 0x842d6801d106a) (w 0xbb414b808c808f 0x1d1c07f831b0e42 0x43c88047057a 0x20b441087b50142)))))) (q (q (q (q (q (w 0x20d4415806f0fd6 0x1e5c1c64047803a 0x3ac03c88be80c3 0x19a432a80470132) (w 0x64037801d090e 0x1afc3f580fc808f 0x129c00c806f0c8e 0x1b640924079808e)) (q (w 0xc540c186a7008a 0x1f3c45f88af03da 0x2641e1818101d6 0x11c253807904a2) (w 0x19a430a86e90032 0x7424386470caa 0x18c390404580de 0x80c07f8151131e))) (q (q (w 0x114000834b0226 0x208400e86330cf6 0xdca023c021103a 0x2fec125811300fa) (w 0xaf43a380ff0896 0x1140108047056a 0x207441086330dfe 0x1e44000801d106a)) (q (w 0xc8410f8606808f 0xd2c170829b053e 0x121c33486330cf6 0xa4c010859080c7) (w 0xa2c1674079803a 0x1edc42187931076 0x87c0e04045808a 0x22dc3d588ed00ea)))) (q (q (q (w 0x22fc3ef88ab18fa 0x1bc00e84870caa 0x760228019008e 0x1e243d180510f31) (w 0x43c03c80190112 0x7411386ff062a 0x11c03786330cf6 0x16c0a5401d808a)) (q (w 0x843d487a10f2e 0x129c24386690002 0x11600e80350032 0x1140308c330405) (w 0x7409c8001006a 0x3fc0de40198032 0x6429d8000803b 0x6638281848003))) (q (q (w 0xbd2022c70505d5 0xe740f2822f04f2 0xc4c2f687e70fa2 0x37448f404781ee) (w 0x13443c981bd0a96 0xc3c0c640518f4a 0x121c5fc87f10caa 0x1e60e4806f844a)) (q (w 0x2f9a03ec27f019d 0xc5433e408982f2 0x1e8c11b80e8811b 0x1e843d48799083a) (w 0x19d446f80210f4a 0x221462a87cc8133 0x237c268823711ea 0x127400c40a18cea))))) (q (q (q (q (w 0x3dc42a831311be 0x1dac33a867b008e 0x1e3c07388110c66 0x200c40087b1101a) (w 0x11c3bf40198002 0x172023c89b0f46 0x7dc405876f086e 0x334418d87490186)) (q (w 0x207441c87931076 0x44c1a68834817b 0x44409283ed153e 0x1cc21e83f3029a) (w 0x14b40788199007e 0x2a0c3a383bb1016 0xdf439084890636 0x20843c8882300ce))) (q (q (w 0x1a5c07487b5104e 0x1bfc24386830cea 0xfe38787030c66 0x1e5c17789e90e99) (w 0x54402e83eb0896 0x214418d8c7280e7 0xe741f68112817f 0x230415982b5014e)) (q (w 0x1d8a053c6af0562 0xe7411387d905d6 0x202c21b85c9056a 0x133c26a80a70176) (w 0x1b4c26081790962 0x127405f85bd06fa 0x237c2d68073008e 0x121c47586830cea)))) (q (q (q (w 0x1f9a023c019083a 0x8c41d2849d008a 0x21dc394887d0592 0x11633a88df0f7e) (w 0x40c15a8c9d01c5 0x5e435782b11182 0xdf403387330da6 0x3162438683008a)) (q (w 0x1b4c0b682b50111 0x1e8c0da84dd1356 0x1762044c4870d06 0xfcc07889f307da) (w 0x202c29683bb086e 0x130426780c50176 0x237c0338733093a 0x16b4022837d0cea))) (q (q (w 0x29c05d82ec818b 0x1ccc3698179018a 0x224022837d00ce 0x16b405e803f008e) (w 0x107424388eb01d2 0x222a00cc0990032 0x217c07480730636 0x21ec591803f9056)) (q (w 0x121c47580190f42 0x1cc5b740198132 0x3a42df84890a42 0x23ac43f87a5105e) (w 0x643878703090e 0x17fc3a840198132 0xc6c5da40458e52 0x3a407b82c30c46))))))) (q (q (q (q (q (q (w 0x1e3c07388090ed6 0xb400088010f62 0x27418d81f8808f 0x1c5c07486890936) (w 0x237c37a87030d66 0x18cc38784d112ca 0x1ea43c987990cea 0x1ce00c802d0042)) (q (w 0x3a43c88a830585 0x266237833a8113 0x4bc04ec69f0255 0x16f404480990226) (w 0xb41af831b017e 0x2f446f85ad008e 0x121c475867501d2 0x11c409d88848113))) (q (q (w 0x11443e86a10462 0x16b43df88770e52 0x1c4c2258766808b 0xb0c35080c30e76) (w 0x16b438b872d0e66 0x4bc28685fa8133 0x16b404c80670c62 0x27204cc67512ca)) (q (w 0x11c423781b50226 0x114402285bd0132 0x1a0c47580bd0112 0x11c33a848711be) (w 0x107419580e90b5a 0x1cc2022c01900e6 0xfc23785fb07ea 0x1a844b288eb116e)))) (q (q (q (w 0x20ac4218675090e 0x16b443d88970f96 0xab201fc7a10042 0xfc4574047832e) (w 0xfe00c8045083a 0x1e9443f803901d1 0xfc40a8847105e 0x6600c8001005a)) (q (w 0x1ea42f981f902ed 0x13c40dd826e8073 0x11601c803f8f2e 0x1c5a039c35f0a01) (w 0x1a42f98089807e 0x1e643d280698fe2 0x26600c80210f26 0x2fe204ec5010031))) (q (q (w 0xd7c0fa80770bfe 0x2645868c43013a 0x1cc3b1409d8032 0x2743d28bf90626) (w 0x6404c8b0d1886 0xdba00cc01919e6 0x44c15a8261009a 0x1361af8bf90fe2)) (q (w 0x2e7a04cccab0031 0x1e2425f806f0392 0x43c887930f3a 0x1e9400c80990042) (w 0x2c3404c409d8042 0x1340a9873c814f 0x1361c8850106be 0x18f45cf87370fb9))))) (q (q (q (q (w 0xba4025850d009a 0xc3c18983110392 0x28343c5806f061a 0x310c0d18bf90fe2) (w 0x12fc00080a7044a 0x194c4b285ad0032 0x27432386e90cea 0x12e04c8c3b0132)) (q (w 0x32ac29f807910c5 0x216441c882110ce 0x6425f804b0f76 0x11425340198002) (w 0x6401087a10f26 0x11436d8626808b 0x1e8426887990c66 0x14fc022c0210f52))) (q (q (w 0xd2402c83648097 0x19ec3c98cc70be6 0x13601080190c66 0xd9459883150ac1) (w 0x89402684b90f56 0x2594497867b1956 0x12c33a88890c66 0x843c987910f52)) (q (w 0x1e94022831f008a 0x108c01e40458042 0x331c225820504de 0x27340b9403d87d6) (w 0x112c16e8b471722 0x4e40de814108d2 0x400c807f008a 0x1fc0228139007a)))) (q (q (q (w 0x17201ec0010032 0x17e400a80210896 0x3c00c87970c3e 0x5601e80090026) (w 0x5400cc3ef14d9 0x11608d8014807b 0x109a01ec03d0a02 0x88c38b804b82a6)) (q (w 0x1e4c18980150fce 0xe742f980210f22 0x1e4c01e87630626 0xf601080450f22) (w 0x8400a804b0039 0x64663401d807a 0xf400a801d0282 0x760008a5c8033))) (q (q (w 0x88c03b831b0e51 0xb744a081130fce 0x3fc2258b0d003a 0x7600a8019008a) (w 0x1c3c309807318e5 0x7402280770032 0x9e454b401d81d2 0x13f436883a10cda)) (q (w 0x25440e481ad0e0a 0x14e40f187a312ae 0x542a385cd0ab2 0x1e743c487910b5a) (w 0x1b343d087990f26 0x8633a88df1112 0x19b436982d50fa9 0x1a9429c87a312ae)))))) (q (q (q (q (q (w 0x86c38b804b0e7e 0x1eac18a8a0d15ee 0x1e743c880150042 0x26ac3d087990f26) (w 0x1b34319867b01d2 0x11400e80191112 0xf610085588043 0x824352811f098d)) (q (w 0x1cfc10d821f0392 0x1eac0258a0d011a 0x114010803d0ba6 0x18cc33a867b11be) (w 0x1e4c3d080e91356 0x743c887890f3a 0x14ec00c80150002 0x1dc2b24001802a))) (q (q (w 0x11400a8001003b 0x4e400c801500c2 0xb1c33540018002 0x22fc5ab86d2802b) (w 0xb40004019916e 0x21a010c2e70003 0x1674465402d9236 0x25cc49b4045916a)) (q (w 0x204c45e88bf07ba 0x230a025c6330dea 0x24d45924045808a 0x4562830b06aa) (w 0x1662ce87aa809b 0x202ec25d0001 0xcbc000406184c6 0x1e6196800080df)))) (q (q (q (w 0x2043c1d90001 0x774000408d83be 0x2762dc80008133 0x2053c10d0001) (w 0x42400040bd8216 0x30e1808000817f 0x2062c2fd0001 0xc1c00040cf8606)) (q (w 0x376184800081a7 0x2071c3050001 0xc2c00040e5866a 0x3ae01081d281d3) (w 0x2076c02104ad 0x75400040f784ce 0x3f60ed800081f7 0x207fc2fb0001))) (q (q (w 0xcc400041038666 0x42e17f80008213 0x2086c9630001 0x1844000410f8bde) (w 0x44e55480008223 0x208fc3450001 0x2624000412194ce 0x4ae24880008247)) (q (w 0x2096cad10001 0xd54000412f8b2e 0x4ee01081ce8263 0x20a3cb410001) (w 0x1c34000414986ea 0x5360108a9a8297 0x2f8a0a8c71d0001 0x1e9c00041578042))))) (q (q (q (q (w 0x5ce010852282bb 0x20bac4550001 0x904000417786d2 0x606463800082f7) (w 0x20c2c8c90001 0xea4000418786ee 0x62e67280008313 0x20c6c3870001)) (q (w 0xe24000418f8fca 0x6961cb80008333 0x20d3c8fb0001 0x9a400041ad910e) (w 0x6d625b80008363 0x20ddc39b0001 0x4400041bd8756 0x7061d880008023))) (q (q (w 0x20cec19d0001 0xecc0004105820a 0x71622280008387 0x20c9c1930001) (w 0x14c0004027804e 0x71e492800080a7 0x2042c0850001 0x156c00040ef81de)) (q (w 0x7362fa80008393 0x20e7c1e10001 0x6cc000419b8336 0x74e56280008367) (w 0x20eac8e10001 0x81c00041d98e16 0x77601084ba83b7 0x20efc26b0001)))) (q (q (q (w 0x321c00041e18e8a 0x7961a9800083c7 0x2003c0070001 0xe3c00041ed86a2) (w 0x7ce01084ee83e3 0x208cc1190001 0x8412d40018052 0x8601080628053)) (q (w 0x3940f8847701bd 0x20543a8871e80c7 0x1fb42b840df9006 0x396063808f0122) (w 0x76c04e840307ed 0x3142298274813b 0x3443a182a083e3 0xff43c941f58cd2))) (q (q (w 0x1e243ce87ab0f46 0x1ddc35641f78f4a 0x8641a7803683fb 0x18cc33d86ad03fa) (w 0xb6c2718026806f 0x8063fa802683fb 0x1fb440d8b810ad5 0x81669088b48407)) (q (w 0x81e408859d1035 0x846122830d01b9 0x85607f8aaf06c1 0xb6096802d019d) (w 0x101409e86c5148d 0x85e63a8944825b 0x76a07ac0f50d95 0x11fa0f2c0fb03ca)))))))) (q (q (q (q (q (w 0x1e60da80790212 0x132084c4570ab9 0x28a431041b5883a 0x11210ec46f1202) (w 0x46c24f804b09d2 0x10dc186821d0406 0x1c0c37485dd01c6 0xfcc05584010cf6)) (q (w 0x2c94319870f0c8e 0x4c40df809903b6 0x1062022c1b50076 0x11400281c70132) (w 0xffc22e40458262 0x3f404e40ab88d6 0x1bf408d8a1c813b 0x62623783ed0312))) (q (q (w 0x53c3ff85330bed 0x9140cf80e70392 0x3a409581630312 0x77c20e86f3013a) (w 0x1c0c2ee412b808a 0xefc247870f086e 0xfcc237845f075e 0x32dc2474163964a)) (q (w 0x2abc2bc418988be 0x14b415f8acc836b 0x19a45658133149e 0xec27b8623090e) (w 0x20a099c4f71902 0x17c019813306de 0x624238846d095a 0x1c3c38185dd086e)))) (q (q (q (w 0x2c941f9803b0156 0x63407182450006 0x58c08d82150426 0xc01d80ab01f6) (w 0xce022841d0256 0x46c2f181ab08bd 0x10fc193404588de 0x4cc381831b0bba)) (q (w 0xc3408d803b0e1e 0x6cc07480d3048a 0xc59283f30066 0xd2a019c41d0256) (w 0x1e8a041c5fd045a 0x20a02cc7a100b2 0x106a041c6330cf6 0x39c3b5881b064a))) (q (q (w 0x81c40a40ab9006 0x1643d240e79026 0x17a411f819c80b3 0x1674398412b88de) (w 0xc6c63487350e66 0x1641dd8067131e 0x4ac033c0e7042e 0x6fc078811b0257)) (q (w 0x26604c80330216 0x263c274804f0c69 0x205404188028267 0xeec099874a8107) (w 0x20c0b786330cf6 0xc3408d803301e2 0x2f42378271019e 0xea041c0330132))))) (q (q (q (q (w 0xf8c40d41338e36 0x4cc0b1c8191026 0x238c0574133861a 0x7a40b18117022a) (w 0x49409d861b03ce 0x9dc09581590082 0x39400d8133035a 0x18cc31480f10776)) (q (w 0x191c374870f0c26 0x20c1e78099083a 0x1ea200dc033017e 0x1bd4041801b0212) (w 0x14c200dc11b0c66 0x13c299408388ae 0x13e01d86230776 0x1e4a04cc71b1595))) (q (q (w 0x20c3d24025804a 0x2784027857f0f52 0x202041c6330dea 0x26409b853302a6) (w 0x27c43b140818076 0x1ea422b87930f56 0x20410c80aa8133 0x1a0c04180990e36)) (q (w 0xec38784870c26 0x3c407d810b03b6 0xcc05e80a7017e 0x15d45118b3a8103) (w 0x2fc4f389e10bd2 0x92041c46f014e 0x1e843d487a508ae 0x20c067804f061a)))) (q (q (q (w 0x14ca012c0f108de 0x13e31183bb0636 0xea041c03b01e2 0x20c019404f809e) (w 0x1d8c192839c8133 0x1ea422b87930f56 0x2fc04080250132 0x46c019801b083a)) (q (w 0x960da80ce8037 0x4e40838415092d 0x20605f80348067 0x5c23a84370ddd) (w 0xc742494017894e 0x5c50783850476 0x1fc253813901a2 0x2140284017806a))) (w 0x1b6c00b87a10f52 0x6c20e811b0c66 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138550747037810),(3,136901479989383),(5,16107331696),(6,98967590600871),(8,131953677172782),(10,2515318405288346976959148759310370),(11,1117019164445687854),(12,76170960747844225811013670),(14,132494305533983),(16,170160126987811076280141152943245904592928),(18,76171477238712273909137522),(19,136901547188390),(20,1072090532207275337998464704534),(21,8634112118189757710366),(22,626470204061502300142557282419),(23,7674638261116055158919),(25,8634049120576834789409),(26,1277985),(27,22655951786595333463350032612488668817171029540896),(28,74959009135268805116174366),(29,1491030),(30,1139547611096563742),(31,10268844062),(34,1139544861848059950),(35,828762948696596526),(37,623996742056138889707431813226),(38,8633895975097075654702),(39,873798385415741466),(41,100615649935474),(43,56825417187140971892138077),(44,76171182126845782951018526),(45,93696215596118192817561625),(46,12282405043),(48,12148170866),(49,16979943581),(51,41875550224955185175713898525700128794),(52,74957570136087775034998814),(54,11806425149669825126432),(55,16980091061),(57,136902218063919),(58,91277847448042775972798509),(60,103916131123357),(62,500916415729224516758209594190558925291554),(63,12214255649),(64,1269793),(65,873798393670139935),(67,15772000427),(68,10267901968),(70,15771984011),(77,131946630225967),(78,8338802113661664903214),(79,9298239956232201437214),(80,343045836792533000952177385471158556221505),(81,20771641853309007002035158548494827526),(83,1269899),(84,124255217016946),(86,264949393471234821048244518918),(88,14942407690241203429452),(89,6715299456501003444254),(90,1787947744971800582),(91,9335169510565873950865),(92,103371643763938370483912759),(94,1269907),(95,1286299),(97,12013887643),(98,12685041819),(103,12617924778),(105,12617859226),(106,1823976541990764550),(107,83566038097951),(110,103366039781530),(111,8855256889681630380064),(112,108207716346633456483983424),(113,12617924762),(114,916146359717950851494646571027),(115,623994323983120690773282439210),(116,11946770586),(117,1342130966025822218),(118,1378131176279400466),(119,16980041901),(122,13318702360650003472390),(123,12282388594),(124,2535581007550097857085773581664288),(125,11611234350),(126,11476754478),(127,12685041835),(128,119309226369078),(129,16980091053),(130,12281856078),(133,12684976283),(134,101167351931027),(135,124258908299378),(136,100616455241842),(137,15772385419),(140,12282126450),(141,1974318),(142,1841990940500246534),(143,8486331036854419079215),(144,139103993299117),(145,14765670547),(146,1751918947952836614),(147,9297681492835977363486),(148,10201186337),(150,32702437332454480851705722888155690388986840408074),(151,136904365744242),(152,819739803905843246),(154,58830449360938),(158,193140409412957761349448032266),(160,10201727009),(163,139104932954293),(164,100617327837352),(165,134155586691186),(166,30225064158939170161885194),(168,101167352037490),(171,91284894117780385517895718),(174,136903292002418),(175,873790146729820294),(176,1035927976698830887),(178,8634112118189757825074),(179,111234457600773039487164461),(180,14905419600110310195234),(181,1080943079432912926),(182,9335174029561080242357),(183,1116992767172804638),(185,2914738703077749252114),(186,121509659508906),(187,8486326515110568149039),(189,1035928529676689455),(190,9335174030109896532046),(191,136903761952962),(192,9298276030114297864306),(194,76171477045021203363840114),(195,7158183477944901484590),(196,1053963273580527754),(197,86322065752142),(199,1135006074090520730),(200,765704855117422638),(201,136901479964807),(203,100616522227758),(204,1053940179675463727),(205,139099831689262),(206,8855504637148823732339),(207,623978908260229530410198024238),(209,1360219033223684131),(210,1053958875198152751),(211,100616723710066),(216,15704711315),(217,9150620981943056924718),(219,1121524957189775393),(220,139103925698675),(221,100615448584238),(222,1053945678844493871),(224,15704678447),(225,11946516526),(226,139103456174248),(228,13020430493),(230,139100905734177),(231,8486331036853211119663),(232,9335088435870801526800),(233,12148097178),(234,1139539910623338610),(235,1139547610090717298),(236,101167351783538),(237,873792345753042990),(238,1342132619454013450),(239,7158183462000640540718),(240,1720477),(241,873798945037435014),(242,9187352347651857334318),(246,100616723734642),(248,9335174013614738858098),(249,282276625491972282262648782879),(250,1072109273029487190215083016223),(251,623994323982625257427185172510),(252,1116976276444995614),(254,136901479964718),(255,7674696811761380761736),(256,623997044287575753677516202099),(258,9150639029324633497699),(264,93468823625779),(265,11879669806),(267,76171182126845782951313450),(281,106663165173849),(282,779216205164716078),(284,11806425149670160719904),(285,1035907085977788447),(286,139104597401805),(289,1053968764360220736),(298,1116976276444995662),(317,247607654820326878592253550610),(322,1121515617784447091),(323,103916131229862),(327,2332742053813524032056022133964806),(338,4612231017211802509372),(339,13577312604387119996975),(354,19109822904840388723010964683852341270),(360,614054529363309102598229131288),(364,16107044897),(367,1121498023584948377),(368,35737886392352),(376,916151800548438076766691115058),(379,103669853607938883508887577),(380,9150404794861318774817),(397,13020373137),(404,9150287690829002579996),(405,1859630),(412,139104395567159),(414,119311106113690),(421,1441187618913452064),(427,247603725516224686323537100806),(428,10552222200190539653146),(429,824256598612434990),(431,136902218064017),(433,8486331036855090610223),(435,8634112117636982112294),(438,9335174026812032729202),(439,116562259886225),(441,1085488470972596418),(444,411077715827796721407849408258558233034758),(445,343),(447,35738154893360),(449,12027664488512367419398),(457,517972787999858726),(462,35738154893344),(463,8892366578101772320792),(465,20605366676720917908702815054700265506),(471,128656552321162),(476,139101241286703),(477,17594266632214),(482,563013732679901276),(483,276899572657911084732245871725231149004965029429477410),(485,1823983689890258962),(486,435612943369210359391100203294945976967215),(487,9298276037809067155484),(489,131944684052510),(493,33615931619901118408553625073744833612318033436706),(495,118761215754397),(499,544997684231667760),(501,1121502970581852305),(502,16980263066),(509,2072771),(514,14351814606019314769930),(515,32702437332454480851705718958408879864043574444066),(516,16980582433),(524,1053926984999059571),(525,1441187618913386528),(526,1925166),(535,1540279456911474758),(536,1540279456911474710),(537,1540279456911376406),(538,1540278906820018198),(555,100063678767134),(569,103366957998188231465033759),(570,106663165239441),(575,98967590625448),(577,1139527816330846322),(579,432),(591,76171477301774759091503164),(594,247603725626923168463912689682),(595,704545),(596,1062978718233084019),(598,14832697538),(604,139101241286801),(622,1080943079164477470),(624,891425031574052344718489354278),(625,100616656707630),(626,1139547609419292786),(634,1121530462131069129),(639,63779392733266),(640,1179695),(643,15906463915),(644,136351656124446),(659,1117024661197946937),(661,76473450412170705508991157),(663,1441253589946597408),(664,113648177664727395913367582),(665,12215058455),(666,1080994218401956012),(684,1139547611097038878),(698,134704335839346),(699,134155586912370),(700,134155586650226),(701,134154512908402),(713,139104933027954),(717,1139534962821079154),(718,4612203994514123972650),(720,517973337956999210),(722,9335169526508390031475),(736,139104932995288),(749,1540347076943732758),(750,12618608874393092939858),(751,134705007009907),(761,1116976274834137118),(763,30790016974870),(769,74962034455346687356141628),(772,11437499269896189689875),(777,3514655),(779,136351656296505),(780,13208386729564038815782),(782,544983387359035417),(785,6715263409007521685530),(793,413),(795,14499591230488700059682),(796,66528238829624),(800,1139547609419415666),(801,11031603344631304355874),(803,420),(804,7869884447800365154480098961014816),(809,3481903),(810,3547439),(811,13208413748962376736809),(812,3186995),(815,3383607),(817,3449143),(818,931007081019862640065883078686),(824,544971292731113504),(826,424),(827,124259109585010),(828,80273610948638),(833,3547457),(834,1053963273312501875),(835,74962256289190363632361504),(841,136904366006386),(846,9335169523761758806131),(854,96768433111086),(856,1080944184179867760),(859,136349643374625),(863,3449191),(864,11437274089914821189654),(870,3416427),(871,3481963),(873,517972787932479526),(875,16980262939),(878,13651153631026661179442),(879,1139547610090455154),(880,63229100089351),(882,1360118426701742121),(883,3416435),(884,3449203),(889,15705358563),(894,136355885244595),(897,3514711),(898,1612345298024603689),(903,428),(914,1035876298645553174),(947,1139547609688113266),(948,9335169523759611019379),(952,626472622134709627167352127603),(965,202317723639856),(992,80273610948686),(993,11142914320168420458531),(1011,35738154827808),(1016,508942495779250208),(1018,623997044287575753677247668339),(1021,26391433527334),(1023,136351656902713),(1042,63779392602162),(1077,34760565381070958293868591),(1088,114857251139358856892301372),(1092,416),(1131,299615645498780756036223762457),(1132,13872496542763753201752),(1135,3481959),(1140,886401642377635721902182293551),(1142,11142297321521979711530),(1144,11806425149669892284448),(1146,1135043453391888462),(1150,11437526296992653131814),(1159,111225787599529898595065903),(1163,1802435),(1175,3416445),(1178,950359589014364275),(1185,136347495292959),(1186,8634112117639532363818),(1190,562985690770702365),(1194,13208413754460270542886),(1195,1053905541636317214),(1196,108203325485551235583762470),(1203,886435798775101724901966872623),(1206,7748434218219788238904),(1208,1135043453391888414),(1212,13208332681418425950255),(1215,11142342363015744405542),(1223,83566574952471),(1230,1134973634403524686),(1237,126449676247070),(1255,100617260679225),(1258,14765596832),(1265,136905573990569),(1266,14094540954),(1270,563016481593032760),(1272,11806479192865420607517),(1275,13356005721448725102666),(1295,1121523865061089449),(1300,15906570445),(1306,1080992019110232231),(1316,11806479223652350337056),(1320,9298276032309361516649),(1325,1134992873239355453),(1326,100059182391327),(1333,1040432681274515591),(1336,4464621008333423632416),(1338,299615645461891771489036132384),(1340,29922832695026112912244742),(1361,7158165463545855164550),(1370,9335174029561348718773),(1377,122105197422654854925770786),(1382,15435620416),(1389,1135011021960126620),(1399,96718234826095207838384153),(1400,111225640025577860217970735),(1414,524335),(1416,98967590600734),(1418,98967590600768),(1425,1035907085978165279),(1426,128656954572938),(1428,1974499),(1432,1080992561818869790),(1438,1085466478122246174),(1444,1121515067961442473),(1448,16174948399),(1451,1135033558256771143),(1464,16980476092),(1468,1000289707586574404256400736290),(1482,1121515614361501830),(1495,1035927975088218151),(1501,9150620988537844391975),(1504,11437373169657520111647),(1505,101167352037399),(1515,1035911484024561697),(1520,4612194984014454849553),(1532,508942496047685664),(1542,131957100691503),(1551,487304290122605574901487157182466651111458),(1557,12214255663),(1562,810742502201352223),(1565,16107044911),(1567,1360149213027319846),(1583,108203104088588605979025455),(1594,1135039063197065294),(1596,126450682683423),(1616,203417369329699),(1621,1892398),(1624,114852565058373786924490781),(1635,10470228001),(1647,8486322008206566809616),(1651,8855473083357954695207),(1657,1597487),(1659,891425033308082321392344514600),(1664,10201784459),(1679,1139543208419590174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576199 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6e36f81f103ad 0x85c01d84731645 0xc6c0c4846f01ce 0xfcc38787030896) (w 0x1340df8131164a 0x177401d4051883a 0x32c44574085886e 0x2b345ab837d02e6)) (q (w 0x106421a808b0016 0x1444c783bb0076 0x22243738ca1125e 0x11bc10b80e708ca) (w 0x2140c4804d037e 0x1c3c3818b2507e6 0x16400b841d0262 0x6fc042818908de))) (q (q (w 0x1c0c592804d07e6 0x46c098841d0e1e 0x141c1428a288017 0x2dc4033404d833a) (w 0x3c40df810b009a 0x13600b800b083a 0x19e2028c0830015 0x144588816b0322)) (q (w 0x66c016830d00de 0x2c20e80a7017a 0x1240a6402d809a 0x25344fb82b70456) (w 0x1d8c4ab806d13e2 0x1643c987a50f56 0x1e743d0878f0f46 0x1b34341802d0106)))) (q (q (q (w 0x2fc20e8889090e 0x112005c11b0016 0xcac20e85930036 0xfc42ba84f48037) (w 0x117c0c483bf0386 0xb620e811b08ba 0xc07e819f03bd 0xe542e18575164a)) (q (w 0xb423884ad031e 0x1a4c097841d06de 0xba001c01b0656 0x274109847f00be) (w 0xb619580fb01fa 0xcfc56d803103fd 0x63c01680d3033e 0xb7c5a4847e805b))) (q (q (w 0x7d406f402f81f6 0x2b6c1868245090e 0x34c18681f701a6 0x63c0168155005e) (w 0x125c238846d095a 0x46c2d68003091e 0xec00d812f083a 0xe00b800b0656)) (q (w 0x27941f9837b0109 0xe00b800302fe 0xdbc311809f0f45 0xb6247803b07b2) (w 0x1e92017c0830005 0x15fc01787a3024e 0xb423284530aee 0xcac349841d0236))))) (q (q (q (q (w 0x3c400b800b0036 0x13c392400b8006 0x10dc225803b0a66 0x5c00180f10016) (w 0x2e0df80d28007 0x124c235841d0065 0x112c66340178272 0x5e09c81c9002e)) (q (w 0x6e09c81c90069 0xb6663835f0281 0x212a001c01b0005 0xa8c3fa402f8172) (w 0xce1ad844e8063 0x1a741b580ff013a 0x141c1d784170bd2 0xc237845f0312))) (q (q (w 0x12607e8b250de6 0xb4439d82a50e65 0x622026c0db0636 0x180a027c4ad089e) (w 0x119444080191962 0x134027836b0d0a 0x1e423f83cf04ee 0x8c4155817909c6)) (q (w 0x1f9c15a81a90456 0x1bfc0088293073a 0x6c40f180fb0c66 0x3f459281db0802) (w 0xc0c3830d093e 0x6c379809d0092 0x10640c04019883a 0x3f40248019000a)))) (q (q (q (w 0x1620e86f30006 0x661f686fd0089 0x1343b082a50eb1 0xb34163822b0462) (w 0x6c1ce87e70596 0x3a41868019093e 0x140d381b301a6 0xc008841d0526)) (q (w 0x664e7839c800b 0xaba022c19702bd 0x11fc0a482d70376 0xc0fe80fb03ca) (w 0x7ec01886ac8093 0x34c074814901de 0x1402481a703fa 0x28a2002c11b0006))) (q (q (w 0x14d41b583710066 0xc05e8b7103b6 0x42c06180fb083a 0x3844254031800a) (w 0xeec05d82b28067 0x2f40ed81970102 0x16400280c301e2 0x107400181bf0062)) (q (w 0x13e10c852e809b 0x1340c080a90309 0x107437980030062 0xc608d800501fa) (w 0xd2c15a80471545 0xc4067830d0066 0x19d446f84870d06 0x29c05e841d0006)))))) (q (q (q (q (q (w 0x3143b84033800a 0x4e4019404780ba 0x1407780470372 0x14c2023c003083a) (w 0x44415a80bb0776 0x13631986f502a2 0xd402684e30019 0x15e40f6859b0afe)) (q (w 0x1bcc077804701ee 0x44018800501e2 0xca023c41d0006 0xeea019c0050102) (w 0x25c4015404d9786 0xdc15a804c80a3 0x13c3564037832e 0x1362438683009a))) (q (q (w 0x3c401b80a703c5 0x14062805d0062 0x11c019824500a2 0x140408003083a) (w 0x3dc33b80248067 0x1bcc00180470066 0x62012c031083a 0xc340378b15001a)) (q (w 0x92006c0ef019e 0x9602480198236 0x360fe84090019 0xa1c19f81fb0d59) (w 0x2fc05e80a7008a 0x64012800d000a 0x3601280cf0006 0x213441d8be10e45)))) (q (q (q (w 0x1ab40268219108a 0x3c400b823509ba 0x14012841d0022 0x3bc10082a3056a) (w 0x6407b81fd0292 0x32ac08d800d0006 0x22fc5288c5e8007 0xcf2002c81b116e)) (q (w 0x177c2e289e309da 0x2c34001400d8246 0x5e00186870023 0x1e9467385271781) (w 0x9628080028033 0x8944bf88ed02c1 0x194c03f8c3b0063 0xc5868675002e))) (q (q (w 0x1dc30b4033837e 0x200c4748844806f 0x1d22022c8431096 0x19402d87230972) (w 0x198c3c988431096 0xbe2023c0030c8e 0x7441e687ff0972 0x1fc00181450286)) (q (w 0x1ea422b83cc8093 0x198c02380490f42 0x19d4323867b0ca6 0x1fc25380030c66) (w 0xfb449a80e8808f 0x2b344aa40498066 0x237c421884b0306 0x191c33180190cea))))) (q (q (q (q (w 0xde01b83cc809b 0x17da027c24501b9 0x22d415f837f0422 0x18cc33d80d1006e) (w 0x191c33186750ca6 0x13cc112807f094e 0x1662848664806f 0x16e43580a11105)) (q (w 0x22d443d82bf07b5 0x14287890f00b6 0x1e2c02c80370096 0x6402682250346) (w 0x198c00b84a700fe 0x1b6c37a865311be 0x12431986750c8e 0x55a002c0030066))) (q (q (w 0x77200bc1e70c86 0xc2019c1eb0c86 0x2c018c6750ca6 0x30ac5868bf9061a) (w 0x92415b829a8017 0xc0058c3a806f 0x1b941e58b788017 0x60c33a86530ff6)) (q (w 0x12e0df80e88093 0x91412982490092 0x20fc0c18bc10542 0x191c33188430f6e) (w 0xd7c3be404981a2 0x136001818319be 0xa844bf82450095 0x12409f8145009a)))) (q (q (q (w 0x194c03f84a701a2 0xc32386630cea 0xa9c03d80888093 0xaec020873f0066) (w 0xf3401b897f057a 0x1e743d087930306 0x1fc27980490f12 0x18cc36d867b05b2)) (q (w 0x191c33186750ca6 0xe0414740338006 0x167436984d50542 0x213442289670306) (w 0x6da024c843107e 0xaec1298071015a 0x2f0401b897f0542 0x4fc0a2878b009a))) (q (q (w 0xc0688049044a 0x18cc36d807f094e 0x198c33a88df0ca6 0x26ac369404b8c8e) (w 0x12c3d087a30306 0x129c00184090066 0x1400582d900fe 0x592005c539000b)) (q (w 0x33405682490b0a 0x1b4c1d182c501ca 0x21144b3818309b2 0x212c40187b7107e) (w 0x19d446f87931086 0x19c2019c6470dd2 0x1360018bbb041a 0x2b0c47e82530795))))))) (q (q (q (q (q (q (w 0x1663e788bd1136 0x16e25887bf0745 0x1dc02c86d30726 0xdc33a865311da) (w 0xf1a02cc6470cc6 0x19c40f388a7040a 0x56410582e10fce 0x19d446f854700b2)) (q (w 0x9ea02cc6470dd2 0x22d447e867104a6 0xdc02c87cb112e 0x191c33185cd009a) (w 0x541a5404d8006 0xedc3b4830d0fce 0x17342d081350a1a 0x297200ac6330cf6))) (q (q (w 0x13a026c003009a 0x5414d830d037e 0x115c0b789570306 0x1e843c787a90f46) (w 0x198c019804d0f12 0x142e6800b0c8e 0x1014362404d8006 0x68416281cb09c2)) (q (w 0xce44bc8b150746 0x20fc42282430306 0x1e4c42188030f6e 0x19d446f85cd0a8e) (w 0x317c02d86d2809f 0x16e0c1807710fa 0x317c03a84b1078d 0x82c43e82e1093a)))) (q (q (q (w 0x151c02d815900ee 0x19d446f86530b5a 0x173463c86470dd2 0x16c08085c080b7) (w 0x1e3c19c8d1e80b7 0x16b429c804f00b6 0x1360028003009a 0x13e12482b90535)) (q (w 0x1fec0f787bf0949 0x94c32b80ad0b42 0x21f41788877093a 0x237c027807100ee) (w 0x191c37486630cea 0xc4a180030306 0xd5a02dc00318f2 0x4d437085170086))) (q (q (w 0x7c05640438b42 0x13c129801f8086 0x60c32b89790ada 0x1ea43d187ab12ae) (w 0x1e243ce87a112e2 0x198c33a88df00b6 0x16e00186470dd2 0x134001800b1856)) (q (w 0xe0c0d78bc080bf 0x25e426184e10716 0x2b402140678306 0xa8404982790e0a) (w 0xe2c09683bb053e 0x1efc24e8c5f0da6 0x1ac43e888510ee 0x151c0c1807100ee))))) (q (q (q (q (w 0x198c33a88df0b5a 0xc63c80030c8e 0x14345a8855e8087 0x1e6459e83d509f2) (w 0x317c4bc84cf0a02 0x10c3d087a312ae 0x2c33a88df0d9e 0x1402f804d0006)) (q (w 0xe7a005c0031856 0x10e421813f0286 0x2c002801d0005 0x2b44f683a2803b) (w 0x115c14f80cb0856 0x1e743c4804f0cae 0x191c331867511be 0x1360c186d30702))) (q (q (w 0x14e43d1886b0f31 0x129c03f801d0f42 0x1600280030016 0x2c32005c1bf03a5) (w 0x74c0df8c3b0062 0x25fa00ec003000a 0x2fe447882bb002e 0x746154017844a)) (q (w 0xe2c09e401d8006 0x13e0c187fa8063 0x1e8402fcc790005 0x1ee29c801c80f3) (w 0x13a040c0c70c11 0x30ac001400b8016 0x79c20d88448107 0x1b2c033849d01d6)))) (q (q (q (w 0x2d408e864d0d22 0x151c040807100ee 0x1040ac85ad0306 0x1b4c4d5803a8083) (w 0x13c02080678f46 0x19d446f86330cf6 0x1e40c186470cc6 0x7403d805b0006)) (q (w 0x1b143df8124810b 0x87c10d8a7909c2 0x1c403b806b161a 0x237c2a382770102) (w 0x60c32386630cea 0x87c10d8c1e8113 0x1e243ce89570f26 0x16c2d680850112))) (q (q (w 0x742a3800504ee 0x60c03d867511be 0x156202dc00300f2 0xca020c1710082) (w 0xa6c020850900b2 0x13c0df80dd048a 0x19d446f86330cf6 0x17340c186470cc6)) (q (w 0x82c4a2404180de 0x15640a380770a1a 0x2b2027c1710006 0xa7c1d182530046) (w 0x347c28486d311fa 0x1643c4879d0f46 0x1040278033043e 0x1e40c1805b0b9a)))))) (q (q (q (q (q (w 0x74002827702e2 0xc03d86470cc6 0x1e8200ec0031856 0x2c02140238016) (w 0x1fc00180230006 0x2132011c005003a 0x90c1b38845003e 0xd1c0d4815b107e)) (q (w 0x60c5e080810542 0x198c25380d10086 0x101a00fc0030c8e 0x1e4c0c18075009a) (w 0x1e743d087a312ae 0x194c46f801f0f12 0xc01185390cea 0x1fc253800504ee))) (q (q (w 0x14aa00fc547003a 0x7c037846f13aa 0x7e00e8139000a 0x8ec42184b917ad) (w 0x11d419440238f42 0x22c409f8bd70096 0x1e8445b823b1086 0xce00e801f00f6)) (q (w 0x1400e800b00fd 0x211a005c0330006 0x3445e083470092 0x19d446f807f094e) (w 0x2c1e986470cc6 0x7403f80330306 0x2e001801f00f6 0xe043d4808101a9)))) (q (q (q (w 0x68c25884d502d2 0x1d436981cb12b2 0x11c022897f18be 0x8c55a81830032) (w 0x237c331800b00de 0x1ec33a86470ca6 0x74253807f003e 0x16001800504ee)) (q (w 0x1b415b829906f1 0x8e40f380ea8017 0xf2c3278b0d187e 0x1ac5d78c3b0f7e) (w 0xeec33d8653018e 0x1dc29c86330cea 0x13cc00280f10006 0x7629c87a48033))) (q (q (w 0x194c3318037002e 0x18cc33a86470cf6 0x1e4c3ce878909e6 0xc00c87a10306) (w 0xc436940178106 0x60c43e87bf18be 0x1dc33a88df00be 0x3c400b806b0776)) (q (w 0x19a002c003000a 0x143d08183002e 0xe8c36940058006 0x5643e187b6802f) (w 0xc0028c2a8033 0x23c40058bf8800b 0x21dc41d887f0136 0x1dc03883bb018e))))) (q (q (q (q (w 0x195400c86330cf6 0x59c0b4400b890e 0x18c3ba401f8d92 0x7c1e580f301a6) (w 0x2fe403682b7061a 0x20ec43f88f114e2 0x1b6c33d807710ee 0x121c32a80190c66)) (q (w 0x1425f800b01e2 0x2e002853b0006 0x1cfa00fc53b0009 0x19ec3c98aef0972) (w 0xc28087a50c66 0xc615800b003e 0xeb404684a88017 0x8e29f8004803f))) (q (q (w 0x221463a80f91619 0x12fc03b8c3b0f7e 0x8c001800b000a 0x1e4a018c0050a76) (w 0x12fc3d28b3101f2 0x1eac3c48023000a 0x14ec00180310016 0xa002c083000a)) (q (w 0x654013400b80ee 0x1784069402385b6 0x23408980a7003e 0x9c2768a34803f) (w 0x12a2018c2db143e 0x40c294812102ea 0x3241dd4033810e 0x34c32680f1016a)))) (q (q (q (w 0x1fec0df81e701d6 0x21d40bc806b00e2 0xad41868077004e 0x13cc3f88bf9044a) (w 0x195400c8b0d1876 0xde0028003090e 0x134446b83b90e9d 0x2c43d888310ea)) (q (w 0xdc29f80030022 0x5a2020c0031876 0x146428d82cb0162 0x2bc452482e111b2) (w 0x21fc441887511ea 0x21ec43b88850136 0x1bd400c8b0d00ee 0x18cc34186550db6))) (q (q (w 0xc01b8041090e 0x3407140198a7e 0xb6c05e817b014a 0x1c588867903c6) (w 0x7c001816d0066 0x1cfc01f8500801b 0x1ea4268879b11ae 0x1e9429f87a1001a)) (q (w 0x6400180050f26 0x7e0398002801b 0x53c1ec843707bd 0x25c42f983e711b2) (w 0x1d8c37a801f0f52 0x1eac4a686330fe2 0x1e4c3d28225001a 0xc29f80190f42)))))))) (q (q (q (q (q (q (w 0x2fe436d807c801b 0x21f400cc6330fe2 0x1efc442883b0136 0x6f40378c34803f) (w 0x7a019c0ef0292 0x12fc01180330016 0x142d6800d0006 0x7e0068003181a)) (q (w 0x1f041e2818b00ad 0x29ac4ce888514b6 0x1d3c25c810d02a6 0x1ca415a82cd061a) (w 0x21f403287f117f2 0x1400880771106 0xce00f800d0006 0x1ca463a84b90e9d))) (q (q (w 0x220c0328af1059a 0x2c343f8807710f6 0x7c01986330db6 0xc61d800d0006) (w 0x2c440378ab4803f 0x643d5403381de 0x1e242d680230066 0x1e4c112800d0f46)) (q (w 0x12fc001801f0f4a 0x1e4c3cc8069000a 0x3034001801f0f4a 0x14ec006c003001a) (w 0xd640d286d6803f 0x5f441d844b0882 0x14e438786130016 0xde001800d000a)))) (q (q (q (w 0x18dc01386c719ed 0xc8c19082b50e0a 0x1afc2d687e705c2 0x3d41ac403f8c8e) (w 0x1c4106831b09c2 0xfc1af821f0eea 0x127430986bf0e52 0x2214387864700ca)) (q (w 0x21dc3df883b10fa 0x7c01b800b10f6 0x1400185ad0a72 0x1b7201bc00d0a8e) (w 0x1c405180950126 0x10632386e90776 0x10e04780911049 0x10402180710145))) (q (q (w 0x10e29c800c8083 0x5e105820d002d 0x542d7820f0c31 0x91402e856d002b) (w 0xb8418685a5037a 0x21f424e80170fce 0x21dc3df8883110a 0x1afc374800b10f6)) (q (w 0x3400280430c8e 0x4401b801f0006 0x220c47a8040808b 0x173403b88770f7e) (w 0xc01b8011008a 0x1060778558806f 0x2c94231805501d1 0x27c415a8362808b))))) (q (q (q (q (w 0x2fc33c87630326 0x1e4c0e08045014e 0xad42e7839c808b 0x5e410480270b42) (w 0x162431b86c709c2 0x86c32386bf0b5a 0x112013c03f043e 0xac27f824507e6)) (q (w 0x1a0c02087ab004e 0x14e43d18957090e 0x1e743c4800d0a8e 0x1e8400180050f26) (w 0xaa013c037003e 0x6f4122805d002a 0x1f9c170830d0b4a 0x1e2400687ab002e))) (q (q (w 0x1ea400287930f3a 0x1afc4ab87a3004e 0x1e8400180430c8e 0x1922006c037003e) (w 0x13fc04b80ed0cb2 0x17342c08a4900a2 0x121c4ab8683001a 0x1e8401387a90086)) (q (w 0x1e243ce8793003e 0x141498003006e 0x1b043a740058036 0x3640bb400d975e) (w 0x14fc0ea8119000e 0x372003c0050006 0x1840ae850508a6 0x1d9c0e282e30bca)))) (q (q (q (w 0xdb42c9864109ca 0x5411e817e802b 0x1e0028593000e 0x560fc807704a9) (w 0x197c61580770019 0x3661d88f10cf6 0x1e943d08a750f51 0x1ffc5868015001a)) (q (w 0x73424180b6801b 0x5600280350282 0x14cc00a85390019 0x1c001853f0076) (w 0x140058104801b 0x1ea42f98a74802f 0x1e943d0879b03f2 0x14fc00a8b0d002e))) (q (q (w 0xc003800d0a72 0x1d3c15e8808800f 0x1cfc15e878e801b 0x3040148486802b) (w 0x2c3a7880910f6 0x2e29f8003000a 0x60c170821b0041 0x1e743c787a10f56)) (q (w 0x1c002800b0f12 0x1e29f80110006 0x44003800b0029 0x210c17b802e800f) (w 0x8cc219400b8e92 0xdf414f86670e06 0x1adc0058bd70306 0x4a429983eb0ffe)))))) (q (q (q (q (w 0x129c01a807f0282 0xc29f80070272 0x743f88002800f 0x1c00b87928017) (w 0xc408c8b94802b 0x17cc08f81cf03b2 0x5400b800b056a 0x1c29c853f0006)) (q (w 0xe43d2400b800a 0xfac00a8bd7002e 0x4e425380350282 0x1c29f85390016) (w 0x202400681f2800f 0x44001800500ee 0x2e00180d70076 0x1ea429d80b30f41))) (q (q (w 0x143f887a5007a 0x1cfc15e87990006 0x14ec3d0400d8f1e 0x1e9410d80210306) (w 0x343d587f105c2 0x1e743c48003000a 0x363c7873f057a 0x91438185db12d9)) (q (w 0x1adc0fc861d0e1e 0xd40a0853307d6 0xaf40068139094e 0x2c39f87930f1e) (w 0x3600b800b800a 0x34040cc40118f26 0x1407b800300a6 0xcc00c8000802b)))) (q (q (q (w 0x303411284bf0046 0x1e8c3c480030f4a 0x10ba000c0050b5a 0x114c1b98703086e) (w 0x43c33b870f07e6 0x429d8b291356 0x5400280f7005a 0x1e6c00880070016)) (q (w 0x132c0884001801a 0xfcc37984310176 0x15fc381857b0296 0x17cc0fc86390e1e) (w 0x343cd80010f52 0x1c00580f70022 0xc6c0124001800a 0xe00480018002))) (q (q (w 0x2002c35d0001 0x4c0004007801e 0x2e67980008013 0x21cc2328cb11071) (w 0x7841fd89170ee6 0x14000841d10c6 0x1ac40058889125e 0xe00180070012)) (w 0x40018cf30235 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h95 h96 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2576199 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4034,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u109 Z2097 109),Z3319⟩,⟨⟨(R Z400 u71 71),(R Z4111 u103 103),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1303 18),(R u112 Z2371 112),Z3617⟩,⟨Z650,Z1490,(R u119 Z2729 119),Z3874⟩,⟨Z934,Z1766,Z2966,Z3957⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R u98 Z2158 98),Z3439⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1367 u31 31) u59 59),Z2512,Z3716⟩,⟨Z715,Z1513,Z2779,Z3902⟩,⟨Z970,Z1855,Z3010,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4072 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1232 u96 96),(R u112 Z2261 112),Z3496⟩,⟨⟨Z518,Z4162,Z518,Z518⟩,Z1403,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z782,Z1617,(R u127 (R u119 Z2847 119) 127),Z3920⟩,⟨Z1025,(R u98 Z1936 98),Z3113,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4093,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1267,(R (R u109 Z2327 109) u125 125),Z3574⟩,⟨Z600,Z1440,Z2673,Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1719 34),Z2912,Z3939⟩,⟨Z1072,(R Z2033 u48 48),Z3223,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4038 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1130,(R u34 Z2119 34),Z3325⟩,⟨⟨Z405,(R Z4117 u107 107),Z405,Z405⟩,(R u82 Z1323 82),(R u63 Z2401 63),Z3635⟩,⟨(R u109 Z654 109),(R Z1498 u125 125),(R u119 Z2739 119),Z3882⟩,⟨Z938,(R u34 Z1801 34),Z2972,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2174,Z3451⟩,⟨⟨(R u65 Z450 65),Z4150,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,Z2538,Z3722⟩,⟨Z722,Z1521,Z2788,(R Z3906 u103 103)⟩,⟨(R u18 Z981 18),(R u109 Z1887 109),Z3016,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4076 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,(R u112 Z2267 112),Z3505⟩,⟨⟨Z525,Z4166,Z525,Z525⟩,Z1411,(R u119 Z2621 119),Z3799⟩,⟨Z791,(R Z1628 u31 31),Z2872,(R Z3925 u96 96)⟩,⟨Z1038,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),Z4004⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4097,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1277,(R (R Z2351 u45 45) u48 48),Z3579⟩,⟨Z614,Z1452,Z2690,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),Z2932,Z3943⟩,⟨(R u18 Z1082 18),(R u112 Z2054 112),(R (R Z3227 u125 125) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3335⟩,⟨⟨(R u1 Z421 1),(R Z4121 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),(R u112 (R Z2483 u111 111) 112),Z3651⟩,⟨Z671,Z1502,Z2756,Z3886⟩,⟨Z949,(R u34 Z1813 34),Z2991,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z174,Z4062,Z174,Z174⟩,Z1202,(R Z2193 u59 59),Z3464⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u7 Z729 7),Z1534,Z2800,Z3912⟩,⟨(R u82 Z997 82),Z1905,Z3087,Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4080 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R u109 Z2307 109),Z3536⟩,⟨Z531,Z1418,Z2652,Z3809⟩,⟨(R u112 Z818 112),Z1659,(R Z2881 u55 55),(R Z3929 u107 107)⟩,⟨Z1046,(R u98 Z1950 98),Z3197,Z4008⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4101,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1285,(R u112 (R u109 Z2359 109) 112),Z3595⟩,⟨Z618,(R Z1468 u31 31),Z2697,Z3849⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z3947⟩,⟨(R u18 Z1094 18),(R Z2060 u103 103),(R u63 Z3265 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R u98 Z2148 98),Z3385⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1349,(R (R u112 Z2487 112) u128 128),Z3686⟩,⟨Z700,Z1507,Z2767,Z3898⟩,⟨Z961,(R u98 Z1839 98),Z2997,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4066 u96 96),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1215,Z2226,Z3489⟩,⟨⟨(R Z510 u66 66),Z4158,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1398,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨Z777,Z1546,(R u127 (R u119 Z2834 119) 127),Z3916⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),(R Z3094 u59 59),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,Z1259,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3553⟩,⟨(R (R Z560 u79 79) u107 107),Z1428,Z2656,Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R u119 Z2888 119),Z3935⟩,⟨Z1058,Z2011,(R Z3201 u61 61),Z4012⟩⟩,⟨⟨⟨(R u7 Z323 7),(R Z4107 u103 103),(R u7 Z323 7),(R u7 Z323 7)⟩,(R u18 Z1290 18),(R u112 Z2367 112),Z3613⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨Z917,Z1746,(R (R Z2960 u123 123) u125 125),Z3953⟩,⟨(R u82 Z1109 82),Z2080,(R u63 Z3271 63),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4035 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R u109 Z2109 109),Z3321⟩,⟨⟨(R Z402 u71 71),(R Z4112 u103 103),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1305 18),Z2374,Z3619⟩,⟨(R u109 Z651 109),(R (R Z1495 u95 95) u125 125),(R u119 Z2730 119),Z3875⟩,⟨Z935,Z1768,Z2968,Z3958⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4053 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u98 Z2160 98),Z3445⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1369,Z2513,Z3718⟩,⟨Z719,Z1515,Z2781,(R Z3903 u96 96)⟩,⟨(R u18 Z971 18),Z1868,Z3012,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4073 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1233 u96 96),(R u112 Z2262 112),Z3498⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,Z1404,(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z783,Z1618,(R u127 (R u119 Z2850 119) 127),Z3922⟩,⟨Z1027,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1268,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3575⟩,⟨Z606,(R Z1441 u96 96),Z2678,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2920,(R Z3940 u79 79)⟩,⟨Z1076,(R u112 Z2051 112),(R (R Z3224 u125 125) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4039 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1132 7),(R u34 Z2122 34),Z3327⟩,⟨⟨Z406,(R Z4118 u107 107),Z406,Z406⟩,(R u82 Z1325 82),(R u63 Z2402 63),Z3639⟩,⟨(R u109 Z663 109),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z3883⟩,⟨Z940,(R u34 Z1802 34),Z2977,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2179,Z3460⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1388 u95 95),Z2539,Z3724⟩,⟨Z723,Z1525,Z2793,(R Z3907 u107 107)⟩,⟨(R u18 Z982 18),Z1888,Z3017,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4077 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1242,(R u112 Z2268 112),Z3517⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,Z1412,(R u119 Z2633 119),Z3800⟩,⟨Z794,(R Z1629 u31 31),Z2875,Z3926⟩,⟨Z1039,(R u98 Z1944 98),(R Z3123 u128 128),Z4005⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4098,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1280,(R u112 (R u109 Z2356 109) 112),Z3582⟩,⟨Z615,Z1453,Z2691,Z3842⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨(R u18 Z1083 18),(R u112 Z2055 112),(R Z3229 u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4045,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u119 Z1159 119),(R u34 Z2134 34),Z3337⟩,⟨⟨(R u1 Z423 1),(R Z4122 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3665⟩,⟨Z675,Z1503,Z2757,Z3895⟩,⟨Z951,(R u98 Z1836 98),Z2992,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨Z177,Z4063,Z177,Z177⟩,Z1205,(R Z2195 u59 59),Z3465⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R u7 Z735 7),Z1535,Z2801,Z3913⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z3091,Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4081 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,(R u109 Z2309 109),Z3540⟩,⟨Z532,Z1420,Z2653,Z3810⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1663 1) 34),(R Z2882 u55 55),Z3932⟩,⟨Z1048,(R u7 Z1965 7),(R Z3198 u61 61),Z4009⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4102,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1286,(R u109 Z2361 109),Z3596⟩,⟨Z619,(R (R Z1469 u31 31) u61 61),Z2700,Z3854⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),Z2947,Z3948⟩,⟨(R u82 Z1103 82),Z2064,(R u63 Z3266 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,(R u98 Z2151 98),Z3412⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u31 31) u59 59),Z2488,Z3696⟩,⟨Z701,Z1509,Z2768,Z3899⟩,⟨Z963,(R u98 Z1840 98),Z2998,(R (R Z3970 u79 79) u107 107)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4067 u96 96) u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1218,Z2231,Z3491⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1399,(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨Z778,(R Z1547 u96 96),(R u127 (R u119 Z2837 119) 127),Z3917⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),(R Z3096 u59 59),Z3990⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,Z1260,(R (R u109 Z2324 109) u111 111),Z3559⟩,⟨Z565,Z1429,Z2664,Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),(R u119 Z2891 119),Z3936⟩,⟨Z1063,Z2014,Z3220,Z4013⟩⟩,⟨⟨⟨(R u7 Z362 7),(R Z4108 u103 103),(R u7 Z362 7),(R u7 Z362 7)⟩,(R u18 Z1293 18),(R u112 Z2368 112),Z3614⟩,⟨Z632,Z1478,(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨Z922,Z1751,(R (R Z2961 u123 123) u125 125),Z3954⟩,⟨(R u82 Z1113 82),(R Z2086 u45 45),(R u63 Z3273 63),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R Z2114 u107 107),Z3323⟩,⟨⟨(R Z403 u71 71),(R Z4113 u103 103),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1316 82),Z2375,Z3620⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),Z2733,Z3880⟩,⟨Z936,Z1799,Z2969,Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4054 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R u98 Z2163 98),Z3446⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,Z2525,Z3719⟩,⟨Z720,Z1516,Z2782,Z3904⟩,⟨(R u18 Z972 18),(R Z1877 u45 45),Z3013,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4074 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,Z2265,Z3500⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,Z1406,(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨Z785,Z1620,(R u119 (R Z2855 u103 103) 119),Z3923⟩,⟨Z1032,(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4095,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1273,Z2329,Z3577⟩,⟨Z612,(R Z1446 u96 96),Z2681,Z3832⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1730 98),Z2921,Z3941⟩,⟨(R u18 Z1077 18),(R u112 Z2052 112),(R (R Z3225 u125 125) u128 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1135 7),(R u34 Z2125 34),Z3328⟩,⟨⟨(R u1 Z411 1),(R Z4119 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1329 82),(R u112 Z2472 112),Z3641⟩,⟨(R u109 Z664 109),Z1500,Z2753,Z3884⟩,⟨Z941,(R u34 Z1810 34),Z2978,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,Z1199,Z2185,Z3462⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R (R Z1389 u95 95) u123 123),Z2541,Z3749⟩,⟨Z725,Z1532,Z2794,Z3910⟩,⟨(R u18 Z983 18),(R u109 Z1898 109),Z3071,Z3981⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4078 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1245,Z2269,Z3521⟩,⟨Z529,Z1413,(R Z2644 u123 123),Z3803⟩,⟨Z814,(R Z1630 u31 31),Z2878,Z3927⟩,⟨Z1043,(R u98 Z1948 98),Z3177,Z4006⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4099,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1282,(R u112 (R u109 Z2357 109) 112),Z3589⟩,⟨Z616,Z1455,Z2693,Z3847⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨(R u18 Z1087 18),Z2056,(R u63 Z3235 63),(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4046,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u119 Z1168 119),(R u34 Z2135 34),Z3339⟩,⟨⟨(R u1 Z424 1),(R Z4123 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3670⟩,⟨Z692,Z1504,Z2761,Z3896⟩,⟨Z952,(R u98 Z1837 98),Z2994,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,Z1211,(R Z2196 u59 59),Z3467⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,Z1394,(R u34 (R u18 Z2561 18) 34),Z3769⟩,⟨Z737,Z1536,Z2802,Z3914⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R Z3092 u59 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4082 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,(R u109 Z2311 109),Z3543⟩,⟨Z541,Z1423,Z2654,Z3813⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 (R u1 Z1666 1) 34),(R Z2883 u55 55),Z3933⟩,⟨Z1051,(R u7 Z1971 7),(R Z3199 u61 61),Z4010⟩⟩,⟨⟨⟨(R u7 Z319 7),(R (R Z4103 u103 103) u107 107),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1287,(R u109 Z2363 109),Z3602⟩,⟨Z620,(R (R Z1470 u31 31) u61 61),Z2707,Z3858⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),Z2948,(R Z3949 u103 103)⟩,⟨(R u82 Z1107 82),Z2067,(R u63 Z3268 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4050 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1186,(R u98 Z2154 98),Z3432⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1364 u31 31) u59 59),Z2499,Z3703⟩,⟨Z702,Z1510,Z2776,Z3900⟩,⟨Z966,(R u98 Z1841 98),Z3003,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z194,(R (R Z4068 u96 96) u107 107),Z194,Z194⟩,Z1224,Z2232,Z3493⟩,⟨⟨Z513,Z4160,Z513,Z513⟩,Z1400,(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨Z779,(R Z1548 u96 96),(R u127 (R u119 Z2841 119) 127),Z3918⟩,⟨Z1021,(R u34 Z1922 34),Z3111,Z3992⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3560⟩,⟨Z588,Z1430,Z2665,Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),Z2897,Z3937⟩,⟨Z1064,Z2017,Z3221,Z4014⟩⟩,⟨⟨⟨(R u7 Z363 7),(R Z4109 u103 103),(R u7 Z363 7),(R u7 Z363 7)⟩,(R u18 Z1297 18),(R u112 Z2369 112),Z3615⟩,⟨(R Z640 u45 45),Z1479,(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨Z924,Z1763,(R (R Z2964 u123 123) u125 125),Z3955⟩,⟨(R u82 Z1115 82),(R Z2089 u45 45),Z3317,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2117,Z3324⟩,⟨⟨(R Z404 u71 71),(R Z4116 u107 107),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1319 82),(R u63 Z2399 63),Z3632⟩,⟨(R u109 Z653 109),(R (R Z1497 u95 95) u125 125),Z2736,Z3881⟩,⟨Z937,(R u34 Z1800 34),Z2971,Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2172,Z3447⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1375,Z2537,Z3721⟩,⟨Z721,Z1519,Z2787,Z3905⟩,⟨(R u18 Z974 18),(R u109 Z1886 109),Z3015,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4075 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,(R u112 Z2266 112),Z3501⟩,⟨⟨Z524,Z4165,Z524,Z524⟩,Z1407,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨Z789,Z1623,Z2859,Z3924⟩,⟨Z1037,(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z4002⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4096,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1274,Z2349,Z3578⟩,⟨Z613,Z1447,Z2682,Z3835⟩,⟨(R u18 Z890 18),(R u98 Z1731 98),Z2922,Z3942⟩,⟨(R u18 Z1081 18),Z2053,(R (R Z3226 u125 125) u128 128),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4043,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1141 7),(R u34 Z2128 34),Z3333⟩,⟨⟨(R u1 Z420 1),(R Z4120 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3644⟩,⟨(R Z665 u79 79),Z1501,Z2755,Z3885⟩,⟨Z948,(R u34 Z1811 34),Z2989,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z173,Z4061,Z173,Z173⟩,Z1200,(R Z2191 u59 59),Z3463⟩,⟨⟨(R Z483 u2 2),Z4153,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u7 Z726 7),Z1533,Z2799,Z3911⟩,⟨(R u18 Z985 18),(R Z1901 u103 103),Z3086,Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4079 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1247,(R Z2273 u107 107),Z3524⟩,⟨Z530,Z1415,Z2647,Z3806⟩,⟨(R u112 Z816 112),(R Z1631 u31 31),(R Z2880 u55 55),(R Z3928 u103 103)⟩,⟨Z1044,(R u98 Z1949 98),Z3195,Z4007⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4100,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1283,(R u112 (R u109 Z2358 109) 112),Z3591⟩,⟨Z617,Z1464,Z2696,Z3848⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),(R Z3946 u96 96)⟩,⟨(R u18 Z1089 18),(R u112 Z2057 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z2145 98),Z3341⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3684⟩,⟨Z695,Z1506,Z2762,(R Z3897 u79 79)⟩,⟨Z960,(R u98 Z1838 98),Z2995,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z185,(R Z4065 u96 96),Z185,Z185⟩,Z1214,Z2223,Z3488⟩,⟨⟨(R Z509 u66 66),Z4157,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1395,(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R Z747 u31 31),Z1545,Z2804,Z3915⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R Z3093 u59 59),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z275,Z4088,Z275,Z275⟩,Z1256,(R u109 Z2320 109),Z3546⟩,⟨Z546,Z1424,Z2655,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R Z2884 u55 55),Z3934⟩,⟨Z1057,(R Z1979 u55 55),(R Z3200 u61 61),Z4011⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4106 u103 103),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1288,(R u109 Z2365 109),Z3604⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),Z2719,Z3860⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125),(R Z3950 u107 107)⟩,⟨(R u82 Z1108 82),Z2074,(R u63 Z3269 63),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1187,(R u98 Z2157 98),Z3437⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u31 31) u59 59),Z2511,Z3706⟩,⟨Z713,Z1512,Z2778,Z3901⟩,⟨Z967,Z1852,Z3004,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1227,Z2233,Z3495⟩,⟨⟨Z517,Z4161,Z517,Z517⟩,Z1401,Z2594,Z3787⟩,⟨Z780,(R Z1552 u96 96),(R u127 (R u119 Z2843 119) 127),(R Z3919 u79 79)⟩,⟨Z1023,(R u98 Z1932 98),Z3112,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4092,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1265,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3572⟩,⟨Z590,Z1436,Z2671,Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),(R Z2911 u128 128),Z3938⟩,⟨Z1069,Z2021,Z3222,Z4015⟩⟩,⟨⟨⟨Z392,(R Z4110 u103 103),Z392,Z392⟩,(R u18 Z1299 18),(R u112 Z2370 112),Z3616⟩,⟨(R Z643 u45 45),Z1481,(R u119 Z2727 119),Z3873⟩,⟨Z926,Z1764,Z2965,Z3956⟩,⟨(R u82 Z1119 82),(R u109 Z2096 109),Z3318,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
