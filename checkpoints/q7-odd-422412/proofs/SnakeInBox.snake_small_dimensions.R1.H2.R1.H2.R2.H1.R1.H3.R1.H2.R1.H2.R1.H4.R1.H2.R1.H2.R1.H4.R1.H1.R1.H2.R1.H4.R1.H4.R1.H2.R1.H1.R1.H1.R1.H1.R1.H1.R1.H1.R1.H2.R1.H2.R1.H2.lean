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
private def s2576199 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030833297) (lf 1810645) (lf 3359063)) (node (lf 3422740499) (lf 66524279136297) (lf 132506789159081) (lf 136349106503696)) (node (lf 121508719730829) (lf 614467) (lf 134156727894226) (lf 1335374)) (node (lf 7046832169) (lf 62127843434573) (lf 3326211) (lf 16643981379))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 14832771233) (lf 3457387)) (node (lf 954848893111279762) (lf 16711622825) (lf 68726792478797) (lf 131951596797976)) (node (lf 10805813401) (lf 1876181) (lf 139104933028083) (lf 11677491246)) (node (lf 58827026554891) (lf 16309182611) (lf 3195173) (lf 16107044950))) (node (node (lf 11476885643) (lf 4094107701) (lf 827491) (lf 3449251)) (node (lf 100065759912082) (lf 102816283967642) (lf 9298226494919463764140) (lf 126454307012636)) (node (lf 1859747) (lf 14564335817) (lf 13872528070710125199416) (lf 12214517814)) (node (lf 7315267629) (lf 48934106488855) (lf 3408183) (lf 133056342933606))) (node (node (lf 5301854219) (lf 1396146674501828646) (lf 15504007335) (lf 85771570872336)) (node (lf 32437673615379) (lf 16980091061) (lf 16174948529) (lf 1875998)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 139104664527069) (lf 128655343566906)) (node (lf 11879702699) (lf 16711884953) (lf 3178821) (lf 11879702699)))) (node (node (node (lf 1597575) (lf 16174686353) (lf 16980353237) (lf 3244381)) (node (lf 10403094675) (lf 11511025036863824265240) (lf 59930565173291) (lf 10200834072)) (node (lf 8117414157133615890572) (lf 1663171) (lf 1099011914909499570) (lf 15435874339)) (node (lf 15637749927) (lf 16174948557) (lf 3514795) (lf 827470))) (node (node (lf 40133852274697) (lf 102816619585683) (lf 14765719712) (lf 3441009)) (node (lf 47830433718291) (lf 1414163272303001642) (lf 62129722466349) (lf 10469228572)) (node (lf 1319069) (lf 56630687948871) (lf 139104664576181) (lf 11677769774)) (node (lf 129205167038635) (lf 7852466261) (lf 3326245) (lf 15436914790))) (node (node (lf 112710479093899) (lf 12416622771) (lf 1876195) (lf 3375485)) (node (lf 84628054252200188107210760) (lf 68723570860077) (lf 1925351) (lf 136349911810076)) (node (lf 1417385) (lf 14564270217) (lf 136905641107641) (lf 128655075131446)) (node (lf 15906218155) (lf 12617996332616565440534) (lf 3522871) (lf 133056611369066))) (node (node (lf 5301985287) (lf 101717107957927) (lf 62129454243913) (lf 95667175669776)) (node (lf 12550643867) (lf 9298010295745849426076) (lf 1085497268139327664) (lf 16241279006)) (node (lf 100616656707719) (lf 14027432139) (lf 139104597410012) (lf 138550948364346)) (node (lf 1450033) (lf 14832787611) (lf 3293509) (lf 1450033)))) (node (node (node (lf 1335443) (lf 63225610018867) (lf 16980353229) (lf 3309923)) (node (lf 12013756563) (lf 12416639145) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 2080595991) (lf 1646787) (lf 66528306159701) (lf 16107044899)) (node (lf 12416524425) (lf 16174948497) (lf 3490073) (lf 16107044942))) (node (node (lf 900812294115631238) (lf 6863008549520194945170) (lf 1859683) (lf 3424627)) (node (lf 47832447000599) (lf 103916399648939) (lf 139104127639725) (lf 100066027552796)) (node (lf 1319057) (lf 109964519030918) (lf 9298276040563618513108) (lf 131953073193006)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 3309867) (lf 16108003440))) (node (node (lf 918828892453707914) (lf 12416622741) (lf 1892455) (lf 3359103)) (node (lf 7969822190145161576596) (lf 11658617006051033448476) (lf 1974385) (lf 11677319198)) (node (lf 1876141) (lf 12175328511995280900106) (lf 136905573990584) (lf 138550679928886)) (node (lf 12684992653) (lf 66526426882073) (lf 3391803) (lf 136355548954736))) (node (node (lf 114910844559501) (lf 101167352135846) (lf 66528037642313) (lf 13087408144)) (node (lf 1286173) (lf 12416589985) (lf 63228563054643) (lf 11678277678)) (node (lf 127005875298439) (lf 15906513101) (lf 25636634718) (lf 1876163)) (node (lf 62125695672337) (lf 14765670554) (lf 3162443) (lf 62125695672337)))) (node (node (node (lf 319495) (lf 63225610002451) (lf 6376054815) (lf 3457383)) (node (lf 10182981059645284720658) (lf 136901614297257) (lf 15772442795) (lf 10201251864)) (node (lf 18144022470673) (lf 1745097) (lf 68727597867061) (lf 16912449571)) (node (lf 32438747504683) (lf 63227757748243) (lf 3473695) (lf 827478))) (node (node (lf 614411) (lf 1482805) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 30238650327047) (lf 846779546229620890) (lf 132507057627309) (lf 10469621788)) (node (lf 811043) (lf 5973352521) (lf 9298276040562678857908) (lf 102266795671606)) (node (lf 1417261) (lf 14564368533) (lf 3162419) (lf 16912449637))) (node (node (lf 3154370577) (lf 9002857885867424759956) (lf 1612345848116068390) (lf 3473791)) (node (lf 17044376608787) (lf 16980091067) (lf 13577380161132188794928) (lf 1597470)) (node (lf 30239724216359) (lf 15772246155) (lf 14020102025498824900700) (lf 12482953274)) (node (lf 3288719399) (lf 14564368537) (lf 3522875) (lf 138555109113976))) (node (node (lf 936845489248239752) (lf 1515577) (lf 136904835915977) (lf 126453501706256)) (node (lf 121506840682651) (lf 12617908384) (lf 1666395090623021106) (lf 12483584058)) (node (lf 1384489) (lf 5436465223) (lf 3162371) (lf 15705071722)) (node (lf 11879702673) (lf 1810525) (lf 3490127) (lf 11879702673))))) (node (node (node (node (lf 1138823) (lf 11879653521) (lf 1810637) (lf 3424599)) (node (lf 5570224147) (lf 66524279136281) (lf 136904835670185) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 680003) (lf 134156727894194) (lf 704547)) (node (lf 7046897705) (lf 62127843434513) (lf 3350935) (lf 16644595832))) (node (node (lf 13355901063) (lf 102816619602099) (lf 14564335777) (lf 3285391)) (node (lf 954862087519248530) (lf 16711622809) (lf 68726792478765) (lf 133051108442136)) (node (lf 10805813401) (lf 1026937276964864194) (lf 136905641320661) (lf 13087653934)) (node (lf 90067113590792198824411146) (lf 1089987672217763986) (lf 3227941) (lf 16241279062))) (node (node (lf 13624369291) (lf 7852204085) (lf 860261) (lf 3539321)) (node (lf 100065759912070) (lf 1548349) (lf 1974507) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 13872528070710125068344) (lf 12214640694)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3424567) (lf 136354877866086))) (node (node (lf 5301985291) (lf 1396146674501828630) (lf 1044962122311188646) (lf 9663922192)) (node (lf 32437673615371) (lf 12684992669) (lf 132507057856721) (lf 15435874334)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 139104664527037) (lf 131953878499386)) (node (lf 11879702695) (lf 136903761928345) (lf 3195205) (lf 11879702695)))) (node (node (node (lf 1204363) (lf 8855234388183685070992) (lf 16980353229) (lf 3318163)) (node (lf 10403111059) (lf 11511308765289616048152) (lf 1630362445917470794) (lf 10939990040)) (node (lf 2214846491) (lf 1728707) (lf 133605831098546) (lf 15436374118)) (node (lf 12416589993) (lf 14027432081) (lf 3547567) (lf 1876046))) (node (node (lf 92918464454791) (lf 133603213631667) (lf 14765654176) (lf 3457393)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 139104396091627) (lf 10469269532)) (node (lf 10805780625) (lf 47834057990151) (lf 139104933028053) (lf 15369355310)) (node (lf 102816082649227) (lf 7852499029) (lf 3227943) (lf 15704342629))) (node (node (lf 95118293082253) (lf 12685058227) (lf 1908965) (lf 3391869)) (node (lf 119309428007061) (lf 68723570860061) (lf 1925295) (lf 138548935098396)) (node (lf 1482921) (lf 15638012041) (lf 136904835801273) (lf 131953610063926)) (node (lf 12685025453) (lf 1777753) (lf 3211577) (lf 136355146301546))) (node (node (lf 5301985311) (lf 101717107957911) (lf 62129454243881) (lf 100065222246416)) (node (lf 12550627475) (lf 12685090993) (lf 1990771) (lf 16643981342)) (node (lf 127005875314855) (lf 14832738507) (lf 139104597409980) (lf 1597518)) (node (lf 62125695688749) (lf 14161633435) (lf 3342661) (lf 62125695688749)))) (node (node (node (lf 1597587) (lf 63225878454323) (lf 14832738461) (lf 3342691)) (node (lf 14161240211) (lf 12416639129) (lf 15906726115) (lf 10201096216)) (node (lf 10551960966121102983190) (lf 1679555) (lf 66528306159669) (lf 16107462768)) (node (lf 15637881001) (lf 1080978823225868432) (lf 3375389) (lf 16241279054))) (node (node (lf 900812294652502150) (lf 8929061901273753084066) (lf 63229100089443) (lf 3277173)) (node (lf 30238650327059) (lf 103916399648923) (lf 130307900154029) (lf 102265050841116)) (node (lf 319523) (lf 1646665) (lf 9298276040563618513076) (lf 133052584837166)) (node (lf 8633913991695816810658) (lf 16443416787) (lf 3440943) (lf 16242221170))) (node (node (lf 2080514059) (lf 16443187381) (lf 57731273482279) (lf 3383707)) (node (lf 7969822190145161576584) (lf 12685107381) (lf 62129722695729) (lf 12214255646)) (node (lf 1876149) (lf 15772262603) (lf 136904768684216) (lf 12482797626)) (node (lf 15906349229) (lf 66526426865689) (lf 3440955) (lf 138554572243056))) (node (node (lf 114910844559497) (lf 101167352135830) (lf 66528037642281) (lf 9664315408)) (node (lf 51131384569883) (lf 103366442483872) (lf 1666395641519816786) (lf 12214255651)) (node (lf 8486322024707362447522) (lf 14027432077) (lf 8658067577) (lf 15435874371)) (node (lf 62125695639569) (lf 14765605018) (lf 3244363) (lf 62125695639569)))) (node (node (node (lf 581639) (lf 63225878437907) (lf 6375989279) (lf 3178857)) (node (lf 86321931657363) (lf 12416622745) (lf 1062978719843958954) (lf 15369175064)) (node (lf 18144022437905) (lf 1876169) (lf 112434528969722038816768052) (lf 16912769148)) (node (lf 58827026571307) (lf 12470512450370236071954) (lf 3490079) (lf 1876054))) (node (node (lf 5033517067) (lf 3825639475) (lf 133606435250403) (lf 3375481)) (node (lf 47832447049751) (lf 103366643826858) (lf 139104127393965) (lf 10469687324)) (node (lf 1368227) (lf 14027399367) (lf 2039929) (lf 12214362166)) (node (lf 3288703019) (lf 16443482325) (lf 3309875) (lf 16913309820))) (node (node (lf 5301854225) (lf 1499191) (lf 1612345298024710182) (lf 3506559)) (node (lf 17044376608779) (lf 139100906021045) (lf 13577380161131920359472) (lf 639006)) (node (lf 56628540153895) (lf 1053954476615417994) (lf 14020102025498824900668) (lf 12483076154)) (node (lf 3154468903) (lf 136903762026649) (lf 3326269) (lf 3154468903))) (node (node (lf 936845490254913676) (lf 31339772813337) (lf 136904835915945) (lf 128652524994576)) (node (lf 121506572230797) (lf 12349472928) (lf 134706483716275) (lf 1335363)) (node (lf 3825541159) (lf 5302214727) (lf 3187075) (lf 16107044931)) (node (lf 16174686383) (lf 68725718556701) (lf 3277139) (lf 16174686383))))) (node (node (node (node (lf 1204359) (lf 16174686377) (lf 2072797) (lf 3490135)) (node (lf 3422773267) (lf 66524279119897) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 811075) (lf 134156727763122) (lf 1335382)) (node (lf 11879653543) (lf 62127843418129) (lf 3449251) (lf 16913031292))) (node (node (lf 891803995751907463) (lf 133602945179827) (lf 14765719760) (lf 3375473)) (node (lf 1237015) (lf 9150418326558640242840) (lf 68727060930637) (lf 136349643374616)) (node (lf 10805813393) (lf 1630279) (lf 136905641320629) (lf 11677581358)) (node (lf 102816082665643) (lf 1744981) (lf 3260709) (lf 16643981398))) (node (node (lf 13624500363) (lf 7852236853) (lf 893029) (lf 3187075)) (node (lf 1253401) (lf 68723570860085) (lf 1974503) (lf 131951865233436)) (node (lf 1384611) (lf 14027399305) (lf 13872528070709319761976) (lf 15369420854)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 3473719) (lf 138553901154406))) (node (node (lf 3154370567) (lf 1396146674501730326) (lf 1908841) (lf 9663963152)) (node (lf 10537361555) (lf 16980091053) (lf 132507057660081) (lf 15704342558)) (node (lf 100617059377319) (lf 7315529805) (lf 139104664395965) (lf 133053390143546)) (node (lf 11745452199) (lf 1117012018828214424) (lf 3227973) (lf 11745452199)))) (node (node (node (lf 1335435) (lf 1466419) (lf 16980353237) (lf 3514795)) (node (lf 12013723795) (lf 12416639157) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 52229017165851) (lf 1859779) (lf 2007157) (lf 15704342563)) (node (lf 11879653513) (lf 16174948553) (lf 3383707) (lf 15435874382))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 14497218720) (lf 3482023)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 132507057873101) (lf 10940022812)) (node (lf 10805780625) (lf 98530627489893313900199942) (lf 139104933028021) (lf 126455514972206)) (node (lf 129205167055019) (lf 6241820693) (lf 3326247) (lf 15705350250))) (node (node (lf 112710479126669) (lf 16443154611) (lf 1941733) (lf 3416479)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 1892527) (lf 286750)) (node (lf 1876137) (lf 1663051) (lf 136905574121688) (lf 133053121708086)) (node (lf 11879686285) (lf 66526426882133) (lf 3309881) (lf 138554169589866))) (node (node (lf 5436219409) (lf 100617327796375) (lf 66527500755017) (lf 102264245534736)) (node (lf 12550627467) (lf 12685090977) (lf 64329148555315) (lf 16912449566)) (node (lf 100617059360903) (lf 15906480331) (lf 139104597278908) (lf 704579)) (node (lf 62125695688745) (lf 14765670602) (lf 3211591) (lf 62125695688745)))) (node (node (node (lf 873787397950750854) (lf 32439284424723) (lf 16980353181) (lf 3359079)) (node (lf 14161436819) (lf 16711622839) (lf 15906726091) (lf 13087473688)) (node (lf 1318945) (lf 1745091) (lf 68727329415221) (lf 16241680498)) (node (lf 15637749897) (lf 1728595) (lf 3408159) (lf 16643981390))) (node (node (lf 221195) (lf 8929043885775664726162) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 47830836371475) (lf 103916399583387) (lf 139104396091597) (lf 10469531676)) (node (lf 352291) (lf 5973286983) (lf 9150688575524852891828) (lf 136351119769646)) (node (lf 8633859947400709554314) (lf 14832836821) (lf 3457327) (lf 16643981413))) (node (node (lf 2080514055) (lf 12685058197) (lf 1612345848116297798) (lf 3408255)) (node (lf 7969822190145161560200) (lf 12685107373) (lf 13577380161132188991568) (lf 12482723870)) (node (lf 1026919682631073954) (lf 13758980235) (lf 1121530463204868280) (lf 13087752250)) (node (lf 15906218125) (lf 66526426767385) (lf 3473723) (lf 136355683172466))) (node (node (lf 792721505079361672) (lf 101167352037526) (lf 108807751488355205353373736) (lf 9664380944)) (node (lf 85835946946058649289785356) (lf 12617973936) (lf 1666395641519816754) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 8658067569) (lf 15436636262)) (node (lf 11879702701) (lf 120960373571738) (lf 3342667) (lf 11879702701)))) (node (node (node (lf 10134560903) (lf 92484965266054652776169490) (lf 14832836817) (lf 3359083)) (node (lf 99516339658901) (lf 16711622837) (lf 1941613) (lf 126454038577176)) (node (lf 18143888220177) (lf 1745101) (lf 112434676543674628493180980) (lf 100067235512366)) (node (lf 32438747488267) (lf 16309199059) (lf 3522847) (lf 15435874390))) (node (node (lf 10403029131) (lf 4094074931) (lf 8634112179769926238370) (lf 3408249)) (node (lf 100615582834823) (lf 103366643826842) (lf 9298240007368016167116) (lf 10469810204)) (node (lf 1400995) (lf 14564270279) (lf 66528306077753) (lf 13087719478)) (node (lf 4094009387) (lf 14832803989) (lf 3522869) (lf 128658296356966))) (node (node (lf 5301985297) (lf 31339772796951) (lf 128108608643239) (lf 3539327)) (node (lf 32437673631771) (lf 139100906021037) (lf 16175145169) (lf 704542)) (node (lf 30239724199943) (lf 1679437) (lf 14020102025498824769596) (lf 15369453626)) (node (lf 1360113478899417126) (lf 16711885001) (lf 3350935) (lf 1360113478899417126))) (node (node (lf 936845490254913672) (lf 66524279136309) (lf 136905372803273) (lf 131951059927056)) (node (lf 121506572181645) (lf 1597507) (lf 134706483585203) (lf 1597603)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 3195139) (lf 16107724912)) (node (lf 11879686289) (lf 68725718491165) (lf 3293523) (lf 11879686289))))) (node (node (node (node (lf 1335431) (lf 132503030800529) (lf 1810589) (lf 3539287)) (node (lf 10134659219) (lf 66524279021593) (lf 1925227) (lf 10200793112)) (node (lf 8117414157133615939724) (lf 1630403) (lf 1099011914909499570) (lf 1876131)) (node (lf 12416524455) (lf 62127843385361) (lf 3482023) (lf 704590))) (node (node (lf 22541666230281) (lf 133603213615283) (lf 120960776274080) (lf 3408241)) (node (lf 17044108140563) (lf 1531963) (lf 68727060930605) (lf 138548666662936)) (node (lf 10805813393) (lf 47834058006599) (lf 139104664576213) (lf 11677646894)) (node (lf 102815948431499) (lf 7852433491) (lf 3309861) (lf 16912449622))) (node (node (lf 909820593553113227) (lf 93091568025198314593337364) (lf 958565) (lf 3219847)) (node (lf 84628054252200188107210772) (lf 33539064438813) (lf 1974447) (lf 133051376877596)) (node (lf 1482915) (lf 15638143177) (lf 136905641238713) (lf 126456051843126)) (node (lf 12684992683) (lf 12617996333166656798742) (lf 3506487) (lf 131957099724906))) (node (node (lf 5301854215) (lf 1396146124410372118) (lf 66528037642343) (lf 10939924496)) (node (lf 10537361547) (lf 16980091037) (lf 132506789224625) (lf 16107044894)) (node (lf 96218610196615) (lf 7315628109) (lf 139104127525053) (lf 136351925076026)) (node (lf 96768768688294) (lf 14832787659) (lf 3260741) (lf 96768768688294)))) (node (node (node (lf 1597579) (lf 32439284441139) (lf 14832803997) (lf 3228003)) (node (lf 14161207443) (lf 136901614297269) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 2214846487) (lf 11953940565911115726914) (lf 68727597867123) (lf 15704809578)) (node (lf 15637815465) (lf 14027399313) (lf 3178773) (lf 15704342606))) (node (node (lf 110512261177481) (lf 133603213598867) (lf 120960776274080) (lf 3391859)) (node (lf 47830836387863) (lf 1414162721943142426) (lf 139104127639757) (lf 95667980976156)) (node (lf 1319065) (lf 126457260597442) (lf 139104664330421) (lf 128654538260526)) (node (lf 129205167022219) (lf 14564368595) (lf 3162411) (lf 16107044965))) (node (node (lf 918828891648401546) (lf 12685090997) (lf 2007269) (lf 3441021)) (node (lf 7969714099905612644488) (lf 68723570745373) (lf 131957100691630) (lf 1335326)) (node (lf 1482925) (lf 58829174317131) (lf 136905574121656) (lf 136351656640566)) (node (lf 15906250925) (lf 66526426882121) (lf 3359035) (lf 133057014022256))) (node (node (lf 114908697043081) (lf 828762948696850582) (lf 66527500754985) (lf 9664225296)) (node (lf 837755303000948874) (lf 12685025441) (lf 64329148424243) (lf 11677319203)) (node (lf 127005875364007) (lf 14832771277) (lf 139104060407996) (lf 1597526)) (node (lf 62125695688721) (lf 120960373571738) (lf 3342663) (lf 62125695688721)))) (node (node (node (lf 188423) (lf 63225878470707) (lf 6376054863) (lf 3424615)) (node (lf 29139004497941) (lf 101717107875993) (lf 15906726059) (lf 10201186328)) (node (lf 18144022470681) (lf 1679561) (lf 68727597867093) (lf 16644333688)) (node (lf 1400875) (lf 63227757764691) (lf 3440927) (lf 16912449614))) (node (node (lf 352267) (lf 8929061900174174208146) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 47832446984211) (lf 102816351084699) (lf 139104396091565) (lf 13087506460)) (node (lf 417827) (lf 7047028807) (lf 9298262528114529304756) (lf 138550143057966)) (node (lf 8633913990596238000266) (lf 16443449557) (lf 3522863) (lf 16644874360))) (node (node (lf 3154255879) (lf 16443220149) (lf 1612345848116297766) (lf 3441023)) (node (lf 1269787) (lf 12685107357) (lf 13577380161132188991536) (lf 548894)) (node (lf 1368103) (lf 129206375243915) (lf 2072701) (lf 12482887738)) (node (lf 1433647) (lf 16711885013) (lf 3506491) (lf 138554706460786))) (node (node (lf 936836693155217544) (lf 100617260679318) (lf 136905372803303) (lf 15369109520)) (node (lf 85837127663781805736280076) (lf 12617973920) (lf 1666395641519685682) (lf 12482723875)) (node (lf 8486322021408760414342) (lf 14832738445) (lf 8658034801) (lf 15704342595)) (node (lf 11879702697) (lf 14094516378) (lf 3457359) (lf 11879702697)))) (node (node (node (lf 11208302727) (lf 92487031301390908245950482) (lf 14832836769) (lf 3391851)) (node (lf 117108525703317) (lf 12416524441) (lf 68727060930667) (lf 128653061865496)) (node (lf 88521223381137) (lf 1876173) (lf 112434676557187076642734132) (lf 102266258800686)) (node (lf 58827831894059) (lf 14295916691) (lf 3178789) (lf 15704342614))) (node (node (lf 11476770955) (lf 7852171315) (lf 8929260084949279064226) (lf 3424633)) (node (lf 83573018345606) (lf 103366643761306) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 1466531) (lf 13490512009) (lf 13872528070710125199448) (lf 12214452278)) (node (lf 3020251149) (lf 48934106587207) (lf 3359031) (lf 131956831289446))) (node (node (lf 3154370571) (lf 31339772698647) (lf 15638257831) (lf 83572547584016)) (node (lf 32437539397651) (lf 12685058205) (lf 16175145137) (lf 827422)) (node (lf 56628540203047) (lf 5436448843) (lf 14020102025498287898684) (lf 126456320278586)) (node (lf 97318524510375) (lf 14564270233) (lf 3547567) (lf 97318524510375))) (node (node (lf 7674638256168252833928) (lf 31339772715033) (lf 136905372803241) (lf 133050571571216)) (node (lf 121508719730837) (lf 581699) (lf 133605898215603) (lf 639011)) (node (lf 3825606697) (lf 1712209) (lf 3293443) (lf 16241942642)) (node (lf 16174686381) (lf 1567303803253391388) (lf 3342675) (lf 16174686381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e17f830508a9 0x1f76099813908ad 0x19e23efc3410645 0x194c30a47e180b2) (w 0x16ce32085b28c2b 0x18a23f1c6410c7d 0x136c314c63f0c82 0x1f96233853e8c7f)) (q (w 0x16362c686510ae1 0x19423f3c6530c75 0x185431d47e98ca6 0x173e32985ce8c2b) (w 0x50c2f4860b0b4d 0x161c30c47eb861e 0x1b8a3f7c45b0fdb 0x1fa431d47f18fc2))) (q (q (w 0x1f943f9c5710fd3 0x1f9e3f385be8feb 0x18923fbc3690fbd 0x136c32887f98ca6) (w 0x162c2ce46518ae2 0x1ff60af81dc8ff7 0x19723ffc65b0ae1 0x1674400c5710b16)) (q (w 0x4fc11780148b3b 0x167c32285b89007 0x14e210fc143043e 0xb142ad45b984a6) (w 0x135a402c5730a32 0x135a403c1ed08e6 0x127c23385450c52 0x92411848098ae6)))) (q (q (q (w 0x10ac1d787f69017 0x20361f983f10852 0xc3c30486390bc9 0xa6c0aa43ff87fe) (w 0x17de31685f68bcb 0x1edc15183e10aa9 0xbea304c44b089e 0xe34216480f840a)) (q (w 0x17e630685f89023 0x17422c2c5850b85 0x204e2ca85d18c9a 0x205638d87850029) (w 0x1be63aa86f90029 0xbdc17d81cb05d1 0x20662c185ea902f 0x172232bc6570ae1))) (q (q (w 0x103419148019002 0x73c17c481b8822 0x179240ec2e50ade 0x161c2da45e5853e) (w 0x1b6c20c87868b6b 0x3c00980ee903f 0x106c20b86dc9043 0x1c1c00a441b903e)) (q (w 0xc2418583ec8e0f 0x16fe32985be903f 0xaaa3f3c7e704c9 0x16242e34823841a) (w 0x209e2cd8265104b 0x20a6226844f0ad1 0x101421583ed0fee 0x180e32086029057))))) (q (q (q (q (w 0x18ec300c6530c01 0x16142cb4653878e 0x166c4128266905b 0x162c303482f842e) (w 0x1cf437a80148c0f 0x16de2c585b68deb 0xb94418c1f505f1 0x20d6326864a9067)) (q (w 0x5522c4c5890b35 0x7dc0aa459b8312 0x1e6c382872705a6 0x179241bc1cb0eb2) (w 0xb5416c87bb0e36 0x20ee0fa81549073 0x20f63dd871b0e6e 0x1cda41fc8291019))) (q (q (w 0x55241ec83d03ee 0xc3a382c79b0e0a 0x4fc15d48418bc2 0x113c2b54843827a) (w 0x210c2f28845889a 0x1eec38d81548bcb 0xa6c14f85e50e37 0x50c2c185a89087)) (q (w 0x16a629085508b07 0x166a41dc1f71075 0x15442a9844f0a4a 0x113c281459b8276) (w 0xaf2424c449108f 0x10415d484b85b2 0x213e0fd82f4909b 0xaac428c5d10b81)))) (q (q (q (w 0x1484281485384ce 0x215e2b986ec90ab 0xf1a42cc5210a99 0x170a303c5c90c0e) (w 0x63c0aa45b38b66 0x72c2a8855304ae 0x216e0ff82f88b87 0x15d4350485d85ca)) (q (w 0x4fc138485f8d4e 0x18242e188618276 0xbdc17d853b07c2 0x28a2e1c293025e) (w 0x28e12a83bd01fe 0x3fe36884190e4d 0x20ec0f1824b04e1 0x21c051460990c2))) (q (q (w 0x20ee2338458810f 0x1bc637887230029 0x1c063b587010029 0x1ba4430c4330dc9) (w 0x1124227850090c7 0x5d609d817490cb 0x1d7c37180dd0d81 0x21a6306865a90cf)) (q (w 0x21ae16982230575 0x21b6225844f0a9d 0x136c437c5870c55 0xb2c0cf82ac90e3) (w 0x5240a782a490e7 0x18c6320863090eb 0x187624687f90c39 0xba20b9c18702e5)))))) (q (q (q (q (q (w 0x93c15e47f9849e 0x20d431e48778492 0x21e632285788c7b 0x21ee0a180010b3e) (w 0x150a0cdc19b0342 0x143c37541a18a22 0x18be326862e8a23 0x1bb243ec3490061)) (q (w 0x15e400045118a22 0x20d431345798af6 0x81417482f48af7 0x21fe14186868c4f) (w 0x15722c5c58b0bb1 0x57c22d45d98a1e 0x504224843e9103 0x173e2e78648887f))) (q (q (w 0x15122c3c5870b89 0x206c1f6488388ce 0x221e1db8534910b 0x1882444c3e9057d) (w 0x161c30c46218c5a 0x222e10b82aa8b0f 0xbd230fc64d0c3d 0x139425f488d8522)) (q (w 0x223e2c582a889cb 0xfda448c3bb0add 0x17c2449c3090616 0x143c3cb45f18c8a) (w 0x225e0f484d8912b 0x136244cc49f0abd 0x190430b489b893e 0x190620183228c2f)))) (q (q (q (w 0x150244ec40307d9 0x1f9e14184670fce 0xc8a44fc3b70645 0x94c29b48a187ba) (w 0x1902451c54d0aa6 0xf442a148a58802 0x161e2c38264914f 0x15342a881930909)) (q (w 0x22ae0c785529153 0x5d2456c45309ad 0x9dc457c273030e 0x1a5434580149163) (w 0xbec12782f88d17 0x52c0a7820b1167 0x443c85e0916b 0x132c21e45e1861e))) (q (q (w 0x85443d4879899a 0x95c29c48b7841e 0x21e428148b98aca 0x5245ac8b50496) (w 0x62c1524145828a 0xc8a45dc2f905ee 0x8ac13b48bd871a 0x10b41b78428917f)) (q (w 0xc5c18e83e51183 0xedc25f85689187 0x1fdc21448c58646 0x8ac16048c78856) (w 0x232e14882f69193 0xbda466c2d5057d 0x10a2467c2fb0396 0x15a2468c42b0682))))) (q (q (q (q (w 0xebc1f648d3876e 0x10f6224843c91ab 0xbe0a6802f0645 0xfca198c33d0661) (w 0x140219ec40b06a6 0x10142b648d78776 0x15340c9855091b3 0x1c7402c866a91b7)) (q (w 0xdbc1bb807891bb 0xfdc1b583f091bf 0x24415980ee91c3 0x1064057811291c7) (w 0x239e115850a91cb 0x23a6098838b0855 0x1fa62b887e90a85 0x10ec28048eb8a1e))) (q (q (w 0x239440982ac91db 0x10c1ad48ef81ba 0x14d2478c3f107da 0x1302479c24d09fa) (w 0x127c24544c186ea 0x196632c857091eb 0x186630c862d8c5a 0x23de1ef83d90645)) (q (w 0x22f2450c3d71141 0x95c15d48bd8712 0x37408948f9849a 0x197c08c868491f7) (w 0x2006400826291fb 0x98c412c8250c09 0x240602d866891ff 0x98a481c59d0225)))) (q (q (q (w 0x2416089882d905a 0x1934483c6550ae1 0x21a430249098c96 0x242e1e388698ae2) (w 0x9d2486c9090ab1 0x195214bc169052e 0xc3a325c64b0c9a 0x2ec48545eb8bd6)) (q (w 0x119c30c84548c9b 0xdfc21246198e62 0x242e271854c8cab 0x1812487c4930a01) (w 0x192c2af49118c1a 0x4b41c9464b8ae2 0x244e26184250852 0x1b4248ac12d0859))) (q (q (w 0x197248bc66900b6 0x15c415789198b16 0x17262ef85c8855f 0x246e05882831001) (w 0x245a48ec2cb0d5d 0xca4392491f8722 0xfb41dd890e9243 0x9e417d490f892a)) (q (w 0x249609782f69247 0x99a493c20505e9 0xa642a949298b92 0x18ae316862a9257) (w 0x840ba462d89aa 0xfb2496c27104e6 0xc8c497c37506da 0x243e3958723121e))))))) (q (q (q (q (q (q (w 0x44a498c3b31151 0xdc421249338176 0x15d42b8493586ea 0xf0c302860d0cb6) (w 0xdc439b84250796 0x1c9c1ca84af06ea 0x2284498460581fe 0x2484302465b8646)) (q (w 0x239436846058e4e 0x1cc4302865a9243 0x1cb43958723121e 0xec448584248c0b) (w 0x12b419188a10766 0x243c391872b0c0a 0x18163f98544895b 0x196e212812f07c9))) (q (q (w 0xdd418e87f38856 0xc8a256c4ad06e2 0x1c8c39584ad073a 0x119c22a44ad921e) (w 0x243e09686689217 0xf0a498c29104e1 0x894281486990d2 0x132425649378a4a)) (q (w 0x24e61d9854c895b 0x15a249dc29504e9 0x1cdc40d893d8a42 0x24fe391872b0aea) (w 0x121244ec3531139 0x250e2a989418312 0x2516212838b122d 0x1cac391889d0645)))) (q (q (q (w 0xf1c057868c928f 0xc3a4a4c3cb07c2 0x93429c45e98bd2 0x16b24a5c5010a16) (w 0x11d22d6c30f1032 0x5f622a845b02fa 0x22a223ac9170e49 0x1c8c39588a10986)) (q (w 0x20664a38523063a 0x15c24a6c0ed07ed 0x2ec13149199232 0x25463fa8730929f) (w 0x1cb24a9c6190e59 0x194c29f495192a2 0xca423383d1015e 0x1c94398868d0da2))) (q (q (w 0x1a32329c4c31226 0x2544489c3d1025e 0xc74329872692ab 0x143439688190e6a) (w 0x3fc4a383bb076e 0x1c9c19486188ca7 0x140421887350e5a 0x194c40c87250986)) (q (w 0x102620485688c33 0xaaa30cc0ff0c31 0x243c21346539232 0x1022213c37f0706) (w 0x243e2b987370a4e 0x18624a9c32912a5 0x12b44a38735121e 0xb0c17a46199032))))) (q (q (q (q (w 0x10ac1da842c9033 0x251e16b82bc921f 0x18624abc81b0ad1 0x9cc38e46198992) (w 0x256e201894492b3 0xca44ad83cb10d1 0xe7439380ff0646 0x18641ca87230e56)) (q (w 0x1cd2434c7250e5a 0x1cc4434893f0aee 0x1542256c4ad0986 0xc3421f4869852a) (w 0x10f60a0843c887f 0x14c211bc13f046d 0x113c29a4531889e 0x14de22785368a6b))) (q (q (w 0x8d2197c307065d 0x4f40d84235827e 0x6ce09e81b28363 0x6d20dbc13d036d) (w 0xc2c1d141b5827a 0x5de09d81768747 0x8ca299c44f0a65 0x4fc1184233827e)) (q (w 0x16e622785b88463 0x12fa29cc44f0a71 0xc241ad44bf889a 0x1fde18487f686b7) (w 0x12f2242c44b0909 0x4fc40544bd889a 0x5ce09d81729017 0x21e2443c44f110d)))) (q (q (q (w 0xc1c19848798282 0xcc622788f2860f 0x1f9245cc3bb1171 0x111c28e47e58aee) (w 0xc0618083508a3b 0x146a1a8c4470a3d 0x4dc110451b888e 0x87609b821c8443)) (q (w 0xe6a0b0c13302c1 0x4d40d1439b8606 0x58e09981628347 0x10da196c2ff0659) (w 0x4e421a44378272 0x10e609c8438886b 0xa5a272c44d09c9 0x15dc4034297817a))) (q (q (w 0x201e41c88428a3f 0x87a41cc309118d 0x4d40cd421f826e 0x210e20c89488337) (w 0x20a3c1471169 0x1604000457f8afe 0x62be80008b03 0x50a2bec59f0285)) (q (w 0x168c0a1459f8b42 0x168e2d281428b43 0x91a0a1c5a70285 0x178c18742478b7a) (w 0xc3e2f3830e8b4b 0x16422b8c65d0ae1 0x177c12345918c1a 0x169e32285ae848f)))))) (q (q (q (q (q (w 0x167a000c6470001 0x191c2d2459f8c8e 0x16be31c860e8b4b 0x16822d5c6390b55) (w 0x188c2d145a18c72 0xc3e311830e8b47 0x15fa2dec60b0bf9 0x182c2f4457f8c16)) (q (w 0x176e2ee85da8bbf 0x522c0c5dd0b01 0x50400a413b8276 0x4f609e80148283) (w 0x5209fc13f0029 0x1b3c00a45dd8df6 0x179e38580148bc7 0x522f4c7150029))) (q (q (w 0x1ab400a45fd8e26 0x183638b80148c17 0x52307c70f0029 0x1c0aa40158cce) (w 0x360068154800f 0x552008c01102a9 0xc1421b41558dfa 0x10d61828434886f)) (q (w 0x10da21cc3050871 0x110421a44378882 0x10e62208438886b 0x10f2311c7710e0d) (w 0x112443c4639861a 0xcc61d983308c8b 0x502323c44f1171 0xbf42ee4141861a)))) (q (q (q (w 0x5563b8815485fb 0x178a272c37109c9 0x1dd42f345dd8db2 0x179e3bf85e88bc7) (w 0x182a2f4c77d0bf9 0x1e0c30645fd8d6e 0x18363bc860e8c17 0x179200ac6710029)) (q (w 0x106449945e585b2 0x182617586088c1f 0x193232ec11711dd 0x95c0a3464d8832) (w 0xf3c1e685de828f 0x12b626484ac8ccf 0x23c2356c5d10555 0x1cac191839d0802))) (q (q (w 0x4fa256c4ad0e46 0x11d2367c00d000e 0x11bc3f546fb8262 0x24742ae446d88da) (w 0x1c1e02081b48dfb 0x1c2e002808f1161 0xb0415e81c70369 0x1c4e00580930e1f)) (q (w 0x11d2315c62b09b1 0x23a448b471591d2 0x21e609889168e2f 0x2482458c57f0b75) (w 0x1c5245ac7ff0b12 0x1652256c4ad0806 0xec446b46ad8d5a 0x140c1d9850a8e2b))))) (q (q (q (q (w 0x15b40e984be9173 0xbe2204c409118f 0x49c21548d785c6 0x157a477c4130716) (w 0x9e441a82f70586 0x1c740588801120e 0x156a38ec20d0456 0x1c378457b8af6)) (q (w 0x2402479c00d0022 0x127c32549018716 0x15ba325c72f0e62 0x9e440c491d85b2) (w 0x18ae24f862a9033 0xfc2490c3950789 0x24ce1e280d7072a 0xbe22cec59d11c9))) (q (q (w 0x157249fc1e90586 0x9e417b49499212 0x1cac200832292b7 0xa84479495d8e46) (w 0x248a4afc72b053a 0xb2c4a4492383d2 0x241610b89049293 0x1c924b0c49d09a9)) (q (w 0xe4a4b1c425123e 0x257421484250262 0x25944ae896292cb 0x143c264895092c7) (w 0xdc00d887a92a3 0x11cc10d82130376 0x136415582ad06fa 0x18942c585f909aa)))) (q (q (q (w 0x1c7c2c685710ffe 0x15a416182d9093a 0x1ca44a8873711b2 0x86e39886ef0e42) (w 0x86c43dc37f0855 0xd34391872511e2 0x86e1f880d707da 0x22d24b2c11b11c9)) (q (w 0x35c1e5821b022a 0x130c478421b87e2 0x86c4b3c723116b 0xf641db87270d1a) (w 0x1cac1918963075e 0x1ccc39a895d0e46 0x15724b1c0ff095a 0x12943f549698586))) (q (q (w 0x7a426d496b894e 0x25b613c853d05f6 0xbec17b81cb0415 0x18ec4b6854492df) (w 0x25b631d853f0c4a 0xbe24b8c2c305ed 0x10a24b9c1ff05aa 0xc8c4b183d712ba)) (q (w 0xe4a4bac7230e56 0x24e24bbc4250986 0x25dc1c988f109ba 0x15a24bbc3d7084a) (w 0x4c44bb48c7918e 0x1cac191896312ba 0x154a4aec9750e46 0x2543854975852a)))))))) (q (q (q (q (q (q (q (w 0x25de12b85348e17 0x25e606b820d0579 0x25de2b489770add 0x17ba479c72b11e5) (w 0xed4469497b8b02 0x5fc2a048d392ee 0x15624bec47309b6 0x82417c497f893e)) (q (w 0x260e29485029303 0x26162f580610b01 0xdf401c80170b01 0xf1c041839a930f) (w 0x261c2ff49898786 0xf0c1e380830736 0x1864199830e8bff 0xf0c4c483950bf6))) (q (q (w 0x17ee39987210e52 0x1cb230cc12505f1 0x9744ac49878992 0x9e405284f7041a) (w 0x256610482fa84bb 0xc061be80390601 0x1da12ec25d0789 0x143c4bf437786ee)) (q (w 0x3b41ac83f292ff 0x262e16c82be9313 0x8d24c6c2570a71 0x263e16082bf0496) (w 0x26461f980930745 0xc742018353113a 0x1cd44b38950913b 0x1294164855a9327)))) (q (q (q (w 0x184430986670b06 0x13cc27b84350426 0xdf44be8329077e 0xf2c1e8868d084e) (w 0x143c37787210e52 0x20d42fc886f1326 0x1ffc32c86310fc6 0x259c3988657120e)) (q (w 0x1cd439383ed069a 0x25243574213890e 0x1cd428783f9080e 0x1c8c43c880c877f) (w 0x109e1d180930e56 0x258c18c83bf0426 0x84e39b8733113a 0x21e41dfc8bd0855))) (q (q (w 0x13de3958723063a 0x258c4788319084d 0xfb227bc72309ee 0xda4072831d0746) (w 0x2344215880d12ba 0x156c16586af0252 0x1c8c27b8731093e 0x1cd4399850f0e56)) (q (w 0x13de3978907106a 0x13dc1fc84070df9 0x20d439a87330a1e 0x84e39b8213120e) (w 0x1c7a27bc89705f1 0x35c41142138426 0x234237ec3f10a0a 0xaa2411c4ad10f2))))) (q (q (q (q (w 0x140c22a820d0912 0x1cb421e832908de 0x145c2f58583098a 0x128c250850d0a32) (w 0x185c41a855f0aba 0x15c432b89070b16 0x1ca439184c30e5e 0x1c9c39a86ef0e42)) (q (w 0xb2c1fc84ad0666 0x84c41184070d5e 0x1cb2244c71f0e6e 0x10e4264889792a6) (w 0x129428b85df0c22 0x241c41a855f0aba 0x1224398864b090e 0xfe420386af0596))) (q (q (w 0x1cd439087291046 0x13ac38f87270e6e 0x84e10984ad0666 0x1cac391865b077d) (w 0x100c4ae8389063a 0x109c4b3448992ba 0x1fa2213c319062e 0x10b417b83cb04f2)) (q (w 0x157416188790cb7 0x1ccc287842707f2 0x1cdc244838d0e6a 0xf0a213c907106a) (w 0xca44a58489872a 0xf2c262872d087a 0xc64393872b0e46 0xe5448983c28e3f)))) (q (q (q (w 0x1cb421e83291296 0x180c38f842d098a 0x1cac39184c30cae 0xe3418c87270e6a) (w 0xe8a213c427095a 0xda41f683f301d6 0x257418e84030fe6 0x2544397443d8426)) (q (w 0x10b41fc83cb12fe 0x1c7e39b873111a2 0x1a3412e83950435 0x10941e583df11d6) (w 0x143c32b86310c06 0xf444a8421b862e 0x25fc397812f0d1a 0x1cc438f821b07f2))) (q (q (w 0x86e39b8907106a 0xe8c389c0950e25 0x23444aa84c911e2 0x1ccc28787270e46) (w 0x68238fc319062e 0x25ac333839704ba 0x70c16684a50286 0x101c2ae85590d5e)) (q (w 0xdfc4be871f07f2 0x1bbc39087290436 0x18c430187310e4e 0x241c41a86570fc6) (w 0x1ccc287865910de 0xc6429883330e6e 0x1cd42138213087a 0x70e1c789168343)))))) (q (q (q (q (q (w 0x208c0d0421b884a 0x20d44b4865a84bb 0x714383443d920e 0xaec17c8531857a) (w 0x192c24f82c30e3a 0x17fa32dc7310e5e 0x1cb419485fb0702 0x10f428b865b0992)) (q (w 0x10b41e583df0d1a 0x1cdc39a86ef0e42 0x195c30182130e4e 0x109c39887ff0bf2) (w 0xfe40d084ad09d6 0xb0c27b421384ba 0x1cc4397864b093e 0x199a21ec65910de))) (q (q (w 0x13544b6861106c2 0xca4233843906fa 0x121c264872d112e 0x1ca4109837f087a) (w 0x1c9c39b87350e42 0x21bc3ff85f90b1a 0x13ac21387310cb2 0x21e412e83f90342)) (q (w 0x34c04380d48343 0x6a415f408785ee 0x129426a40d385aa 0xd341f942138702) (w 0xdc418e897684bb 0x1014468842b12ba 0x26441f643618342 0xfca1b6c36d0703)))) (q (q (q (w 0x2c049842786b6 0xd8221ec8f10746 0x1014468436190f2 0x6841b084ad09ef) (w 0xd8611582708343 0x21020d0c8790341 0x21a2f8c3010be2 0xa5417a45fb8546)) (q (w 0x192e0e8807a8bff 0xf2232dc39507d9 0x6c205ac399016a 0xf6c19140418082) (w 0xa8c17d41b187c6 0xed41b787de87b7 0xc6423e88a286df 0x199e23c88a287c7))) (q (q (w 0x153a357c2a30aa5 0x15ba38ec52d051e 0x15b238fc4b105ba 0x126a16dc52d05b6) (w 0xcf4257856f056a 0x24411a433d86a6 0x1cc23efc2bb057e 0x1fce232847d09aa)) (q (w 0x208e18c83431145 0x1cac411890112b9 0x21060d086d1084a 0x225e1c181310cd1) (w 0x18403385810be9 0x1c9c19480b50602 0x11943988213112e 0x208c45183e3085a))))) (q (q (q (q (w 0x189439b86ef0e42 0x1ffc48885f90b1a 0x2574333872d0e66 0x68442084010806) (w 0x18636884870e56 0x19e2be85a70345 0x1cc444b849f0fe5 0x208c45183e3085a)) (q (w 0x163431287370e5e 0x2104200840312ba 0x186030872b0342 0x2d603084051289) (w 0x109405a81c312b9 0x13ca030c061080a 0x261205ac6570c62 0xcac19383970732))) (q (q (w 0x1b440578843078a 0xf2c37787210e52 0x24441f0868d06ba 0x1c8c39588a10ffe) (w 0x1ccc0d080610e4e 0x70e12b853680c3 0x84e18c831d12b9 0x13ce242814b0a6d)) (q (w 0x15b2011c023060d 0x2b4089430783a6 0x7360e681088b4f 0x1402333c22b0579) (w 0xca44c344898912 0x1b4625b856a8d1b 0xd0c3f9c8790859 0x68403084ad07ba)))) (q (q (q (w 0x210e16a82f49083 0x200244bc22b1259 0x5842c0823d016e 0x116c23580190b42) (w 0x16ac396843908aa 0x17cc2fa84c90b5e 0x1a341be83010072 0x129c24f872f0e4e)) (q (w 0x185c2ac855d094a 0x1ffc32b86490bf2 0x1bbc39087290b1a 0x1534286873709d6) (w 0xf74420855304f2 0x5860d08061095a 0xe0c33481310859 0x12b41ee816106fe))) (q (q (w 0x13a20b0c1a100c2 0x156424e830185e2 0x1434408858d0c92 0x22f423e854d0aa6) (w 0x1cac39181610e62 0x18425683dd0426 0x86a0b0c7370342 0x12b41ee816107f2)) (q (w 0x10920b0c1a100c2 0x14842a68343080a 0x68403084ad07ba 0x63c242406182c2) (w 0x686258856a82c3 0x115a109c5a50bd9 0xbda10dc46f02b6 0x18d428d4455852a))))))) (q (q (q (q (q (q (w 0x294490446b8bbe 0x9141d4846a8a37 0x8c2122c55f0ab2 0x8bc16043a98496) (w 0x168618e84be88d7 0x169645084030701 0x1c922d5c20d04e1 0x14b42a8406180c2)) (q (w 0x17ce296856c8b5f 0x257c479852d0a9d 0x206a2fac1ff040a 0x18d6216842b07ba) (w 0x19a62ba891f0e61 0x23c2346c58b0559 0x12ac19186ef875e 0x100c38b4721896a))) (q (q (w 0x1c8c2b987351142 0x21e421547178e56 0x1c9438b8737080a 0x1c84469472980c2) (w 0x10143958723095a 0xf5c1b483808e43 0x15dc398472d9142 0x12b439687350e42)) (q (w 0x1cdc20287290682 0x1cac39187250e2e 0x1c943f9871780c2 0x18433487368e43) (w 0x154a030c7210e4a 0x1bec21446698542 0x18638b8061080a 0x70a38bc1cf0ad5)))) (q (q (q (w 0x1c862a882f70776 0x153c391c3b70a6d 0x1ca612b854e8e4b 0x25aa395c2cf0fd5) (w 0x4ea396c5190a2e 0xafa397c021011e 0x6b416047358356 0x1fce165855e8e6f)) (q (w 0x2106238847312d5 0x87a43cc06b0e7d 0x103c1914901810a 0x92c16049138826) (w 0x16c3354917857e 0x4400686f4923f 0x3a415f46f58e8a 0x1bd600386f49243))) (q (q (w 0x25161db83af0a01 0x15b24a4c05b0e7d 0xed432049518496 0x190611382ba876b) (w 0xbda37ac7450de9 0x235a4a9c2df0536 0x8bc15e495583fa 0x257e16f82f692bb)) (q (w 0x258e17182df0de9 0x18562a2861508b1 0x40c08281d1009d 0x228c27988a892cf) (w 0x228e13682c089e7 0x8c24b4c08d027d 0x25f62858501049a 0x1eda4c2c1ab131d))))) (q (q (q (q (w 0x84c196498790da 0x16dc0ee421385fe 0x264e10b82609323 0x15424cac1ff1085) (w 0x15940e1499785da 0xfcc1ba849a8387 0xec41f9499986a6 0x16aa4cdc94d0746)) (q (w 0x162c0ee82a902ae 0x18f42ad45ab8b6e 0x83c16282a88c7b 0x267e25d856e933b) (w 0x13d24d0c49f0ab5 0xac411849a38866 0x15ac1b5824b0936 0x126a1b5c4af0ad2))) (q (q (w 0x15a42b583e70562 0x22262b38888934b 0x22242b682b307e5 0x202c4d28495092e) (w 0xc2c19183470a9e 0x140c280809506d6 0x8c21b5c9450a42 0xdac0a9844d134a)) (q (w 0x14842818501012a 0x12c416e856a86d7 0x202c124844b0d9e 0xdac2a888db0a9a) (w 0x140c280830b012a 0x16c373436b8a42 0x12c63c884958cfa 0x2226336805b0da9)))) (q (q (q (w 0x17433e49a58eae 0x198a4d4c791134f 0x19ca4d5c05d00d6 0x26b64d586db00b2) (w 0x237c1f949af80f2 0x3fe07f806091bf 0x9246fc8df1359 0x26c61f080c1065e)) (q (w 0x3fa4d9c38309b5 0xc2c4a2832311be 0x63c0ca844b0a02 0xadc1a98347090a) (w 0xc2c4a28323035a 0x12140a582310896 0x140c2808095068e 0xd1c4cc832291bf))) (q (q (w 0x112c280830b128a 0x26de05d83c4936b 0xfa44c489b1027d 0x2540a582310616) (w 0x237c4da85030a02 0x112c2428941032a 0x100c1f948df868e 0x181c13349b586a6)) (q (w 0x1e6c0af83290162 0x1d143d4878b0d36 0x1c0c889b08c0f 0xadc09f849b0966) (w 0xed41a989b51312 0x5cc25686071142 0x8341ee83e10996 0x106c12483cb0616)))))) (q (q (q (q (q (w 0x25446f854f1016 0x1b820b9c5010a06 0x1ac36e435380d6 0x1ae2303c7270967) (w 0x237e3ab86db01ba 0x1d8c37380dd0d89 0x130c26481729313 0x26be4d780fe82e7)) (q (w 0x3fa4d8c57509a9 0xfac15f49b5935a 0x6a40ea81d10936 0xf9e1f3842483ab) (w 0xf9c24d81cf135d 0x22a41a5834303aa 0x6a426184cb0992 0x202c124844b0d9e))) (q (q (w 0x5cc2a888db0a9a 0x140c28080950616 0x756447857082e7 0x1a4439c85c30ecd) (w 0x68c2bf85b087cf 0x3400385e68347 0x7d400343eb8f66 0x7d436745b183ee)) (q (w 0x1b8400845e783ee 0x3400386f8911f 0x1c2ee46f98eba 0x223e44786e1001a) (w 0x5de0f384cd02ed 0x4437c48a9800a 0x15ac1dd85348df3 0x22e42dc49af8ade)))) (q (q (q (w 0x93c15d45b98a06 0x26ee16e87de9373 0x15a2448c8910a69 0x9244dc4307860e) (w 0x62c0c381e69373 0x14ce4488532937b 0x1d5a448c6450a05 0x184c21b49bf80ba)) (q (w 0xdcc08449c18b06 0x5da4e1c4130856 0x23841ad4177937a 0xa8400343f787ee) (w 0x22543c949c5853a 0x272628787c8938f 0x272e341850f0cfd 0x273626184c50c71))) (q (q (w 0x1cfa4e7c5210ad5 0x10cc3a349d18652 0x1f41b9805093a7 0xb4c17b407580ea) (w 0x275e1ba84be93ab 0x27662b6856b035a 0x5524edc2531372 0x26e417b49dd83ee)) (q (w 0xa8417d49df85a6 0x278e24f86e493c3 0x275e2b589d70ad9 0x27961fc83cb0851) (w 0x276e16989db05ed 0xc8a0b3c16703cd 0x25021c5c38b071e 0x279e2a78551068e))))) (q (q (q (q (w 0x14dc1db83191285 0x77c138494393ce 0x27ae23384d693d3 0x8061008207111d) (w 0x15ba103c2d905e9 0x10c07749ed9036 0x27be15082068087 0x15b24f8c8bd0849)) (q (w 0x14ac45e49f39036 0x27de150854e93eb 0x18b62ba849f0c59 0x1faa4fcc19f0919) (w 0x142013c029004e 0x1f403c8125007e 0x210a014c317067e 0xa54138403f852a))) (q (q (w 0x10cc3f7865880f3 0x1d9c1e88690867f 0x1d3c1e8868e8fdf 0x1a2c1e8860a93f7) (w 0x27fe14882fa93fb 0xc741c94a0183ee 0x9341384a038632 0x281e0b680be940b)) (q (w 0x28260fa82e505e9 0x9d4138808d046d 0x28360f182709417 0x223a507c3450061) (w 0x2042508c2e305be 0x223a509c31711ee 0x26b250ac20503fe 0xa744474a178722)))) (q (q (q (w 0x45c2d34a198542 0x286e15189248b4f 0x287610281ff0de9 0x1bd250fc8e91359) (w 0x2032510c1fd0406 0xe2c1054a23880e 0x25243354a25917a 0x191618686449293)) (q (w 0x1cba272c1cf09c9 0xeec0e1472f8616 0xeee22684c08387 0x254a260c44b1281) (w 0x15d444d49418242 0x1b3e00886ce9137 0x22622ecc5730bb1 0x10644db48998aea))) (q (q (w 0xf8e18d83e28833 0x252a4a9c81f11e1 0x4d40d1494b90ca 0x26de0a789da8347) (w 0x23c24edc86d13cd 0x15dc3fa49e78996 0x51e0a981468feb 0x25aa475c57311d5)) (q (w 0x110c420496b888a 0x1cb6222872c9083 0x10f2236c44308d9 0xf5c2d2443d903e) (w 0x25b62bb896c8b4b 0x30606080050185 0x25fa061c1550d9d 0x102c19e46cf8aee))))))))) (q (q (q (q (q (q (q (q (w 0x102e0058984867b 0x12fa2fac1fb0be9 0xb4c29c497f8392 0x21d4421498585b2) (w 0x1be63ae86f8944f 0x28a645c85390a05 0xbd2515c43308ad 0xb8417a4a2d90ea)) (q (w 0xa3417a4a2f851a 0x28ce45088689463 0x23ca22cc32908b1 0x5d251ac291051a) (w 0x1f120bac237000a 0x276a11bc7970652 0x24c2854a3782de 0x340aa813a8127))) (q (q (w 0x28ee51b82749473 0xe0c51ec1310cc5 0x167c2e58288947f 0x1f1423387d89483) (w 0x291623085029487 0x1762523c1851415 0x8945064a498596 0x1f0423387d4941b)) (q (w 0x3400885e29497 0x29360fb81f50b62 0x182a527c7a9051a 0x1edc003800d0022) (w 0x7d4146829514a3 0x1cb42af4a538316 0x143c3d3455f8aba 0xd2c0194a558f46)))) (q (q (q (w 0xd2e0ff803e8067 0xaf252bc08b0579 0x53c43587078e0e 0x101448e4a5985a6) (w 0x2232255c4ab14b7 0x8ac2dc488d840a 0x297e21184e894bb 0x1b42123c097048d)) (q (w 0x15ba299c4b70a66 0x119c4d946d1880a 0x298e09882f694c3 0x50a532c38712d5) (w 0x6141b04a67859e 0x143c3dd4a69912e 0xfaa535c7b70f66 0x4430588150a1e))) (q (q (w 0x29ae5358007001a 0x9a60f382690575 0x440a04a6d834a 0x29be2248007001a) (w 0x4ea538c2230185 0x5540068a738022 0x210e0fa884294eb 0x1e4a1d9c3b30a6d)) (q (w 0x1f3a53bc67f0706 0xbd253cc7d30a1e 0xb4c43581df83be 0x286650c86ea94f7) (w 0x1ba253ec50f0e9d 0x7dc17a4a7f8a22 0x27ec3a04a818542 0x2a0e47c855093f7))))) (q (q (q (q (w 0x223a542c4670a81 0xbec16a82d30406 0xd644a64a8785ee 0x7f41018a70929b) (w 0x2a2e11582ba9513 0x1ea546c08b0581 0x29c41394a8f86fe 0x140a0b4c02102d2)) (q (w 0xfa42b64a9184a6 0x168429a4a938662 0x94c2d0c9d7135e 0xd0c1a08552952b) (w 0x2a660c781e6952f 0x14da54dc3e1017d 0x9ca29bc22b0446 0x22e11482b90116))) (q (q (w 0xae62d081cf135d 0x9c254ec1ef0cc5 0x5ac5384a9f82de 0xbd2550c27304ea) (w 0xf443fa4aa38562 0x15cc48485d8954b 0x25d63928974954f 0xca436d4aa988fe)) (q (w 0x153c39185529557 0x10a40c680868e47 0x14fa0c6c12f05f6 0x15cc4b58841079e) (w 0xa7c09782fa955b 0x2ac610b8262955f 0x153c4fb829d14dd 0x34008868a93ef)))) (q (q (q (w 0x1a2e34d80070d36 0x4400680070c19 0x1c09e4ab38f5a 0x29bc5144ab58022) (w 0x1c0255bc2950522 0x1e2c008800d000e 0x1e340af873e9573 0x2ae402e80149577)) (q (w 0x14b4008800d000e 0x137c4c3854f0bea 0x249c17a820903fe 0xdec24845f58a76) (w 0x17543f6862108b6 0x10cc0af819f0552 0x23cc2f18ab31572 0x85c26384c50986))) (q (q (w 0xfac16c86f90586 0x1c53780c310aa 0x14ec4c38011001a 0x116e2fa82e105ca) (w 0x4ec22d82710de9 0x340618011000e 0xb940aa853b130e 0x165a22dc5f505c2)) (q (w 0x14842a749278c62 0x26fe4df866c957b 0x297a55fc05d0cd9 0x27842a785530ac6) (w 0x17d422d820508fe 0x153420e856888b7 0x17d422789f48beb 0x11f44ab45f589d2)))))) (q (q (q (q (q (w 0x5542fa844b0a8e 0xa8414e82e505d6 0x151c2b545f588b6 0xbc4270842c93eb) (w 0xbe421084e894bf 0x15ac2a4856f14be 0x108622d85f513ea 0x1534295856113e1)) (q (w 0x55422684b51142 0xa741508421096e 0xbb4217456188b6 0x11f427189f31036) (w 0x55445085610a8e 0x108422684b7096a 0x108622d82a1053a 0x15aa22dc2d90575))) (q (q (w 0x1743c9447d85b2 0x2b434c44b58cfe 0x67c3a444b78176 0xf402744e38e72) (w 0x1d6201ec109020a 0x13e34886d5015e 0x12dc34780af0e81 0x158600680148a8f)) (q (w 0x178a2fac05d0ced 0x1ea40068011000e 0x297e17082f693eb 0x15c21f5c01107d5) (w 0x16437549919322 0x15d432c4ac18d02 0x2b1606e85a69587 0x99a563c2271305)))) (q (q (q (w 0x112c2a64ac9842a 0x127c4fc4acb889e 0x2b360fc82f893f3 0xc3418583151295) (w 0xcf42658040959f 0xedc1f240418936 0x191424c81b4867b 0x2b460fe82f88933)) (q (w 0x2b4e2ba83830c55 0x24163a085471209 0x2b5633a80590db9 0x184421b4ad78e4e) (w 0x77400c8162886f 0xa0413e858282c7 0x12ce259878683bb 0x135256cc4670f39))) (q (q (w 0x18842464adb8e5a 0x2b7e04a850095bb 0x15e2570c3a10a09 0xf842a840e381c6) (w 0x2b9602d878695c7 0x2b9e24f8add1585 0x1632346c68d0ae1 0x2bae3248ae98836)) (q (w 0x103c1c54aed8ab6 0x23dc207c42d0852 0x131c3d04aef91de 0x2bce02d867495e3) (w 0x1c1257ac50d1341 0x2bd43cf4af785c6 0x131c26588910f42 0xa7c3824af58ede))))) (q (q (q (q (w 0xbe417d82e315f3 0x2032090c1211282 0x37435d84070252 0x2bee3b7879b01ae) (w 0x2bd6483883515e9 0x2bd657a857515e1 0xf2579c1f915e5 0xb7c4af88c304a2)) (q (w 0x2bf620381291282 0x19d257ac41b15e9 0x4a402d82f903f2 0xb2c16186bb0f0e) (w 0x2bd636e8af50eb2 0xbe445989e115ed 0x4bc1ed4aff8252 0x7dc0fa87049603))) (q (q (w 0x194a581c1211282 0x15d457d8b058836 0x1b7410b81fb0f42 0x2c1e3ac87a30e82) (w 0x1e92584c15703cd 0x44c2b985471602 0xaac2eb85890ca6 0x85c5838afb0836)) (q (w 0x1d643d187410dba 0xbdc14e8afc9603 0x7e40fa87050252 0xb2c35d82c303ee) (w 0x2bf409482f895fb 0x2c0416182cb0d76 0xb7c57b4afd8eb2 0x2c0609482f695ef)))) (q (q (q (w 0x1aea57ecaf515f9 0x46c08c86991282 0x7e40fa86750e0a 0x15cc5824b0783ee) (w 0xf6c35d87a501ba 0xb0c36e87590242 0x434400412185f2 0x17443d282ab0ae6)) (q (w 0x2ac435d85c115fe 0x48434c8547022e 0x9e457a87a3042e 0x2c1c17c82fb0586) (w 0x1d0436e8afd022a 0xa742a8410d8eb2 0xe2c21645c18a4a 0x2bf605c857895eb))) (q (q (w 0x1b72579caf30f0d 0x1ab40894ae595ca 0x9243824b0b95f6 0xbe417b81f703ea) (w 0x8c40488a22961b 0x1e6c0948b0d05be 0x22a2587c10d0ede 0x8c40a481f5038e)) (q (w 0x4bc586824b05d2 0x1b742ab8b0b0a8e 0x1d6458786bb0596 0x22a620d810d041a) (w 0x1d04581854704c5 0x45c09086989617 0x174c2c28b0b0d76 0xb0c13c8afb0556))))))) (q (q (q (q (q (q (w 0x4545838b0d05f6 0x8343ac86dd1152 0x2b9433a410d821a 0x22a6266879c8243) (w 0x344066801f10f9 0x169a00fc24f04aa 0xe9c1a840cd8836 0xe9e21988a886a3)) (q (w 0x10ba04cc3ad0131 0x148444843ad8716 0xefc1eb842890fb 0x10ac1ec838a9153) (w 0x14842b64ae58852 0x2c1e10b865295f7 0xa0c17b812f0d31 0x2bcc36e4b0b84f2))) (q (q (w 0x2c3e14d892495e7 0x10942b4837f12c1 0x15142a083cb0a1a 0x131c3d0857708ce) (w 0x13343f1886f0f3a 0x3742d385970b32 0xa0c17386bb0eb2 0xb943828aaf0d32)) (q (w 0x2bcc08687a705c2 0x1b7420d87410f4a 0x25862bb8a848b33 0x15b43ce87a10a1a) (w 0x165c26684c70fc6 0x2c2c08687a70b4e 0x4bc34c87410f4a 0xbe409486bb01ba)))) (q (q (q (w 0x1d6436e8af30b32 0x4343d384050836 0x1c1417085f28b33 0x2b7a2d3c1f703ea) (w 0x148443e82310c8a 0x1d643b7888b0f46 0xb8416185990e82 0x2b122f9c10d0f4e)) (q (w 0x175c2c4887d8836 0x1aec06e87410be6 0x1b74557869915fe 0x169c17082e50e0a) (w 0x1d6408687a70b32 0x1e8c20d89048baf 0x2bec50d811504f2 0x3742eb82f905ea))) (q (q (w 0x169c57f86bb0dba 0x1d6408687a70b32 0x169e17287048b33 0x166408684050f4d) (w 0x12ce2598726821b 0x444133410d821a 0x15f407080e28223 0x444164815d02b2)) (q (w 0x172415782a9133a 0x2bf2070c5710b16 0xa7417b40e38166 0x5660cf81d48223) (w 0x22820aec8a11021 0x756215842d0826 0xd4627a835109f1 0x13d2209c2e10b4d))))) (q (q (q (q (w 0x18440a184350a26 0x166623d89f68a27 0x169e032805f0afd 0x1b722ebc0950461) (w 0x169c0a145f38a8e 0x1c9e40d84288c23 0x250a482c2a315c5 0x15aa4cec9db049a)) (q (w 0x5822b5c253049e 0x5862d48abd068e 0x14b424283470aa1 0x93c138471d8e3a) (w 0x27943fa49f78496 0x5945054ac5954e 0x2bce450842895bf 0x181e3c384cb0c0d))) (q (q (w 0x2b9257ec38f1035 0x7c137412d825a 0x1c1200fc24b0296 0xa341488af715a2) (w 0x80c57b426f821a 0x9be13782f705f6 0xa5423b81fb1259 0x1c142098ad095cb)) (q (w 0x2bfe086828d0522 0xbdc17d82030825 0x143c3654aff95fe 0x22c41104b0b8d8e) (w 0x1bb403587968443 0x2c4603587949163 0xc0c1e44b138dd6 0x21411042ff85fe)))) (q (q (q (w 0x20b43074221826e 0x1ac3c7482d8176 0x2c5e1948880962b 0x1a0a58cc0590cf9) (w 0x1643304b1b80b2 0x2c7e02d867e963b 0x1643404b218f26 0x2c9643c86d29647)) (q (w 0x1a1a593c06b0f21 0x1a5a594c5470162 0x1ac3744b2b80d6 0x1ac3764b2d8f26) (w 0x5540068ab4965f 0x2cc6194833e956b 0x1c1c15d4b3382be 0xfae3d983ea8e0f))) (q (q (w 0x1b9a59ac06b1571 0x29c43834b3780d6 0x3409d82709673 0x1ac3804b3b800e) (w 0x1b8c59886e4967b 0x3744814b318dd2 0x1d5c03586d4967f 0x1ac46f89029683)) (q (w 0x2d1602c866c9687 0x282a5a3cb4100c1 0x110c29f4b4982d6 0x442b04447888e) (w 0x14ac2a84561800e 0x2cee0618b3a9697 0x15425a6c84109b5 0x57c22c45378a6e)))))) (q (q (q (q (q (w 0x2d4611382bc969f 0x2d4e3c7849f0f21 0x1e5c5aac05d0d05 0x1c00885fc96af) (w 0x442f445fd801a 0x202a5acc00d000e 0x2d6e2808503012a 0xfd25aec5250a9d)) (q (w 0xe5c2f043f5872a 0x2d7e0e28ab48bc3 0x223a5b0c2031359 0x57c5154b35966a) (w 0x2d8e59b87909457 0x14ca5b2c2091359 0x1ac372453385ca 0x17433c4b678f1e))) (q (q (w 0x2dae02c867a96d3 0x2db617282e114dd 0x29425b7c1fd1359 0x275a5b8c2e505c2) (w 0x1b9a5b9c14f05c2 0x3744394a9d953a 0x1d9c3ec86c90dd6 0x1d8c0cf87c690e7)) (q (w 0x5540088b3a96eb 0x52c0a7820a9677 0x2de6095895896ef 0x2dee341805b0dd9) (w 0x3743304b7d8f2e 0xd640a24b7f8cda 0xb5456843098612 0x80c1468a5086b3)))) (q (q (q (w 0x2e0617c82f703fa 0x1efa5acc7b116b1 0x2ad422d4b838652 0x2e1e4228a71170b) (w 0x23922b0c6770ac1 0x197a5c4c69711be 0x2d625c5c05911ca 0x25d25c6c1fd0412)) (q (w 0x52c0c2818f06c2 0xa444074b8f8522 0x2d4e5a987969723 0x282a5c9c8eb07d5) (w 0x29542ae4b9593ee 0x2fa5cbc7a70f4a 0x24b4138827302e2 0x186617186189733))) (q (q (w 0x24ca5cdc9870185 0x2bc32b89030c06 0x1b0c30c8ab29267 0x24ce1fc89328c33) (w 0x21525cec125119d 0x1ac3c64b9f8186 0x14ce0a785329743 0x131444b89cd14b9)) (q (w 0x44c03588de912f 0x9be092826e9747 0x2e9614680c3156d 0x49417b82df1471) (w 0x4944aa4a39973a 0x2ade1468ab692ab 0x2e4e38d8b9314a1 0x1f3a439c8730f95))))) (q (q (q (q (w 0x1b025cec7d311d6 0x1f32585cb0b0fca 0x2d225d3c769033e 0x88c52c4b498296) (w 0x2e765ce87d094b3 0x29c453587f50f51 0x2ea61118b5914a2 0x2aa6148814b1551)) (q (w 0x340aa800714e5 0x1c5e38b89d694e7 0x18120d0c2e50341 0x61417a4bab88ce) (w 0x29c25d6c271125a 0x81c1398275030a 0x2d625d7c2d9108a 0x1e25d8c94105c6))) (q (q (w 0x82a09dc0110276 0x16ac2b84bb3839e 0x2d3426c4bb5833e 0x21ce48c8872969b) (w 0x282a48cc1e905e5 0x24b25dbc86d1286 0x291c17d4bb98496 0x24b40ba8a0a9777)) (q (w 0x19b40ac867a82eb 0xb0c48c89ea977b 0x127c2c681590c4a 0x2acc37c871b0f52) (w 0x8945cd80c316b2 0x2efe0eb892d041a 0x26824e4c49f1391 0x1f143e087bd0a1e)))) (q (q (q (w 0x1643434bc18f7e 0x169c2dd4bc38cbe 0x2f1602d86808b77 0x127c4864bc78f2a) (w 0x29642308a289793 0x2f2e264822b06c2 0x189a2fec6bf0bf9 0x2eac2f446278292)) (q (w 0x216a305c5e30c16 0x654019485b85c6 0x65612d8b288067 0x2932594c2031719) (w 0x10842994a4d8f52 0x295e0468a568a67 0x632509c3111425 0x11fc572418d853e))) (q (q (w 0x27ae2bb89ea95cb 0x1022554c4211551 0xc6c4114409881a 0xa619d80289047) (w 0x7a033c13500cd 0x47c577401f849e 0xcee09b88b6823f 0x25d245bc4171665)) (q (w 0x21b44a14975852a 0x2676436899c9287 0x2d3220bc4171661 0xc6c5094aef8ae6) (w 0x102629384088637 0x29ea411c3411045 0x15d43154a13851a 0x10625780408c57)))))))) (q (q (q (q (q (q (q (w 0x1e443c689c70fc9 0xec418e842694f7 0x229a1d8c3f70746 0x1a843e887a114f2) (w 0x29e60e48ab4884f 0x291a598c0c31709 0x80c4ff4a4796ee 0x297e1468a5e93ff)) (q (w 0xfec29f88410ab5 0x2a9c14287e3106a 0xb2c4758657120e 0xa1c53248358a1e) (w 0x135c26d85190a2e 0x87226bc53f0a8a 0x13d41cc823b0b76 0x195c318825b016a))) (q (q (w 0x144402c89ca843b 0xff41fd872a8b77 0x127c36782850ab6 0x1b9434386ed0d52) (w 0x156a395c6cd0dae 0x22c424f86cf01e6 0x1cac5c58b1d16d6 0x14fc0c189a908e2)) (q (w 0x1fec22385bb0fd2 0x16342b8863b0c92 0x22c626486e28e57 0x1fd445884c90fc1) (w 0x12d439585bb1352 0x2f0a395cac115aa 0x1cac56a88b187a2 0x55c20b472b9582)))) (q (q (q (w 0x13d410682710db6 0x195c31886e310c6 0x130c3f48279098a 0xc0c09b821c882f) (w 0x195c31880b509ea 0x10cc26287e0843b 0x37410e84c316d6 0x1fa420b8b1d1716)) (q (w 0x1cac2b885bb0ff6 0x87656a88b1096a 0x26b220bcaab0dc5 0xf4435347e18262) (w 0x22c606e8b4490c7 0x162456a8b8b163a 0x22c45c54a658ffe 0x22c63ff8b1d0b12))) (q (q (w 0x1952555c0af11f5 0x2a745da465587f2 0x140258ec6e50daa 0xdfc31f4b338616) (w 0x243c1f2463f8a8a 0x230c1c9890f885a 0x27964f288ea968b 0x2bba5a6c7ef0eb1)) (q (w 0x2b0c315886f0eee 0x1c141e887e896d7 0x2e163458a6b14a2 0x243a5c5c9fd0c15) (w 0x2e3621684e9068e 0x290a4f2c9e5154d 0x19825dac60511d6 0xdfc5774bc38236))))) (q (q (q (q (w 0x10b43498689179b 0x1fbc1e883cd058a 0x2f3e47589e50796 0x2f4613c82911709) (w 0xbec0eb8a4712dd 0x23f647e8686948f 0x2f4e37681170d95 0xf4436e81170d75)) (q (w 0x1cac47e8bd311d6 0x82c0e288cd01d2 0xbdc17c82790522 0x2f5656087e103ae) (w 0x2f5e37381170d89 0xfe45ecc8d11689 0x1cac47e8bd3154e 0x2b045ea82c305ae))) (q (q (w 0xf44382472b8fc2 0x7f45c9cb930d16 0xbdc17c8279051a 0xf444994bd593fe) (w 0x1c6c3828117154e 0xb4c2fe868b111e 0x2f5416182d505ae 0xb4c528493393fe)) (q (w 0x24cc5c08bdb85aa 0x1cae3f0872b13fe 0x2f5416a82d307d5 0x1cac3ea84b513fe) (w 0x1fdc1c0472b8fc2 0x2a9c3c149338856 0x24cc1fc83b50f0a 0x5340c683df07b2)))) (q (q (q (w 0x2f7e26487a897bb 0x127c1e587ad0fea 0xfe42ad8429025a 0x5542c68aa70c92) (w 0x29445ac871b14d6 0xb541618bdd12de 0x1eb614982f705a6 0xf7c1ec83b51265)) (q (w 0x1ecc3bf83eb031a 0xbdc16a82d30f5a 0x1f840eb872b0526 0x1eb616b89208e57) (w 0x10b41e982c51799 0x1a64381876d0eb2 0x27944758bcf0796 0x1a9c2dd88a6858b))) (q (q (w 0x7a421382c50f4e 0x189417b82f904f2 0xb16560858d0c76 0x16ee3f0872b148d) (w 0x1bb43538bd314c9 0xa345e889e505c6 0xb1416185bb04f2 0xb163f0872b1582)) (q (w 0x3c423882fd07fd 0x2d64003800d0022 0x2ab437342fd85d2 0x16ee36e86cd0dae) (w 0xbfc5d1811707fd 0x1a2442043ff815e 0x111423883ff0d26 0x1e821ffcb2706ce)))))) (q (q (q (q (q (w 0xffc381876d15de 0xbf411c82df0b76 0x14fc19083a50306 0x23441bf83cb07ca) (w 0x11141b3842b0852 0x2794553855b07f2 0x192431d86250a1e 0x162432b86030b1a)) (q (w 0x72c0f482c30ffe 0x1b2c5e988fa85fb 0x1da438d80af05be 0xbf437687a70d4e) (w 0xbf63ff85890396 0x1da43658bd31555 0x255437687a70d4e 0xbec13c8bd113ca))) (q (q (w 0x2f5416182fd1166 0x27fc39587ff0b12 0x23ea17ec7e1058a 0xb7c5284367822e) (w 0xd9c364895507ff 0x1d9c3758b81015e 0x27fc17e87a50d4a 0x1ffc2c487e1058a)) (q (w 0x73401e42c58e56 0xfaa01ec2f917aa 0xb7c1718bd11692 0x25b41dc8a4b007a) (w 0x10a4468837f07ca 0xd9c36384070856 0x1f3c46183d1015e 0x1e8c3ea86e90eca)))) (q (q (q (w 0x16343f082c50d46 0xf639587ff0b12 0x72c1618bdd0415 0x73614982f705f6) (w 0x1f9408f8bdf1565 0x2ca41748155093e 0x20841f742c58396 0xb7c09687f70616)) (q (w 0xf2c1ec82c502a6 0x156c1fc842b0852 0x192431d850f0bb2 0x23dc21642c58586) (w 0x1004201838b05fb 0x1eec3c283b9825a 0x75c0e689ff058a 0xbec17b872b0b1a))) (q (q (w 0xb163f0803d0526 0x1edc3c183b90399 0xf43f081d7058a 0x1dfc1dc84b5039b) (w 0x1f8401e81cd0f66 0xa345c98a50807b 0x82410e41cd84f2 0x2854528868b022e)) (q (w 0xbec16b82d30bfa 0x2e444b981cd05ee 0x732162c7e1007a 0x2e4417b82f903fe) (w 0x1aa408e821c8773 0x2e4434386631422 0x2f0a1f7c03d0fc2 0x87425ac8fd022e))))) (q (q (q (q (w 0x16ee50b842a843b 0xfbc10e872b880e 0x2b0401e82090fc2 0x1f8401e83b90412) (w 0x87610e83ee9243 0x1bac340811b1161 0xe4410e87a50d4a 0x2f4442d81d3171a)) (q (w 0xee449088b305f6 0x87601e87e1058a 0x16ea162c11911f5 0x29441dccaa707f2) (w 0xb0c16983eb0e36 0x10a41ec83be87df 0x1ba455383f907b3 0x16ee37086d90dda))) (q (q (w 0x1d9433f82c50d8d 0x7c0528b570772 0x1ffc2c48b7905d2 0x2e4417d81cb07de) (w 0xa4c17b82c30b76 0x1cac3f0803d043a 0x2de456087e1007a 0xf601e821d0526)) (q (w 0x2e6c003800d0275 0x14ec1698b8f02aa 0x4ee0e5829510da 0x8760a5818f12e9) (w 0x282c00380111471 0xddc47442c585d2 0x2e640098a330716 0x170c2a7803310da)))) (q (q (q (w 0x5c414a855107ae 0x92c12b89f7125a 0x21b40eb896f058a 0x87422a813b0396) (w 0xf43f0829505f6 0x95c572854e8067 0x5d2162c2950496 0xcc162897508ee)) (q (w 0x115417d813b043a 0x1f840eb803d052a 0x1fd429e84da8067 0x182c2f485e306fe) (w 0x1dbc3c1890f13fa 0x1894188800f0026 0x21ec26c403d8b1a 0xf2188c49d0ace))) (q (q (w 0x297c5dd403d8012 0xcc3f082f705b2 0x1014469842886ef 0x163431283110773) (w 0xb940f4837716b2 0xcc52f82f705f6 0x221c2b643118fc2 0xdde52f84050852)) (q (w 0x182a1f7c7e10066 0x1c00680110992 0x10141dc8829097e 0x104c34588c307a2) (w 0xa4c1f782e516e2 0x297c18882790522 0x20fa188c7e10066 0x1a3406b83b9880a))))))) (q (q (q (q (q (q (w 0x130c37c8ab3033e 0x5541bb82c305b2 0x297c188885d1722 0x29ca188c7e10066) (w 0xb641728a0b030a 0xa54436845505f6 0x1f840198a5f0622 0xc463f088ca8067)) (q (w 0x8ac54581c5156d 0xd7c18285ac86ef 0x226c4fc848f02c6 0x2e920b1c49f033e) (w 0x58c55984c90f52 0x11cc23384710a2e 0x21bc2da86210886 0xf4456186050fd2))) (q (q (w 0x1c145ac868b0df2 0xcc12d871b14a2 0xc16149828d04f2 0x11cc23883850fd5) (w 0x135c31585190a2e 0x1fbc3368761114e 0x1d6c3a986f70ec6 0x1d6434887670ed2)) (q (w 0xd7e2c6863b0c4a 0x119c238851702c5 0x1fa42238a4308e6 0x163431d86250c0a) (w 0x19642da89070c3e 0x1a9c1bf862a82c7 0x58c1e583d1085a 0x127c45689f882c7)))) (q (q (q (w 0x26440b187d90f86 0x187c2c68625033e 0xf445d54163920e 0x1f2c34f87bd07df) (w 0x127c4f5416382c6 0x1e943ce879f08ef 0x163431281630f4e 0x201422089c082c7)) (q (w 0x123e24f89f90a3e 0x1634324862516ae 0x4cc22889070c3e 0x147e560819f1322) (w 0x50c57783850bbd 0x146428b847308e2 0x1eac1e888a70c0a 0x19ec38687770d3e))) (q (q (w 0x147c3e587cd0f3e 0x18ec312825b02c6 0xd7e1af89a90b1a 0x1c243c6838315dd) (w 0x146428b87730cf2 0x189430287e908ce 0x298434b451f8b1a 0x290a29ec65f0d3a)) (q (w 0x1e1a28fc6050a3e 0xf4433a879d14c2 0x1634312853d0a3e 0x13244d4851f9582) (w 0xc140dc81fd06be 0xa4c1bb81e909d6 0x1f8417c82f704f2 0x9da1bbc0330622))))) (q (q (q (q (w 0x2852283c5070a36 0x141c061867700b2 0x2644286860302ae 0xf440cf87e90cae) (w 0x29bc38286f91566 0x7a40ff868b14a2 0xbe413c828d0526 0x130c44b898105ee)) (q (w 0x1f840eb831106ee 0x2f2c53443118066 0x1d8c0ac87c686ef 0x2ef402c8b1c8a0f) (w 0x27fc0c28931041a 0xbac1bb82c30fc2 0x146e0eb80330622 0x95c4fb8a451259))) (q (q (w 0x72c37c85ad844a 0xc4417583770b77 0x27da305c1d70066 0x2acc1128257148a) (w 0x15c45df85ab033e 0x1f840f482c30c16 0x75c17583770a36 0x146e01983110396)) (q (w 0x157a17fc2ff0ed9 0xcce19988d107f2 0x4fc1ab8049008d 0x5340c6829711ee) (w 0x2d141998ac0808f 0x4d40cb82ff008e 0x35c32486030b56 0x194c2c686570ae2)))) (q (q (q (w 0x8343f089ff02f2 0xb0c5ab8033045a 0x72c0a582e9159e 0x61413a80a51262) (w 0x146c3f089ff137e 0xcc18882eb06ee 0x27fc4d481e903ae 0xd4c55c40478fc2)) (q (w 0x11c49682250186 0xbac0e5851b0992 0x11e188803303ae 0x12611582d5156d) (w 0x1f8402382fb1682 0x123a1abc0330622 0x2daa09bc159026e 0x229c28c8517151e))) (q (q (w 0x4dc3cf870d0d3e 0x1634324863b0c4a 0x58c22889070c3e 0x1b2c32e86ec826f) (w 0x58e3d38ba70d4e 0x96c1af813710e5 0x7440dc827909d6 0xa4418282e302c6)) (q (w 0xa4c019804906ae 0xc44161804705f6 0x262415641378fc2 0xc14171813716ea) (w 0x241c2e882910586 0x11c17d804906ae 0x4de01983110fc2 0x197c33d83ef091d)))))) (q (q (q (q (q (w 0x192431286750cca 0x58e483861f0b1a 0x20140428441043d 0x5640cf82ad13f2) (w 0xff43f9435f893e 0x11c442085df06ef 0x146428b86050286 0x186434f88a707a2)) (q (w 0x1e7c38687770f56 0x192431d816306be 0x241c30f85d10b1a 0x2944171887282c7) (w 0x24021afc0490522 0x229c0ac82ad047e 0x1e9c3e68ba70d4e 0x7ac1af81630f72))) (q (q (w 0x13ac12d81ef03da 0xa4413c88b30586 0x17442c6863b0526 0x1f8417d8049120e) (w 0x87a0b1c0330622 0x146404286050302 0x229c15681b907a2 0x2dd42838b590d42)) (q (w 0x1f443e987a10f5e 0x18ec2e8813702c6 0x96c1ab858d120e 0x9e445982c309d6) (w 0xbec02482930522 0xcc18887e1008e 0x1c2439688a6826f 0x119c238869d0ee6)))) (q (q (q (w 0x2b6426c84db08e6 0x18ec03d837f09b6 0x58e561858d10de 0x290c03d83d10c7d) (w 0x58e0b187a70d4e 0x136c25284690be1 0x21bc2fb84d9074a 0x2b0c194837f0716)) (q (w 0x1f643e1879500f6 0x58c3c087a50f6a 0xc140a881d10a3e 0x124149829104f2) (w 0xc443f0804705f6 0x4dc2648acf090e 0x76430a421f8066 0x1d7c3ab84670652))) (q (q (w 0x7663ac87670fde 0x19bc33283331689 0xf445d587a8860b 0xa4413c868b174a) (w 0xff42ef43578526 0x20143f9835f8286 0x134c3b987090d82 0xfbe221846708e2)) (q (w 0x1464349868912d5 0x150426a83cf07a2 0xe2c1d283ef0a8a 0xb8c0e8807b06fe) (w 0x9e4459835702a2 0x2b0c43782fb0526 0xd5e2c686490c76 0x15041bf83d515b5))))) (q (q (q (q (w 0xccc233890f0a8a 0x1a64381876d0f3a 0x18ec324830506ae 0xb0c561858d10de) (w 0x2b3c17d829304f2 0x290c1e88604860b 0x9e418287a70d4e 0x76458982fb0526)) (q (w 0x87c0f781ed03d6 0xbec024829304f2 0x132418887e1008e 0xe6a024c033026e) (w 0xf0c0a180a90b7a 0x11bc28c8517078e 0x195c30287e90c06 0x1e440dc83d10652))) (q (q (w 0x1ebc5ac86a10f7e 0x1f443e987a10e22 0xa4c09b84c90092 0x22cc17d82790522) (w 0xcc27587e1008e 0xc442dd82fa808f 0x11c3f08b91112e 0x10a2024c1d70066)) (q (w 0x2a631c89450e2a 0x74c5c68391137d 0xa3414982eb0df2 0x2e4444b83110092) (w 0x75c01980470fc2 0x67c2d68ab28093 0xcc0eb85710b56 0xbec0e581e90586)))) (q (q (q (w 0x2e4426183110fc2 0x4de02480470fc2 0x2acc0ac820d156d 0x2b3c45e41d9851a) (w 0x5440e98b8d0152 0xcc26182c303b2 0x12402387e11722 0xc4409b82eb0526)) (q (w 0x1e7c1e8869e8093 0x11c26280488153 0x1260eb84ce808f 0xbdc16c89ff137d) (w 0x4de02387e10522 0x280c4ab84fd1055 0x10ac21488d109ca 0x4dc0ac8779080a))) (q (q (w 0x24c410689ff029a 0xb0c01982fb030a 0x1f84023829105ee 0xbe40e28b86826f) (w 0x76652f82d91516 0x1c00680111715 0x27f43f4421f8e0a 0x1c14003800d0022)) (q (w 0x4dc52f8b6f14a2 0x143417b829304f2 0x1f8417c8717089e 0x191c4064007808e) (w 0x1a3428180d7089e 0x2acc0ac819f041a 0xb945b686f902aa 0x4dc0ec80070586)))))))))) (w 0xcc02387e114be 0xf 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,74962256307205316125900847),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,57128497300361709953925264),(17,14564253847),(19,16617053857904990317674203731435069449),(20,7416487430725653848209),(23,7822338328240803946633),(25,1089971723728306223),(30,5030631862444900826360306022989872),(31,1121499123834814637),(32,76473229078266168074403995),(33,914332989407846546),(35,9298276006471106543663),(36,131957100691503),(39,102264782405655),(48,11677712430),(51,247605539200129040543652315146),(58,53199082463666751790989448),(60,136901480038566),(67,8154433759264942268552),(69,6936818046012461760659),(73,1094498966211616915),(76,10183021592041931055122),(81,121508719665298),(84,1053925883809448025),(90,4722888963654916227154),(96,12215058583),(97,1026919683100868776),(102,10551785325185745502233),(105,129205167038618),(112,1427417850506677007530128195947216313386287135),(113,117570471175457090184601610),(127,1425454),(134,12483739734),(136,136901815607456),(143,1026927378205712529),(144,1179734),(150,1026941674339901585),(157,9298280513373228949681),(158,873792345753075846),(159,873796743799586950),(160,124804368777350),(161,14905419600110310195234),(162,873791246241448070),(163,73451098852546346654892176),(170,107214464712872),(174,75264524628587072846315680),(176,76473745663680668939780273),(177,188591443095186330318521591929179651131938728323776560),(179,792729753094529159),(180,68915671629080378624761991),(185,9187577560622870315190),(186,599232499111769452597506064552),(187,6826115059173484216454),(190,7302553858654636807934968194465862),(198,14496899225),(202,83568722632727),(205,2170465435547780508135207559380998),(208,139104597401773),(209,163425616307353245215308726278),(216,9187505488733100589209),(217,1053944579064430763),(218,1053937981860438154),(219,1053944578930204810),(225,134706416558269),(230,5111781311526544701696695977836638),(234,9187505483784626897053),(238,123617129618052973334986786),(239,846777896760860839),(256,1085466478122246174),(259,139100771778736),(265,247614002861602096447494873094),(269,13208413748962376736809),(270,9298280542510018601129),(271,337599989490963267137661375005322092724280),(272,282270278373146871828672757766),(280,837769598330101906),(281,1089973376620331187),(282,1089971177462849682),(283,1135033558256771143),(290,4237315833064303522959802078134545244209348674),(291,1072091135083769661873400815641),(302,14765211723),(308,56826413437437686773571754),(311,102265118662742),(331,100616656593031),(343,4722789853673566847002),(348,626472622208523650349258932401),(354,9187564020133684224177),(365,1139547609687875765),(382,8412652158497255063705),(383,188022797131798),(384,8892393620597372297377),(387,139104597278893),(388,1058457524204880006),(391,14794739153262386675778),(397,132504641339545),(406,12027664488512367419398),(407,15436677319),(408,136355885244595),(413,2028404386284037923462673126735878),(414,1117027412326547608),(415,38689869460746878073749542),(421,1121528810917257389),(424,921139219441970303187357696050),(425,15368577071),(428,102815948341393),(429,128656552321162),(431,170157800696888632009403852109842401738781),(432,1094477526137757862),(435,86441664356061265778647062),(437,9335174031210683580598),(438,1090001416717238477),(439,1026942225639678146),(443,114852675792881973459378205),(448,133055672647882),(453,1026937277300359313),(465,133055135768722),(467,788193163889893462),(468,851282596369686674),(470,68916889258320375925964945),(472,1089999763020071050),(473,1135041812513841332),(474,1026942225639604418),(476,139101241344154),(477,1135037413930541228),(479,8892357585203552075936),(492,8892357585202343837849),(493,136901010129049),(497,9298280542513911234761),(499,837735505281335320),(501,1089970077414260850),(503,34713228684664242471197767341719755952282206044200),(506,120959836307539),(507,128656954572938),(511,9150436335458786189432),(516,9335147007963584700620),(517,8929066404873044705419),(519,8412688181794434162833),(521,139100905865302),(523,126449676247070),(524,12617969311018801094687),(525,95),(528,16980582641),(531,7626810007715158032248881940398136),(538,194620672491619),(539,222109000056931),(540,194621209395299),(542,1089999767449796812),(543,16242229475),(547,1693423836756484184),(554,136901815623840),(556,13208337187767973437478),(557,139100771729578),(565,1094477525197996179),(566,2454431560583041301546289728946210),(570,11678122030),(571,111225787635561995961163824),(574,139104597409979),(578,1080992019110232232),(580,846824740312332085432238661702),(586,131951059927119),(588,124806113878154),(597,139104396075195),(598,133604085973038),(600,16107307120),(601,1425494),(602,702645114417455135),(603,83566574952471),(606,1135039063399416012),(607,1080994218401956012),(608,1080992019110232231),(619,34349391988638091717850636670805590691855718359057),(625,8633913996085943459883),(626,130307833077937),(633,5111783787408652626005325860470984),(635,16980189344),(648,1135043453391888414),(649,549957784193497929607120731413282958934050),(654,13724936101522781667380),(664,70729097265498520244568235),(665,139104463233197),(666,1117027414004367540),(667,623997043402050974995499638963),(668,1135043461982617780),(670,7464496232506380375115459400695832),(675,100065758928919),(688,810742502202146832),(693,139104060121269),(696,28992077918),(700,14351864145614343323654),(701,13614273655877214765116),(702,14315123789751604543522),(703,14942159955973048975366),(704,15089733908562725388294),(705,15089887040847405711394),(706,3449143),(707,1616823056242884630),(708,3514655),(709,3547451),(710,27717009502),(712,3514649),(716,9187577554025263235241),(717,9187573042176412975271),(718,38689094607384752834166809),(719,14499591230488700059682),(720,626472622208523650349258932396),(721,14794739135668052885538),(722,9187568545176070209730),(723,14942159963120948469778),(724,1139547611231617208),(727,1139547609419415733),(728,1026919682966675591),(729,2548015),(730,3481903),(731,3547439),(732,9298276039463032791218),(735,3383607),(736,136905506881717),(737,16711606425),(740,3547447),(743,3121467),(744,3416379),(747,950361788171845811),(748,14020088512500852293692),(749,3350845),(750,80273610948638),(751,14942313105852063088706),(752,156546505898354161178027518096747805097990),(753,1035908187906162790),(754,1139513522478481561),(755,68915929865480813361356946),(756,1080944184179867760),(757,15052993570294320398402),(761,100065759379479),(762,125903745703983),(763,3481935),(764,3514703),(765,9187473962983000055944),(766,810742502202245148),(767,136901815623856),(768,3383639),(769,3449175),(770,4722911475605470642232),(771,1925206),(772,1026924631171670191),(774,1053922586415644778),(775,10551929453568162258970),(776,2028404384168122559704495900844050),(779,3449191),(782,1661887643309064234),(783,3416427),(784,3481963),(785,125903880405126),(787,76171218804135863852015772),(788,3088753),(789,4612194984015461744688),(790,4612194984016132948048),(791,3416435),(792,3449203),(794,9335174022962534170784),(796,15705358563),(798,13909421561056567590972),(800,1094478076094881962),(802,1859759),(803,136355885326525),(805,7674696811761380884625),(806,4722762847470307696671),(808,4722875446808451612720),(810,14496276561),(811,28186771550),(812,28455207006),(813,14765604947),(819,1094478076094898330),(820,136904768684201),(837,810742502202212376),(854,1292566082363998234),(855,136904768684185),(871,114852565094406983399596124),(872,16980476092),(887,8634067137725399138498),(888,783706608773414958),(890,819754099772031030),(892,837768498281513018),(893,11678261294),(894,94909679945352030299062331),(896,80273610948686),(898,98967590600790),(899,8633923006042299809964),(901,1035943925054292115),(903,8633918497494601515146),(905,1053958323832209555),(907,9335151511563211866289),(909,1135006073687965820),(910,626472924366146514227314466984),(911,1139539913106481325),(912,76171514204262965718745248),(913,9298280542513306992820),(914,76171514204269013099806900),(915,9335079440772752752800),(916,1121523863249158325),(918,2535600817311215543840439949131810),(919,116009685147786),(922,846779546028163211),(923,1058448728716075162),(982,12550750365),(1005,196819561537603),(1006,196819561537571),(1007,8929070911221921120426),(1008,1318959),(1009,3449209),(1010,13872496542763753201752),(1011,2596448045819939073177678917083158),(1012,4722911482202540408888),(1014,3481959),(1015,9150422813659485626426),(1016,126453501706287),(1017,114852675792881974466011165),(1018,4464634545523806421080),(1019,1026940026280878283),(1020,9298010295746184970396),(1021,3547423),(1022,11142297321521979711530),(1023,28723642462),(1024,4722789852024635015190),(1025,8965991420966902775942),(1027,842274846687830140),(1028,309521583996834513706558095408),(1029,837771247731761298),(1030,1026941674339958938),(1031,132503500562592),(1032,132505648308384),(1033,2580767),(1034,1134987379708313724),(1035,9297996783847455588508),(1036,11811659833),(1037,1139536064882999490),(1038,139102986281120),(1039,1802435),(1040,107214867234971),(1041,1135044011537080521),(1042,2810167),(1043,1292563883072208918),(1044,16980418780),(1045,9335029898978499510432),(1046,26296202859679909463449626),(1047,10588949044705714552854),(1048,103365838479520),(1049,139099966382240),(1050,1427417853996326543444152058703159640096743449),(1051,851277642123919406),(1052,1026941675548270752),(1053,13208413754460270542886),(1054,1135006074023149614),(1056,2535600816102142132265419658395682),(1057,102816686661805),(1058,16980418748),(1059,133606032556210),(1060,16309330098),(1061,139100771729562),(1062,846779546229497995),(1063,132503769120943),(1064,2580791),(1065,18136064257745605194104854),(1066,1139547611231699122),(1067,138547123134494),(1068,1139547611231748312),(1070,139104395567264),(1071,1135039057694302232),(1072,1053905541636317214),(1073,9297843628470816153687),(1074,16309330130),(1075,1035930179346415643),(1076,136905573990583),(1077,102816619602090),(1078,16711983288),(1079,3481969),(1080,15680308985534809243696),(1082,1116994424628682904),(1083,102816753819802),(1084,100059182391327),(1086,10551803352778528759833),(1087,684613667639451678),(1088,13208332681418425950255),(1089,113643749955255696299327544),(1090,9335079437474352136386),(1092,102264245706810),(1093,11585073225236054728730),(1094,132503769112745),(1095,98967590600734),(1096,1099011912761753775),(1097,1597594),(1098,1134973634403524686),(1100,14020088508102268911676),(1101,13577366650333239574576),(1102,16242270413),(1103,9039931536143424225474),(1104,1121521666105114818),(1105,6899906535768877908119),(1106,125359158264002),(1107,113643749955257344492765209),(1108,9187564041576644100256),(1109,1121515066820534441),(1111,69519986937908557633470598),(1113,12148146336),(1114,1085488470569877698),(1115,316947410622438421332469669935),(1116,133605831123122),(1117,9150431837357522288792),(1118,1085492868750647490),(1119,1094477526070509718),(1120,14497194144),(1121,136353200472216),(1122,42041703724427696156305433852374433964),(1123,9335151511563212128460),(1124,1094477526070542490),(1126,102815948423322),(1127,12349448352),(1128,14765596832),(1129,9335169527061367455961),(1130,120960843423946),(1131,96768634388637),(1132,16980541628),(1133,136905573990569),(1134,819750799357165599),(1135,102265051004955),(1136,14094540954),(1137,851278746333962378),(1138,10551929440923711389721),(1139,1094498968359362743),(1140,14765629585),(1141,4612231017210527285304),(1142,1099011915513651410),(1143,13758603409),(1144,1053963273178284226),(1145,810743601982406702),(1146,13356005721448725102666),(1147,1026940025743884441),(1148,134702725243050),(1149,86441664356061815668711446),(1150,702645114417455128),(1151,1544765462205054998),(1153,4722789838828884672534),(1154,16712106137),(1155,27918336094),(1156,25569525854),(1157,13208413754460270772294),(1158,4722929496601989464156),(1160,3514711),(1161,1026942224498704541),(1162,118761215697041),(1163,102816485294234),(1164,103366442352689),(1165,38690090763120168722120729),(1166,139104060407995),(1167,819734302320672799),(1169,10737885233),(1170,12617973913),(1171,3039519),(1172,1950088878576943126),(1173,1121523865061089449),(1175,15906521293),(1176,100617260703910),(1177,8929251073351306870944),(1178,15906570445),(1179,1121529913046130869),(1180,1121523865061335251),(1181,136901479940246),(1182,1139547611231781084),(1183,10737918001),(1184,12147990681),(1185,623997044361407791257462669479),(1187,102816283861146),(1188,100065222246431),(1189,9298276039463033012434),(1190,129206710657163),(1191,11437373169657520209951),(1192,1139544860908757171),(1193,128657626120396),(1194,11611119761),(1195,9335151509363786055874),(1196,132503500488849),(1197,12617777209),(1198,1094478076094660755),(1199,101167217770653),(1200,13872496542763753201720),(1201,851280396406726710),(1202,10551929440373620023313),(1203,544755278406032920444406988938),(1204,873796744135131270),(1205,2535581007851665260734022372622370),(1206,124525262923408076350095440),(1207,8855265913380808163472),(1208,12349341757),(1209,132503701921952),(1210,9298280542513306984628),(1211,9335169527061367455956),(1212,103366642786331),(1213,12064467880474358923270),(1214,8966135548799832473746),(1215,1080994218401956011),(1216,132503768924305),(1217,1139544311555596466),(1218,1117027411990913211),(1219,15369437304),(1220,1080966175620202523),(1221,139100771664026),(1222,1135043461982617789),(1223,8929066404872709161106),(1224,4722789847626051567654),(1225,11437499272096421175334),(1226,132503702012077),(1227,1121530462130905249),(1228,1058470171004715162),(1229,8929133961614824980619),(1230,623997044361407791257462661287),(1231,1139531665762648237),(1232,114852675792886373922201660),(1233,13651113095330943262770),(1234,12483428410),(1235,1080943082922958895),(1237,9664323631),(1238,1179695),(1239,9335169527061367193780),(1240,13577366650333306880080),(1241,111225898279992691517685777),(1242,1425552),(1243,9335133468024087371936),(1244,102816753819818),(1245,76473487157030168680571050),(1246,101716571013289),(1247,102264245534767),(1249,923341288442667156),(1250,1121521663957368967),(1251,1135040155125456974),(1252,73148645725928042867335277),(1253,9298248963432396005392),(1254,1974499),(1255,1139547611231781052),(1256,819711762869313590),(1257,8486321992267675230262),(1258,102816686710944),(1259,9335151511563211866284),(1260,626471413208682846405227020459),(1261,9187577558973266985127),(1262,878300895263449260),(1263,102816485294240),(1264,136901010202784),(1265,1053911039865626654),(1267,990907380434223279),(1268,6789226075725338370219),(1269,13577348635934797389872),(1270,9335115476166841483452),(1271,1139547607473193129),(1272,8892357585203820658882),(1273,9335151504963860447420),(1274,1035926881885814886),(1275,103916131229862),(1276,109412398870107956040917039),(1277,1116992773347287094),(1278,74959009283906837427200087),(1279,100616656650385),(1280,100617059377312),(1281,131955691233424),(1282,1103483076057931942),(1283,6752296552731908432018),(1284,139100570378413),(1285,8929061902373466046630),(1286,8965946382771740352687),(1287,941344690761965702),(1288,103915124400158),(1289,842273747780362407),(1291,16174948399),(1292,101716369276958),(1293,16711647385),(1294,1085467577835462710),(1295,14765629487),(1296,819754100107386934),(1297,1026927378407071898),(1298,564564738694185799157019934888),(1299,9150427333757626589336),(1300,9298276039463032750258),(1301,108203104088588605979025455),(1302,9150431837357253959832),(1303,139100503318704),(1304,103366375415984),(1305,9187577552374452469943),(1306,833266548055834670),(1307,75264635363083714307678375),(1309,75264635363083714307678358),(1310,10804772880),(1311,725141667850084382),(1312,247605237042488134778759692312),(1313,9298276032309361516649),(1316,114852565094406981989916701),(1317,9150675058121249792105),(1318,1035926882221416550),(1319,8486335540454650929254),(1320,1116991675178483832),(1321,833266548257185912),(1322,1135040155125456982),(1323,103366643605651),(1324,1053945129424298158),(1325,16980476091),(1326,76171477315281164759933111),(1327,139100503318688),(1329,12617973905),(1331,1000293334364073782189368819741),(1332,73450729886136926427553966),(1333,76171477310752275358351477),(1334,56826413437437686773571757),(1335,124806650757288),(1336,8412557571359201657000),(1337,1026919682631073959),(1338,8412526040113757872262),(1339,1089950282312196177),(1340,1067478468093370536),(1341,931007080798546810400097894478),(1342,9150404784419448447030),(1343,1135043461780512798),(1344,136901815558313),(1345,9187451429043555442858),(1346,113643749955257346237980728),(1347,842274296126644254),(1348,8412557571359201697937),(1349,1094478076094898346),(1350,842270998262898835),(1352,1094498966681591986),(1353,9335169510015715664027),(1354,5132063722038993922395282962063532),(1355,136903225057464),(1356,1049434931854647462),(1357,1121515614361501830),(1358,1080943078694838302),(1359,1040432681274720431),(1360,69823878640316744065187990),(1361,842274297401966763),(1362,36574286196931022201479193),(1363,4612231017210527318076),(1364,1121529364296949929),(1365,708130115437997659825648148505),(1367,11812544665),(1368,11437499272096421175318),(1369,1053941280395296874),(1370,1026919682631098536),(1372,98967590600782),(1373,1035927975088218151),(1374,1139547611231748280),(1375,837748700830187567),(1376,136349106503727),(1377,233104854622302),(1378,3245495058168374818844004605214780),(1379,1139544311555645621),(1380,11437247068317056942099),(1381,16711983320),(1382,103365838373009),(1384,103365704155281),(1385,37783101309054662545375249),(1386,9664380975),(1387,11678122070),(1390,1914089222441812010),(1391,73146875104243433854066857),(1392,134156727500947),(1393,136905573728409),(1395,4612194984015730294826),(1396,3383424),(1397,3121280),(1398,576529479565672508),(1400,11744968790),(1401,9187505490382368030880),(1402,8412688191692320538769),(1403,103915124400214),(1404,833264898654019670),(1405,1139547611231649980),(1406,9335079443522135802001),(1407,1139512971044724822),(1408,12617973917),(1409,96217804775510),(1410,576493741612089370),(1411,38689869402176441069002778),(1412,96768768688167),(1413,7626810005901326202649757012918300),(1414,846775147981701206),(1415,12617949337),(1416,136347495292959),(1418,128649974374431),(1419,108202661326189092844003375),(1420,1080943082922696735),(1421,1134986279256449055),(1423,1089950282311917599),(1424,133050571571231),(1425,1116971880478531615),(1426,12214255663),(1429,83566038081560),(1430,16241279023),(1431,138546787246127),(1432,9335079424828491792552),(1433,134156727894211),(1434,98967590600751),(1435,131948912173103),(1436,579424854094094047977850372264),(1437,8412544060560386654376),(1438,657601420891381791),(1439,38689094481283963267817494),(1440,12482723887),(1441,460560847443916279875576782870),(1442,9150666034432407961744),(1443,102266259095610),(1444,8929264565456276480169),(1445,1139547609419653304),(1446,1116994972370542650),(1447,108202698242195238399959087),(1448,1094478076094881946),(1449,1135039063197065294),(1450,1134986279256711215),(1451,138548129792047),(1452,1080962878159519856),(1453,9003105606937009922230),(1454,1121529913448792245),(1455,1026919682966642856),(1456,11879653423),(1457,16107044911),(1458,16174686255),(1459,15704342575),(1460,1035907085978165295),(1462,139103456174248),(1465,1139544862251368629),(1467,1080963428250927248),(1468,132503500431505),(1469,138548129792079),(1470,16912613500),(1471,6862891436128740794384),(1473,8855473044873370263623),(1474,41875712504023942633178422346146103352),(1475,76471494908670757804802216),(1476,708157923277918343473653874719),(1480,132503433453728),(1482,8929075414271926919334),(1483,940910601334199732606021058620),(1485,6789212565475876470904),(1486,623996742129952822722942402616),(1487,626472924476817994559859818664),(1488,126450682683423),(1491,9298212957725321977899),(1492,2810231495336859307096779831862657025393279064),(1493,38690090848697360352739384),(1494,8486349051803691532462),(1495,9334894775594703487126),(1496,8855288428079671877744),(1497,8855504605810728960144),(1498,41875712474297663772867697827912548408),(1499,5111783787408652625982233968566452),(1500,69520208325863988654358696),(1504,63143441566239147381290725659529494588),(1506,1116971880478793759),(1507,136349106503711),(1508,38690238436166247341867100),(1512,41875712504025454196335364446480236638),(1515,1080949679992348697),(1516,9150666045427524239504),(1517,1116996623987441784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576199,get4 s2576199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1209bc53d0d41 0x13fc020415989ee 0x10ac40f88850726 0xf7c202830907e6) (w 0x8b40ac818d052e 0x27fc17d81851262 0x1f840a4814d0522 0x1060238033000e)) (q (w 0x4de56088a7026d 0x1e943d08a850f39 0x1634312863b026e 0x75c10581a10a1a) (w 0x1014215413783d2 0x113c2938a2502b3 0x4dc0fe815511b2 0xbdc17c82790526))) (q (q (w 0x1c26487e114be 0x1040eb80470066 0x7662028828826f 0x158c32388390935) (w 0x2ad406188b90a06 0x4dc1728b6d03b2 0x297c01980070082 0xefa003c7e1008e)) (q (w 0x76406188b9080a 0x21745c889cd02aa 0x1f840238a5f000e 0x7dc03040078066) (w 0x10615881e68067 0xba4030816504e2 0xbd40a4814b0252 0xce14880070066)))) (q (q (q (w 0x1f92023c4cd00c1 0x1f9209bc9eb0c52 0x281c13941d98c7a 0xa5e4f4808b04e2) (w 0x4de24f850f026d 0x1a0a182cba9052d 0x16c3c6430980b6 0x18744f543118cf2)) (q (w 0x1a9c199c433093e 0x1e721abc69d0d46 0xf443d387a30666 0xf44350433386ae) (w 0x11dc52643578f42 0x65c435883d0737 0x2a41ab81e90666 0x1c0fa82f1060a))) (q (q (w 0x292a182c58d0c4a 0x1a72199c605176a 0x1a9a1d2c79d07a2 0x29541e886a30a1e) (w 0xccc1d284670a82 0xbd413c83fd884e 0xcc2c6863b060a 0xc16003812f00c2)) (q (w 0xbd44218a71052d 0x29b40e642978f6e 0x184182829705e2 0x7360978033000e) (w 0x1d8c3af83d1026d 0x1a443ac87690eca 0x37447241378ec2 0x127c52a86ed0d4e))))) (q (q (q (q (w 0x2f0214bc9eb0fea 0x1f32182c7c50596 0x27ac3fa82971392 0x1e9a14bcb0b060a) (w 0x27ac24f830590c6 0xa5e14b80a9074a 0x1a844c488e50dcd 0x19242c482970f42)) (q (w 0x16343ff86250c76 0x18ec1fe4137826e 0x7a417a82790b1a 0x2bc59f4297826e) (w 0x109e37586c907fb 0x11063d286a50ece 0x4a408a81cd052e 0xca43ab41cd825e))) (q (q (w 0x1f9431d8601078e 0x1d7c02783d10a1e 0x1d643b487650ec6 0x29ea027c7670d22) (w 0x272c312863b1366 0xa5e23387f50b1a 0x12c414b83110dc5 0x1a8c52486a68623)) (q (w 0xb2c5cb44438d0a 0x110c1e887a70d76 0x136c1bf842507f2 0x119c2c686250c92) (w 0xe941ab846f8796 0x182188c04f0622 0x1a921abc0070996 0x732213c7a5084e)))) (q (q (q (w 0x133423a41cd86ae 0x7360038131039a 0x193c3f187e513e9 0x1a2c24f83d10ab6) (w 0x1c14535871b16b2 0xb0c16982d51566 0x1fbc28781d886af 0x1d943b1875f093e)) (q (w 0x7663b087590ed2 0x172c1448aab14fd 0x272c12181f10b3e 0x111c585817f14aa) (w 0x163431d83330fea 0x119c3ee87ff0b12 0x242a0bfc6570c2e 0x1a8c47d84330782))) (q (q (w 0xa261e886850d0e 0xa2452a89a10f4d 0x1634324817f0152 0x1ffc2c486570c2e) (w 0x1b9c55586c488eb 0x11d43d084778d42 0x1ffc32485891782 0xd5c09b81d90b1a)) (q (w 0x2cfc3b341378586 0x1a9437580af17b6 0x4de09b87a50d92 0xb4c16a84cb11e5) (w 0x1f0441a869c83b3 0x5fc38487730f8a 0x5fe2c6863b1616 0x197c343805b1711)))))) (q (q (q (q (q (w 0xf544b5447587a2 0x15040f9828507a6 0x1e9c33a86990ab6 0x11d43ee87db14aa) (w 0x16240bf83a508ce 0x1ffc31d86490c2e 0x5fe027858d0cae 0x1a844c4859d0dcd)) (q (w 0xc440bf81f38f42 0x4dc0ec804f084e 0x4c4023804f8586 0xcc0e68129025e) (w 0xce08a800704b6 0xcc09bc4c700c1 0x1c09b4033800e 0xf44165868482ff))) (q (q (w 0xb2c3ac41cd8fde 0x2f6a0e6c1cd0d76 0x2e120ecc4cb06ae 0x7d40fb8279051a) (w 0xc4614682f6850b 0x182213c29317a1 0xf44404448f800e 0x20f43458b590e0a)) (q (w 0xa345298a4f1566 0x7a417b84cb04f2 0x7dc0ec81f503ee 0x11c0198007091e) (w 0x15ec4f54047800e 0x29342658ab3093e 0x7dc5ac82c303d2 0x29ac26681cb05a6)))) (q (q (q (w 0x20f424781f717b6 0xa4c17b81cb05a6 0x11e0198007008e 0x294426684cb06ad) (w 0xb541498291146a 0x11c45982f905f6 0x1762023c033000e 0x10a43e787d307f2)) (q (w 0x1b8a0ecc3cb08de 0xa5c1abc6c1022e 0x7e402788fd17ae 0xa1417b825b03ee) (w 0x7a40038061099a 0x1fbc5cb446f8066 0xf2c21483f903b2 0x7a423783a51212))) (q (q (w 0x133414282f70586 0xcc003804700c2 0x1a0408e804e83b3 0x96c0ec86c90d4a) (w 0xa1417b81f903ee 0xcc0038061099a 0x29445358aa4809f 0x2bdc526868b16b2)) (q (w 0xa1417b804f05be 0x18426681f503ee 0x240a027c033000e 0x1b9c4c481d98232) (w 0xa1614b86c50cfa 0x3562168a0f01a9 0x19e4371886703b1 0x3541e582850d82))))) (q (q (q (q (w 0x95400f80a5017a 0x7e40fb81e905d2 0x2f614982f703ea 0x29345358ac507d5) (w 0x2f416f8bb1107a 0x18426681f503ee 0xbdc1618007008e 0x2f6019804f0526)) (q (w 0x2943758119167d 0x1a0416f801f0d92 0xbdc05e83e714a2 0x7d402780c50526) (w 0xcc12d81f703f2 0x7e003804700c2 0x110a027c3331739 0x24245cb87ef07a2))) (q (q (w 0x13c1e5842907f2 0xebc4f340bd8586 0x230c21488d107ca 0x132c3e5889907f2) (w 0x1f643e8858d0c92 0x109c17180bd0f06 0x22cc003804700c2 0xa4c13c82f90586)) (q (w 0x1334019801f05f6 0x1c09b800700c2 0x28a45098360803f 0x8ac030864514ba) (w 0x17f41fe888e8067 0x283437c87050d16 0xbc408a8129008f 0xcc03081f503ee)))) (q (q (q (w 0x2f60978007003e 0x73431686551131 0x2a418280d58796 0x1b8a0e6cbab08ce) (w 0x1d7c34e86c11556 0x11dc3b141d98f3a 0x2aac37542558f42 0x1e9435287670d92)) (q (w 0x76412a81cd04b7 0x16343ff86490b12 0xbd413c82930252 0x1c01980610996) (w 0x2f600f80bd022a 0xd8c142c3870bbd 0x18b214bc1f10286 0x19b4182c4d700da))) (q (q (w 0x135a199c6910ec2 0x198c44c862d052e 0x1b0a14bc4470dca 0x18945558661060a) (w 0x1ffc2c4858d0c76 0x1e7c182867486c7 0x1894143829706c6 0xa5e2c686490c76)) (q (w 0x127c316806d13d5 0xccc14b865f0d3e 0x163431d86250a2e 0x185c23387dd0fb6) (w 0x2eac3fa82430cae 0x1da455586ec80db 0x90e3d386cb0d4e 0x119c03680d50151))))))) (q (q (q (q (q (q (w 0x76412a824304b6 0x19242c481290262 0x184265858d0ffe 0x7c08a80070066) (w 0x133409780bd0586 0x87a036c00700c2 0x1ea452780bd91ae 0x7dc0fa804681ab)) (q (w 0xcc030806d05f6 0xd7a023c01f000e 0x1cb410f87f30372 0x1dcc3d4875f0d82) (w 0x11c428c85170e12 0x15142a18bab08e6 0x11c13c828d0522 0x1634324863b088e))) (q (q (w 0x90e00f80070066 0x234437e83af07c9 0x156c1fc850d0852 0x1b2424f82cb0fe6) (w 0xe9214bc7670f96 0x11c1218279039a 0x192403684cb052e 0x18448385d10b1a)) (q (w 0x90e00f80070066 0x1f1402382790399 0x192426582430fb2 0x1c01980610b1a) (w 0xe6c5594243803e 0x7a40fb81f505be 0x352182c2fb05ee 0x356148828d04f2)))) (q (q (q (w 0x2a4216837f0c59 0x3542338bab0796 0x1c030830504f2 0xffa06ac58d0c4a) (w 0xbec17b81f703ea 0xa4452980bc8667 0x1edc1998279051a 0xbdc16f883c817b)) (q (w 0xf44302827905f6 0x3543d386a71486 0x132c12180bd817a 0x356036800700c2) (w 0x6e423684a106ed 0x87c2a285190a2e 0x9e41468291114e 0x192431d86c5008e))) (q (q (w 0x1ec43bd87110b1a 0x1f1c3b187bf0fa6 0x1c01980610996 0x1f4435083d1003e) (w 0x2d62023c0d50f42 0xbdc0fb81f505be 0xb8c418424385f6 0xa34148821f05c7)) (q (w 0x11c121c24304f2 0x1c03080d50f62 0x51c174404780da 0x7a40fc81f5007a) (w 0x18403682fb05ee 0xf600f80070066 0x19e423983ef02c5 0x151428b81b903a2))))) (q (q (q (q (w 0x229c10f82f9023a 0x293c34e86c1074a 0x7343ce87a90ebe 0x18ec03684cb052e) (w 0x241c2e8858d0c92 0x7c003803300c2 0xa441468279008e 0x7343e240d5807a)) (q (w 0x192426580d50fb2 0x1c01980610b1a 0xf601e8279003e 0xf406acbd70d41) (w 0x1b405e803d808e 0x11e00380610996 0xf402387b10485 0xf6036800700c2))) (q (q (w 0xbec17b81530c11 0x21bc18240478526 0x2d6452882e91586 0x7dc0fa8047107a) (w 0xf414982fb05ee 0x184265806d099a 0x5fc00f80070066 0x7e02d8678800f)) (q (w 0x2c02019c05b0cf5 0xfec2ac403d85be 0xe1414240478a2e 0x16c33e406d8286) (w 0x51e09884b0817b 0x2b7a0b1c1310929 0x1f8437d417f8296 0x73609889aa8373)))) (q (q (q (w 0x2d220e8cb630e61 0x374155421f8522 0xa344af42438596 0x52c1488626850b) (w 0xae40f0886a852f 0x29e413442b985b2 0x81c5188291135e 0x132c16c88450572)) (q (w 0x2e1a15cc007091e 0x260c0f281a51262 0x132c1158a8b0c72 0xb6424784c70572) (w 0x47433142b9800e 0xc1625a88fd0d52 0x1a2c2fe8117111d 0x2362199c30503fa))) (q (q (w 0x1a2a1afc50d05de 0x223c2fe86f91556 0x1f921b1c2e10826 0xbd432b87e306be) (w 0x954504817f06c6 0x454097812903b2 0x84a1afc7ff0b12 0x26cc1e9890b0156)) (q (w 0x19d434c843311f6 0xa243d186dd0d76 0xd7c5a680a90672 0x27ac26d844506ca) (w 0x119c1b182f503d2 0x4c412a825b03b2 0x28240bf8129025e 0x162408a848f000e)))))) (q (q (q (q (q (w 0x21bc32b86170ffe 0x7620bfc2b90cb2 0x84e12a825b1756 0x29c029897b0659) (w 0xf54485805b0156 0x19d434c843311f6 0xa243d186dd0d76 0x2d3405487db0fba)) (q (w 0x96c0ec821308ce 0xa4c094813104aa 0x162430b817f04f2 0x45415c87ff0cae) (w 0x29e5c486da80a7 0x14e24784cb00a5 0x1fd4194850d0911 0x244422081d9014e))) (q (q (w 0x7cc09087ff0b12 0x4bc0948639022a 0x123c02984cb0262 0x162423a40538572) (w 0x14c09087ff0882 0x454094812f0262 0x7dc17d40538572 0x25b41bf81588153)) (q (w 0x1942055c4670b1a 0xdfc14982fb03d2 0xf2c1e8842d0d16 0x29444fa84670156) (w 0x20cc5008b590e0a 0x123c003805314be 0x2ae09889a480a7 0x48637188fb0d81)))) (q (q (q (w 0x2e4452f885d1669 0x14c00380610372 0x1b92029c053098e 0x10141f640338066) (w 0x7661728ad082ff 0x10ac17c84e50add 0x123a0f9c41505ce 0x2ad2109c053099a)) (q (w 0x22bc45f4255834a 0x8a409e425b8456 0x79a144c2bf057a 0x1c2c28542b984da) (w 0x1cd4144435f845a 0xd8e12689508513 0x1782049c0910125 0x4a40f943658732))) (q (q (w 0x19dc02e878a83e7 0xc5c257895686ef 0x2c076899a870b 0xe661aa83ec870f) (w 0xfca1b6c31d06d9 0x254a1cdc35501da 0x133407f43998732 0xf9e02c888e87a7)) (q (w 0x254a0cac1950be5 0x1a5a1f7c31d073a 0x25c01343fb87a2 0xd6a013c0c70192) (w 0x21d43fc409786d2 0xc8a063c2fb05f2 0xfba064c7b10efa 0x4c4be43fd914a))))) (q (q (q (q (w 0x222a1ffc30d0616 0x1f4a209cab110a2 0x1982213c5770ae6 0x15d43e8444180b6) (w 0x16c33b44438ae6 0x1ffa222c78b0dc2 0xb7c08844478836 0x11be49f889888db)) (q (w 0x226a23ac06b01fd 0x131c23a446f88de 0x11de10289e088eb 0x122620d89ad026d) (w 0x992247c38f0859 0x1b9a24ac28102b6 0x22ac4f0449b93c6 0x4c45bd44a18542))) (q (q (w 0x12d621387d8895f 0x2a2269c1f713c1 0xe3c48a40a9853e 0x106c413811289af) (w 0x1e542bb879089ef 0x1f2c2bb87c689ff 0x1bac2bb86e68a0f 0x123e098848e8a2f)) (q (w 0x146e3e185770f7d 0x278228fc5990c71 0x110c25a45278406 0x1ae408b86968887) (w 0x89c0d280c2896b 0x4f229ec2bf057a 0x106c5a345598356 0x158e20d86568abf)))) (q (q (q (w 0x1822bdc20d0a15 0x289a030c41b166e 0x163616c89d70e2e 0x30a2ccc91f0da5) (w 0x62c0b0459d83ee 0x16ae5378b9e8b3f 0x44a2d6c9c70f29 0x106c1e141138836)) (q (w 0xf1e20d83c68787 0xf121e4c41b0791 0x106c1be43c58836 0x16ee20d88ea86fb) (w 0x20022dec41b11f5 0x106c48d45cb8836 0x17c620d87e88bc3 0x241a2b8c41b0ae1))) (q (q (w 0x106c32c45f38836 0xabe20d82ae8c13 0x18b2305c41b1205 0x106c19f46158836) (w 0x2d620d80b4867f 0x243230cc41b0fe9 0x106c553461d8836 0x18a620d8ad28c4f)) (q (w 0x2b9a316c41b1585 0x106c315463d8836 0x38620d80e08c57 0x2c1a31fc41b1321) (w 0x106c027464f8836 0x194620d8baa809f 0xd9a329c41b1791 0x106c09b43678836)))))))) (q (q (q (q (q (q (q (w 0x181620d8604826f 0xbfa32ac41b1685 0x106c10942ff8836 0x1e20d80068427) (w 0x482029c41b00a5 0x1fec08941218836 0x1e4c0988b1e8837 0x11fc33446578dd2)) (q (w 0x197659687328cb3 0x1c9432c465f898e 0x10840a5847f0542 0x19a60e1854e8ccb) (w 0xf1a337c30d1665 0x273428046779222 0x151c0ca86d28cff 0xe441bb88bc832b))) (q (q (w 0xc06226830086ef 0xbc44e284b909d1 0xc04450839b027e 0x152c40583770856) (w 0xdde47f83c48603 0x92c5cd82d50461 0x153c23f84df05ea 0x2282118c53b0602)) (q (w 0x8c414a886d143e 0x140c04a84c7095a 0xf74337867f139a 0xc061128b9a8463) (w 0x108e270842305f5 0x108c25cc7e10855 0x15241ee84c7095a 0x285c07f42318462)))) (q (q (q (w 0x8c611884c7084a 0x137411883d70849 0x8c429183d70a9a 0xeec27442318cbe) (w 0x1222211c1490316 0x1f844b94489891e 0x229444981551042 0x170432c8acb080e)) (q (w 0x8c424484c701fe 0x233c06144898cbe 0x19bc28585250a92 0x107c1ee83b50616) (w 0x28740588376895b 0x9e414a8395041a 0x1e6c34d850309d2 0x112c226886d10ca))) (q (q (w 0x11dc2568153089e 0x107c1f0841d139a 0x197c11884890796 0x13a410485f48463) (w 0xdde225844d0f16 0xbe42a581d309d1 0x19a2225c1ff119e 0xa7445982f709be)) (q (w 0xddc1da844b02aa 0x19941ee841f083a 0x131c07f823109d6 0x1dac03586d882ab) (w 0x2b2c1f188a506ef 0x8c4275842102aa 0x254a0aac4c701fe 0x109418e84dd1272))))) (q (q (q (q (w 0x207c2618acb13e2 0xf5c50f843c876b 0x131c07f8155076a 0x55611884eb0986) (w 0xed633c805b0dc5 0x1c6a1f1c7e1026d 0xa74225cb590aea 0xa743ef44898542)) (q (w 0x1ba2256c20705b2 0xa7412a44dd9642 0x1e2c10389ef095a 0x69438244df8f2e) (w 0x81c4f784ad053a 0x211412a44e18f4e 0xb644f784ad053a 0x2dec26f4255840e))) (q (q (w 0x12c412a81310aea 0x2362256c3e30262 0x2df426fc52105b2 0xf8c09884b10aea) (w 0x15d425844ad895a 0x15d440a44b196fa 0x2d64006801108b6 0x7d42d88b9b156a)) (q (w 0xbbc15d454d83ee 0x133424245f5895a 0x154432cc54f07ba 0xf8c25682f103ee) (w 0x9340f085f48ccb 0x14ec436854d0cca 0xbc625682f107c6 0x15420f7c1ef07a5)))) (q (q (q (w 0x79a256c28f140a 0x15360d580ed1146 0x79a2fac3f91131 0x3ec03b46658396) (w 0x1c40844077883a 0xd2403b40718856 0x1fec2b840779226 0x4262b384e881f7)) (q (w 0x1a334c8f7085d 0x8a454640078b86 0x17d616185f48cff 0x180631d8601078d) (w 0x229a1f2c3e51269 0x17407f46898a1e 0x1a4e30183c48d1b 0x109234dc3910611))) (q (q (w 0x26e43ef469f914a 0x6d402283868d83 0xe1e202843c808b 0x1ac363c4cb01fd) (w 0x105409384288dd3 0x1bee40887268def 0x5237ec4c30ef1 0x6ca00ac00f0026)) (q (w 0x4c417d4045808a 0xf4405783c48367 0x1c2e2ba87968e13 0xf2238ac3dd0909) (w 0xb744cf47259222 0x1cae4d580fe8e4f 0x1102142c1290509 0x45c36e472d8262)))))) (q (q (q (q (q (w 0xbec14987318d32 0x43413782090d76 0xa7c3984293822a 0xb5c38287318d76) (w 0xd644c088b305f6 0xa4e14981150412 0x43408b80070d31 0x1e843d385750d76)) (q (w 0x4541378aff0dba 0x1dc20740078526 0x21dc3cd876f00e2 0x94436e81170d76) (w 0xbdc14d86991166 0x1c608a800705a6 0xbe417d82d70e61 0xd6403887050406))) (q (q (w 0x2b5a003c115000e 0x1b72038c0071606 0x19d403886bb0232 0x46c36e4071800e) (w 0x1c33a80710d32 0x1f7c0e789ce800f 0x1e9c14e870516be 0x1e6c2bb85750f4a)) (q (w 0xafa038c18b021a 0x93c394407785ae 0x9be14e8b5c84a3 0xa4e16982d50e09) (w 0x2bb2394c6210c11 0x1434398c49f0aea 0x19d402d86dc8e67 0x1d6626684b28e6b)))) (q (q (q (w 0x1e9a3b2c29305ed 0x80c3b24773923a 0x8d23b2c13105f6 0xf7c26b4777812a) (w 0x1dee096881b09af 0x7140e789cf0d81 0x1ea614d8af8838b 0x1e941b885bb0ee5)) (q (w 0x10ac1e583e111ee 0x4bc3cd876f0852 0x1e941618a1a8ee7 0x1682367c6cf1132) (w 0xb6441989b71436 0xfe43b947ab825e 0x13443d587a70d9e 0x654367c4eb0f3e))) (q (q (w 0x12cc3a0810d04ca 0x2ba432485630b0a 0x1eae4bc82668ee7 0x1b740ca86bb019a) (w 0xbdc58781290d32 0x1d040fb88370e0a 0x43442181d7054e 0x13b412e88f48f7b)) (q (w 0x127c44c855b07f2 0x99c3d280d709c2 0x65435d8283019a 0x4a416186990dba) (w 0x1ef417d82f5025e 0x1624324877304f2 0x111c57485850c42 0x12cc3a085630c12))))) (q (q (q (q (w 0x9763cf84eb021a 0x1384178807105ed 0x15dc3d387a505b2 0x1c608684b30aea) (w 0xc8a12ec4eb04ba 0x4c447483ef11a2 0x15413d822087df 0x334132826701b6)) (q (w 0xfbc33a86dd032a 0x1624324889907f2 0x158c2238ae90b0a 0x1aec55785750d32) (w 0xb6416b82930f4e 0x1db43b782c3106e 0x75c153879b0e82 0x43425987a30f3e))) (q (q (w 0x16143d5405584ba 0x13862ba85630c16 0x1e9428685770fcd 0x1d643ce84d10b1a) (w 0x65427087a70d32 0x1d0402a86dd025e 0x1e9c26f810d000e 0x4bc36e819509c2)) (q (w 0x4343d18741000e 0x2d7a270c05504ba 0xbe415d818b1522 0x1542708b0d05ee) (w 0x9743d187590c72 0x132c08684b30f36 0x106c32140558966 0x9e43d48541032a)))) (q (q (q (w 0x119c55a81f705ea 0x1e9428685290aee 0x1e6c003885513ae 0x18e43ce86dd09a2) (w 0xaec0d286070eb2 0x249212ec4b3021a 0x15d430581950f52 0xaec0d2825d0f4e)) (q (w 0x1b7408684b3000e 0x106e2f381e684bb 0x97415b8091044e 0x434259879b0ede) (w 0x97606b805502ae 0x19240ca825f0d9d 0x1e8c0388ae90c16 0x1d0400386dd04ba))) (q (q (w 0x181c02a810d0966 0x6542e5405581ae 0x1e9413c87a90aee 0x14f40fb8a8105ea) (w 0xaf4106879b0e82 0x12cc02a82bf034a 0x2a0455a425d821a 0x6944eb824d0b42)) (q (w 0x127c1d3848c84bf 0x1824310825f0f4e 0x65c12e87a300e2 0x1e6c02a82bd057e) (w 0x1e7c08684b309a2 0x1d9439a40558c0e 0x43402a82930542 0x7c403640718f0e))))))) (q (q (q (q (q (q (w 0x19d423389eb0c2a 0x14643ac83ef0f3a 0x156c02383f914aa 0x2ba443786491132) (w 0x127c03887a50c12 0x1e9c35d81790aea 0xb0c16c82d70526 0x1e64303879f00aa)) (q (w 0x1e6c3b6876f0e06 0x18ea023caf1021a 0xa0c2f8405595d2 0x11e02384b280db) (w 0x1c615e83e90a15 0x1baa086c12f0329 0x4c42cc425d90ae 0xc8c45286ee84bf))) (q (q (w 0xe9e45284288527 0x1d3c2bb88830e8d 0xbdc0c58b5e8967 0x19dc22344e185f2) (w 0x18722c6c32909db 0xe3445245998a1e 0xfb402183f0871b 0xb34167857c8087)) (q (w 0x181e07685e88b43 0x29c45ac824f04e5 0x187616a81650f62 0x18740b6877d0511) (w 0x190c04886068c87 0xa54221409182da 0x6940fa82688c0f 0x9a4048827284d3)))) (q (q (q (w 0x3ac2f440918c3a 0x1ec40488a71109a 0x5b4321861d02ca 0x22e0ef808a8123) (w 0x84a0efc09104e9 0xb643034269852a 0x77e0ef826984d2 0xc3be80ed0511)) (q (w 0x2a4c0bf41df83be 0x12ec0e488cd06b6 0xa444d784cb16b2 0x84c221820705b2) (w 0x8a42f381df117e 0x1df43d880910446 0x24413b80911276 0xa341488b588123))) (q (q (w 0x69413482ba82ff 0x5fe048826b02fe 0x133402982d90885 0x1ec43be841a80a7) (w 0x88c13681df8576 0x24433f80530576 0x1cbc31c88e680a7 0x6ac0d6836102de)) (q (w 0x8a415b83b084d3 0x6ac13481e504e2 0x5fc0488053035a 0x22c12b8b5880a7) (w 0x17a41388165146e 0x210c048877d12d2 0x2a02045c17f00a6 0x88c53885e70082))))) (q (q (q (q (w 0x22c002802104e2 0x2443d8877d1086 0x28da020c05302fe 0xecc1cc408b84ae) (w 0x1040d584cb1316 0x70c13882b30446 0x153a0e1c17f06c2 0x1040d581c31532)) (q (w 0x29c20e1c17f00a6 0x6ac3d881c30cca 0x70e0bf82710082 0x70c0d5800b03bd) (w 0x5fc13882230082 0x2442a680408387 0x72c0458b5883bf 0x594029817f03be))) (q (q (w 0x1040d582bb0386 0x1060e1809104da 0xeea029c7290921 0x15c2045c1d30ace) (w 0xf0441d40919252 0x70e10b82ae82ff 0xa5422a813b05f5 0x77e40982428277)) (q (w 0x1f52121c21710fa 0x15d42b987cf0462 0xa2619a832c84d3 0x2c075871307ed) (w 0xbdc12484e0855f 0xe6657180be86c3 0x121418c83470a6d 0xeee111822b0e46)))) (q (q (q (w 0x8a42ee8b3d0de1 0x106e15b88928783 0x210c2ce4491827e 0x88c1e0849103ce) (w 0x8a4311826d04d6 0x133403586f08783 0xebc2a844918e02 0x79a1d1c3b30746)) (q (w 0xfc21d9c5e71546 0xe8c1598483114a 0x81c17a8b9b12ea 0x24436853b007e) (w 0xf04114822304d6 0xecc4da43a38456 0xf0411482230012 0x9ac4368a8904da))) (q (q (w 0x49c579426b8746 0x1c9a136c91311de 0xc05f43a38822 0x2fe2e1822904d6) (w 0x1c8a135c3d71695 0x26721d9c29908fe 0xa641d982751542 0x2fc111822b0186)) (q (w 0xa544c38b3a8447 0x167c50543b38a76 0x83458243c1830a 0x2bd223fc0a504e6) (w 0x21dc55a44839596 0x7e417d4537830e 0x2c41e3454d8262 0x115416c813a8acf)))))) (q (q (q (q (q (w 0x210c0b28a708277 0x1e3a2cec27504e6 0x132c3c887970e62 0x7d450482f50586) (w 0x594286824d1736 0x14ec13a82731476 0x28da2cfc213052a 0x1e3c15c80790e66)) (q (w 0x1e5c16181c70996 0xa540fa8a0905ea 0xae63c8859f0426 0x2ae412b81e31461) (w 0x84c14a8165146e 0x93432c41e38572 0x21b40fb85e7095a 0x1e4046876b052a))) (q (q (w 0x4a417445c38426 0xe5434985628c0f 0x14843c383cb0a02 0x132c31c86070b52) (w 0x133417a89f7172a 0xae40f185c305f6 0x167c0528213052a 0x1d8c2de86e683c7)) (q (w 0x29d215cc1150d8a 0x167e4ff82fb0396 0xbec5ca81cb0601 0xa5429d89ff08aa) (w 0x148438b430180f2 0x77e0ef85bc8b87 0x2e6a303c1cb1735 0x4c44ff81d914be)))) (q (q (q (w 0xbec0c2896e8c3b 0x27fc12586068c47 0xa5429d845505f6 0x78e0f189b48c0f) (w 0x95c519840311d1 0xbec4ff81cb1572 0x1dac0f1813108aa 0x78e109829510da)) (q (w 0x167e52f859f08a9 0x1e442ba87970262 0x167a321c29510da 0x190a2cfc29510da) (w 0xa5403c82730042 0x15dc528402183c6 0x297c0ec864396b2 0x1966221813113fe))) (q (q (w 0x199617281fd0bfd 0x196401081310c0d 0x5944da402183c6 0xa4401082750c0f) (w 0x19de01086068ceb 0x1b6c46f86ad0b79 0xb0c17387570d72 0x63c17d82f5022a)) (q (w 0x1e4505820d157a 0x52c33a80a50cee 0x1c2c3c845bd8522 0x13fc0f185bd0ceb) (w 0x13fc0f145bd83c6 0x83405281de8cef 0x1a4e14a807904ea 0x2dca010c0211369))))) (q (q (q (q (w 0x282455c86998a5a 0x16f401084cb052a 0xd1c26040218cee 0x8942e0826f00f2) (w 0x78c0108674844b 0x78e2b98b228043 0x78a260c25d1636 0x97458d825d0262)) (q (w 0x27dc17b45bd8262 0x15cc38d4677851a 0x1f5a367ca510d5b 0x297c55c426984d2) (w 0x6e45c8885d0ddf 0x15cc3ca41b98042 0x2ae2380c2130de3 0x115417d82c503fe))) (q (q (w 0x1c043f082951722 0x3fc01081b90f2e 0xb1623f860a8373 0x8601084c70371) (w 0x2eb4534821d0775 0x29d20dcc2950bfe 0x9c40b2816d1426 0x21b4421859d017e)) (q (w 0x13fc1094165852a 0xeee010816502db 0x2c6223fc1c90da1 0x9d22cecb230aee) (w 0xa5405fc079017e 0x4c41dd89b48e07 0x5b6010816d0276 0x2734262835f1535)))) (q (q (q (w 0x88c1398169098e 0x1c0c2cd886d0842 0xa54010816d0696 0x130c4278a5886bf) (w 0xd7c5548a7505a6 0x21b4381834b02d2 0xd2e0b68021052a 0xd7e16986ad17b5)) (q (w 0x2c6c1a581e30425 0xd2c109825d0262 0x5b407f80210956 0x1e5c1a5870083c7) (w 0x22344228b388777 0x26540f183bb05b2 0xeea0f1c16d0042 0x840f181fb040e))) (q (q (w 0x131c0b641e382da 0x5b42998ab88777 0x78e0f18291051a 0x3fc0f185bd0425) (w 0xc420f1c34b0776 0x25cc37786cf06be 0x8410981e31722 0x1c1a0f1c34b02da)) (q (w 0x28a44c2845b08fe 0x273452c85031172 0x78c11584c3098e 0x86010816d0696) (w 0x5b633f81c714ad 0x71c29b8a6f108d 0x93c0c3822b1192 0x5b424c88e683c7))))))))) (q (q (q (q (q (q (q (q (w 0x5b6005867f011e 0x9cc13b81e30ccd 0x118412d41e38456 0x9dc0f180930c8a) (w 0x5b6115800502da 0x12fc0f1c14f1375 0x14ac4f9422b92fe 0xedc499425b8632)) (q (w 0xa7c17942778852 0x148428043118406 0xc4609583108633 0x96a1a5c31d0811) (w 0xc7c1c2425b8642 0xdb61ba836c863f 0xc021bac5730d11 0xb641af43018276))) (q (q (w 0xe1642289ec86bf 0x7120c9c1930845 0x8ac25e41c58396 0xeee2ba86528457) (w 0x13ca181c30306c9 0x109c02743659596 0x9e08e8026809f 0x9d423180231255)) (q (w 0x8e23d816b0532 0x96a0b5c4890885 0xc4c18f425b862a 0xc7e2bb86508533) (w 0xc02204c5730b31 0xa3c38e44238b3e 0x13e29d804e851f 0x26aa213c47b0c71)))) (q (q (q (w 0x205a230c41f091e 0xbac27444639772 0x1184216834708c6 0x131407f80210116) (w 0x118e1098443052e 0xbe414681ff0d9d 0x11840ffc44305ee 0xa5e14b8463051b)) (q (w 0xe3420380ff0042 0x100c20087bb0646 0x101422185730f0a 0x15cc5be44618426) (w 0x110c44681ff0262 0x13a20ffc4050426 0x1c6c231c2050902 0x29640ff808b05aa))) (q (q (w 0x1e14191838d08c2 0x100c20085730f76 0x7fe10984050886 0x11865ed808b08c5) (w 0x84230888d0519 0x1edc191838d01fe 0x7fc3c184030802 0xa5c10984050886)) (q (w 0x1edc3c18323071a 0x100401080ff03fe 0x10142218403080e 0x101422184c70426) (w 0x101422184c30426 0x2f1412e41ff8426 0xa3610980210262 0x234421484c30525))))) (q (q (q (q (w 0x110c14683bf063a 0x1e0c3db81ff0426 0xa4e34d842a851b 0x110c14981310611) (w 0x84146857303fe 0xa342b986ed0426 0x15dc33e428d8426 0x8402d82938d02)) (q (w 0x8423a81310426 0xe241d788b4852f 0x56440f8829077e 0x188c19882708613) (w 0x20ac1488a010ad2 0xe4c501864306e2 0x297c46883090cb2 0x84c0ac881d0852))) (q (q (w 0x7fe0ff828d103e 0x198c28b84c70d19 0x84c0ff8131052e 0x15cc34041ff8042) (w 0x16c44742138d06 0x105c41d42718ac2 0x1b7437586e70dc6 0x1d9c2b98768851b)) (q (w 0xb644228b308523 0x1b242bb86c4852f 0x1d8c2bb8766863b 0x7fc14a83c086e3) (w 0x2af410f43898296 0x87e0ff829508f6 0xe221c6c3b303fd 0x297c1c68389843e)))) (q (q (q (w 0x79c26743b385f6 0x28cc0018299036e 0x234290866f0732 0x261c03c82751416) (w 0xe3410f82950a76 0x7fc2ff82e5145e 0x2824332872a811b 0xa660ff82950042)) (q (w 0xe2409886070119 0x2a7c20f83628733 0x9c407f85af051e 0x840988399135a) (w 0xa641ccc1ff052a 0xeca1e0c021095e 0x3fa1d9c1ff052a 0x19dc12b8a37165e))) (q (q (w 0x115446783b3102e 0x7fc14a80210782 0x2a6c2d743c18aea 0x2ebc0b4829714ae) (w 0x81c16c8299030a 0xf0405f813b095e 0x14ec4c380210aea 0xa6607881ff052a)) (q (w 0x58c01043c1828e 0x95c51b806082c7 0x233c1d988170cee 0xa641e0813b08aa) (w 0x7fc14a802101e2 0x1b2c2ba86c480c3 0xecc1c6828501e3 0x4ec17d88cf030a)))))) (q (q (q (q (q (w 0xa6603081ff052a 0x4c409484410d51 0xa6614c80610042 0x282c17a8bb3139d) (w 0x5241728a090cca 0x7fc3818295029e 0x52c266828e8783 0xe641d9444183fe)) (q (w 0x7fc14c87030782 0x269c2ba8b548733 0x8450080ff0767 0xe6407881290602) (w 0xa660ff829900c2 0xa1414c88cf0719 0x1841cc80f10252 0xf12030c1ff052a))) (q (q (w 0xde443842858606 0x1ac36e84ed0c12 0x8423281e900c2 0xf2c1258273014a) (w 0x94433b8a3701fe 0x72c1c6825710d2 0x7fc22a829505f6 0x24440ce82848533)) (q (w 0x111c31f832b064e 0x3243d0835d09da 0x1ebc38887630f9e 0x117407f89370532) (w 0xd1c05283cb07ae 0x9cc43489db146e 0x92c12b825102ae 0x184010838d0cee)))) (q (q (q (w 0xbec0e581e90276 0x3260ff8455052a 0x841e5858d16d1 0x280407f89ff15aa) (w 0x63c2a784fb0046 0x9d4052821d00f2 0x128414a82fb030a 0x8e03081ff0192)) (q (w 0xed2064c7350041 0x4c403080c90b1a 0x32601183cb0042 0x276c11684fd0085) (w 0x2941398275133a 0x7fc14a841f0192 0x17fa021c0230252 0x3260a4818f05d2))) (q (q (w 0xd0c1b28485044a 0x7fc14a85531406 0x32606481fe843b 0x8b63768aeb0ab9) (w 0x8416280dd0e59 0x4a408a81ff052a 0x1caa116c2c3045a 0xe3411682f503ea)) (q (w 0x8403082250192 0xa542a988690a1a 0x87421283f903fe 0x10c01181310252) (w 0x29422c81208193 0x9cc0ab85890fda 0x93425684470c12 0x21a40108061176e))))) (q (q (q (q (w 0x7fc14a855308ca 0x8c09481150192 0x16c01040438086 0x37416582c4814b) (w 0xa5405286610d06 0x8c08a81310252 0x10c36e81ff00c2 0x8c09880211112)) (q (w 0x1860b180228087 0x7bc264862b0dc9 0x1841c180430dda 0x186010805b0042) (w 0x1a4c052c16f1369 0x19843368683147a 0x4540ff804300c2 0x10e01181290262))) (q (q (w 0xa5402180a5017d 0x186011813103fe 0xfc2ff82d30719 0x5940dc403f83fe) (w 0x296030804303fe 0x24ac139816d1535 0x5a411189430312 0xbbc16a82d3007e)) (q (w 0x10c05f8061014a 0xa5429d89870046 0x181c1c6402383fe 0x81c1728131011a) (w 0xa542ff82fb145e 0x5d201fc1ff0046 0xe24147838d1412 0x10e0ff829502c2)))) (q (q (q (w 0x14b41c681cf0da1 0x2fc16c89db030a 0x8c14a803f0086 0x117c2a9403f83fe) (w 0x4c45d9856f083e 0x4ec16c818502de 0x8c0ff8295017e 0x73407f4043807e)) (q (w 0x108c4b740218042 0x7fc14a81710042 0x8c0218389007e 0xf0430e820a8043) (w 0xa5429d802100f2 0x8c021838903fe 0x2824220838c8043 0xa5402183890042))) (q (q (w 0xe32010c02303fe 0x28bc10382e5043e 0x8c01f80210bfe 0x2772010c1ff052a) (w 0x4c44ac402383ea 0x10e2638020807f 0xa54021803f1369 0x1baa010c1ff0042)) (q (w 0x14e2021c6e3150a 0x74c49e4061876e 0x8bc570407995f6 0x2961208a66811b) (w 0x2fe13388250791 0x1b8a064cb830f21 0x1aba090c7470176 0x84023413b8362))))))) (q (q (q (q (q (q (w 0x149449b817282af 0x10644e8812082c7 0xf0c20b83c50786 0x5960748a228243) (w 0x1b740ca83d10b19 0x7541c7826c82d3 0x135c452842a82db 0x5a60b4868682df)) (q (w 0x105437b88d1113d 0x1b8436c88a482e3 0x5d61e5812082e7 0x17f20c2c2e1161d) (w 0x139c24241898232 0x167428b41b18686 0xca4219890a8373 0x73e24f89b0839b))) (q (q (w 0xa4a0e9c2711571 0x1b0a0eac1d910ba 0x1f20f7c67b0232 0x206a017c203005e) (w 0x148446d41ff88f2 0x182c05d89488417 0x2ac440c888a843b 0x165c2c285950ba2)) (q (w 0x88e4178366843f 0x89601082e71175 0x892116c20b0b55 0x14ac1c342258252) (w 0x8be38f83070746 0xcc438f83a311e1 0xb742b781c90576 0xc1c1178535062a)))) (q (q (q (w 0x1a1a0e4c405029e 0x1ac2117c6eb07a2 0x1632126c2830042 0x93434242578162) (w 0x9ce14e89d4849b 0x115a05bc0b71591 0x16aa0bdc18302f6 0x16a41058acb049e)) (q (w 0x2d6c2a8420b95f6 0x1d84219875e84eb 0xa3e4e98748850b 0x82a14ac4d71149) (w 0xb4c5a8407980f2 0xa6616986408417 0xf12021c5110085 0x135c1d342c59222))) (q (q (w 0x840ee86b085bb 0x1aac35e86b30592 0x210411e851283bb 0x15dc2a08a8508e6) (w 0xb42164c4a70a1e 0xb2412081dd054e 0x12942f585df0bb6 0x189c2048631094e)) (q (w 0x1ad435586bd0ac6 0x77628783bb0aee 0x10d405a83970d75 0x129c42085830c26) (w 0x1af431384090482 0xeec2bb86b50d56 0x150c29f81830a1e 0x15428786190aee))))) (q (q (q (q (w 0xbca02ac6c90aee 0x136c13c81e9025e 0x11c419c86850a82 0x2d6161857707aa) (w 0x2d40ee83cd0d75 0x2ba431386250c76 0x1b24287857700aa 0x127c44e86c280ab)) (q (w 0x13641618918816b 0x16ec13c80b50ab6 0x10ac1e588f706fe 0x13ac35b86bf0852) (w 0x2ba4324862507f2 0x154287812f0aee 0xf4435d40558d92 0x15412686850b76))) (q (q (w 0x5fc30240558d92 0x119c140849502b6 0x2d62bb85710b92 0x67c3fe85a7086d) (w 0x7ac0f6861082ff 0x1b9a0bfc9f902fe 0x1be20eec6ed0c2a 0x23a445041eb85c6)) (q (w 0x44427041ed8852 0x90607489468223 0x256a126c3e10319 0x22941ec42818586) (w 0x64403a42c98636 0x57445242d185f6 0xcea0aec8a90806 0x132c32e42e980ca)))) (q (q (q (w 0xc06141826485e7 0x159a183c4cd0cb9 0x6b447c431587a2 0x1f5c17083848637) (w 0x7d43e783eb0c56 0x7a427281fb03ee 0xdfc3e4865d0efe 0x1f5418f87ce8673)) (q (w 0x10a44f084c70796 0x1ecc419881b07d6 0x22cc18387c10efe 0xcee32e82fb04f2) (w 0x1e4a027c4c7009d 0xf6c35187a304ae 0x1f041e5804f0faa 0x197417d8279060e))) (q (q (w 0x131c3e7404f84d2 0x13c21483f91132 0x1f5c1348ae90c92 0x195c17c82c30676) (w 0x13e19c87c90cba 0x1a7a12bc6570855 0xce6027877f0f66 0xb0c5668a7708dd)) (q (w 0x2ba431286491132 0x206c20f87d704d2 0x19743bf87b307f2 0xce432f87cf0f92) (w 0x1372027c04f04ae 0xc7c1e58269891e 0x13c18387c10506 0xbf609782fc8673)))))) (q (q (q (q (q (w 0x1f52134c269009d 0x197426387cf0672 0x13c18b82fd0d46 0x9a219cc7b30efe) (w 0x13c18b83391142 0x292a134c7b30efe 0x9a41bf86151046 0x19743eb84c70f9e)) (q (w 0x9a602787c9060e 0x95c027838f09b9 0x13e1798269080a 0x13e02780210e99) (w 0x65c1f985f5057d 0x127c47a848d069a 0x9a61e5806c84af 0x15e41fc85a10bb1))) (q (q (w 0x36400d839507e2 0x44c38480d701b6 0x19243fd8911050e 0x111c27685bb022e) (w 0x1d0c3588ae90ae2 0xf2c13486f30e76 0xb2c31340d98042 0x9a6287873081b7)) (q (w 0x1e603c81ff10b1 0x8b413a81a10c71 0x170401080790a42 0x3860cf80e080f3) (w 0x85c107821502fd 0x182407085b70c42 0x2a544eb40e18ae2 0x12fc18b83e482ff)))) (q (q (q (w 0x85628b816883ff 0x9425f8317065d 0x24c0388145123a 0x2b1c14b82d9056e) (w 0x15dc54283a480e3 0x18ec1e38bc7028e 0x253c2e385bf1222 0x840ca80471292)) (q (w 0x1b6c10a86e28127 0xcbc01480930dd6 0x8344018025064a 0x9e406080711096) (w 0x155c403802105f2 0x61c4eb85210a1a 0xbd456382970322 0x61c0f381ab05b2))) (q (q (w 0xb6426582f5052e 0x13343228ac7098e 0x2bec1f483188053 0x1c4097887480e3) (w 0x191401481a5119a 0xb6417c82f50042 0x83441686d88053 0x69429e82bb01ae)) (q (w 0x1cf408a82790292 0x18043f240718042 0x1dac3be850d0652 0x131c058866f0eea) (w 0x201c34a89fd099a 0x1cf418c878300e2 0x24185800f0026 0xbd417c8029061a))))) (q (q (q (q (w 0x21142ab8021008e 0x14a44ec402985b2 0x7dc0fa82970532 0xa616c802903f6) (w 0x7ec16c84cb13ad 0xa4c02d84fe80e3 0x7fc52d40938a2e 0xc6c0fd89b7025e)) (q (w 0xa5c038852d0a5e 0x131c0bf407183ee 0xbd412a86c1035a 0xa416c802100e2) (w 0x1c40d281e280e3 0x22ea014c0210052 0x8417b82f9038a 0x28b2038c14f05b2))) (q (q (w 0x8448e8afb1766 0x4c4202814905b2 0x1c60e4802900e2 0x51609784051039) (w 0x1c421088751329 0x154a038c021028a 0x27bc0c7818b083e 0x1f7c2708071052e)) (q (w 0xb6442284df0042 0x2eca0a3c52d028b 0x92410382f70262 0x11f401481450296) (w 0x51621082d9028e 0x2261de80890141 0x1552050c29d04b1 0x27bc0c5818f083e)))) (q (q (q (w 0x3e404480a1052e 0x51415e82bb0222 0x1c416c8845028e 0x27bc10189b48113) (w 0xa404482db052e 0xa44da408980e2 0x26e424b89d68143 0xbdc45d82530ad6)) (q (w 0x8405081311302 0x226044807105b2 0x28635080b10e95 0x179417b812b1369) (w 0x22401482d900e2 0x101418486fa80e3 0x10ac1c88abe8113 0x82408440f98eae))) (q (q (w 0x10741a38abf1302 0x1bec3ab80f91036 0x67c3ae875506e2 0xe2c55f40f996ce) (w 0x4263ae8755081a 0x1d5c08481ed157d 0x1d543ae80f90c6a 0x3e60388b67033e)) (q (w 0x1b3c102819305f5 0x1074221897313be 0x19f402e86748213 0x80c5ab80f90aea) (w 0xbec46781550896 0x5160cb80f90212 0x19bc1f488651149 0x8417586c1057e)))))))) (q (q (q (q (q (q (w 0x4240a2854907ba 0x5aa0a3c19701f2 0xbe416a808b09d2 0x10740a2854b028e) (w 0x9cc0cb80f90212 0x22e07c81970212 0x10ac084c3910981 0x2c5c55c41458886)) (q (w 0x10cc13285c50fda 0x131405889f502be 0x8c44b9868b0dea 0x19d20a3c3e10042) (w 0x112c1ac817f8766 0x9e40a282a1028e 0x11c04589df16ce 0x22e0cb80f90042))) (q (q (w 0x51e225820302fd 0xfc0c3c3e70ac1 0x3e44ef814708ee 0x22c17d88cf032e) (w 0x110c10286ce831f 0x22c17d88cf031e 0x22e07c819713be 0x10b20c7c6f10f2d)) (q (w 0x84a084c4770212 0xd7c0c7898100ba 0x161c58b41c592e6 0x1a2c219815f0162) (w 0xa7415186f513ea 0x15820e4c02104f2 0xbdc01f82d300ba 0x78e11889730392)))) (q (q (q (w 0x13140f182731571 0x3e45b38109038a 0x84023808b12e6 0x128416a844a8213) (w 0x110c01089df0fbe 0x1a0c2ba867c838b 0x1d442ba874a83c7 0x65c0e241ff8042)) (q (w 0x16244b286ec838b 0x1a9c05882630b8e 0xb5450d81ff02ae 0xd640f188cf04f2) (w 0x110c2e084a10896 0x16244b286e6840f 0x1a8405082630b8e 0x35c10682070aea))) (q (q (w 0x286c15d827903c6 0xb544678359119a 0x7142e084a10896 0x424221815703fe) (w 0x3e40cb80210116 0x1fb458b87568117 0x15c33640a18b8a 0x9fc10c803f0336)) (q (w 0x994133827904f6 0x1d4c3ad80b10142 0x26fa01fc15f033e 0xfc34882a316f2) (w 0x67c3af82910462 0x8c42628285008e 0x2e9c14885750ec6 0x8407c808b09c6))))) (q (q (q (q (w 0x1df201fcb67033e 0x1ee202bc7850aea 0x1b9a045c7af0aea 0x1d3a050c6ed0aea) (w 0x3e6010874b0aee 0x1d3a01fc7e1007d 0x1a9a084c7510ae6 0x28408b80d50aea)) (q (w 0x7f40bf419f81e2 0x7165b282f702d6 0x2d940e2813102fd 0xa745318b76838b) (w 0x78e01085c30466 0x752103c1310b39 0x9240c5864300b2 0x78c28b820705ee))) (q (q (w 0x1c40e28b6503ae 0x1c403c418b838a 0x148457d866f083e 0x62c3f082f880f3) (w 0x10ac208802e8317 0x15d43df41c58716 0x1ac05041d58f8a 0x109c18c41e38cea)) (q (w 0x84e0dc8207957a 0x92c119813105da 0x62c16c83a9012a 0x7140dc42158042) (w 0x2194061821513c2 0x8cc00980950696 0x78c16c82e50752 0x8560c5824b0042)))) (q (q (q (w 0x219406182030425 0xb641d48233012a 0x72c175824b0042 0x72c0a3818b042a) (w 0x51e0c5824b042a 0x8408441cb82aa 0x974035818e8213 0xfc20e5c1cb031f)) (q (w 0x159425c4213880a 0x131431c8501142e 0xb641d48233012a 0x92c01081470396) (w 0x248c4c941478316 0x174c2da85850ffa 0x57c10b82a90baa 0x62c2dc804e8317))) (q (q (w 0x18e40a3803f0212 0x1cf40ae410988a2 0x424118818b0e8a 0xbb4161803f0042) (w 0xfe1f182fb137e 0xb4c16a82a1030d 0x13041f1803f05f6 0xfc26287f0807f)) (q (w 0x4260c98144807f 0xbec55c81c9008d 0x1b3c5598231098a 0x22ca0a2c1310042) (w 0x192c0a241878262 0xfc0c383910262 0xbec23b8108828b 0x51401f83910262)))))) (q (q (q (q (q (w 0xfc1f182f8807f 0x426285804e807f 0xfc0a2c2090981 0x12e201fc40502aa) (w 0x44a01fc03f142e 0x4bc1524155843e 0x61e01082f905ea 0x13a0c5c405103d)) (q (w 0x14c422d419387fa 0x10c427881088393 0x4c40dc41cb872a 0x2032118c03f042b) (w 0x8ce06b84050316 0x234a125c8e90371 0x92c25f88c507fe 0x20a4468881d0852))) (q (q (w 0x101401f84430042 0x8c601f84430462 0x7240a78149030d 0x6e20a4c2d90e0e) (w 0x524118414f83fa 0xfc22181d7028e 0x2d843f082fa828f 0x2cd20a4c1470542)) (q (w 0x5240a3803f0d32 0x26b20a3c03f03c6 0x51c0f187e103b2 0x2bf40f6403f807e) (w 0x16aa0a3c1310c6a 0x52642a85210a3e 0x54c0a681510c85 0x7262948b72830f)))) (q (q (q (w 0x76617282e10c85 0x54c0a681510895 0x1d8c2ba876883c7 0x130c0c5805683fb) (w 0x10ec2424057807e 0x9bc2e0816307ba 0x107411641638296 0x124c0d085690c6a)) (q (w 0xdac29081630892 0x10142b441638042 0x686227844d03c6 0x10a450187f70b49) (w 0x58c2028159028e 0x7b41d941598342 0x123c0bf41638cea 0x5640b188a507ba))) (q (q (w 0x130c02b803f0342 0x249c43e4057807e 0x15e3f0805682b3 0x58e20f8565132d) (w 0x15c22181451165 0x23620a2c0570b7a 0x5fe17082f504a6 0xfa0d0c5770d41)) (q (w 0xe54162422d8986 0x92e20281448463 0x10a4468833d0ad9 0x4c417080570496) (w 0x5fc0eb822d16ee 0x1bf43be4145828a 0x5fe24387830aee 0xbd2125c4c9007d))))) (q (q (q (q (w 0xa940ec8643029e 0x130c0108057028a 0x130c2214145807e 0x51602b803f028a) (w 0x1a920a7c057031d 0x9e4209418f8342 0x68607c82fb0466 0x1ed40ce819905d1)) (q (w 0x174414182ad0f02 0x21f408b859509ee 0x145c07c815f10a6 0xb0c125851b02f2) (w 0x22ec16c83710466 0x52c112831d0042 0x53c02b8145029a 0x5140568516828b))) (q (q (w 0x15c10a805701f2 0xfc02b84c3031e 0x110c3bd81b880af 0xfc0bf8057030e) (w 0x28c068403f845a 0xd140188005003a 0x10a4216808700e6 0x4bc50d83db031a)) (q (w 0x15c01f82a307c2 0xc62638092803b 0x7407f82f90262 0x15e00e8136807f) (w 0xa600e802901fd 0x10cc27a81590a2d 0xc74286804f042e 0x7cc38b85070392)))) (w 0x3e426684cb0a36 0x7dc3218185031e 0x7ec014837103ea 0xa600e80ff007e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,704545),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(14,1056815),(15,1035907085978165279),(16,183),(17,107214464753839),(19,25577393810344079191474197003519500690074068238353),(20,139104865452161),(23,64080743203950997387083921),(24,136351187075201),(25,128652524994639),(30,12349513885),(32,1080966727188471920),(33,7626810007714714805967612673458206),(34,1089999764362461355),(35,1491030),(36,131957100691503),(39,1982578),(41,576519582752784426),(42,9150287690829002579996),(43,1974401),(48,1135043461982658740),(51,247605539200129040543652315146),(54,4722911482202137485337),(56,2072763),(58,53199082463666751790989448),(59,102815746990234),(60,9335174031210213507233),(67,8154433759264942268552),(68,1139543212178292896),(69,138554572284005),(70,134156727574675),(72,576490992228941846),(73,136355549151361),(75,128656887865482),(76,10183021592041931055122),(80,138554572283934),(82,1000293334364073784938147889181),(83,86445058993886516537311264),(84,96218610139289),(85,12483567674),(90,108203325476538537428312105),(91,11437373171306787553299),(94,1080943082922958879),(95,26297162157928486757777430),(96,12215058583),(97,1026919683100868776),(99,623996740063656312877886963864),(100,1080990361923018823),(102,10551785325185745502233),(105,129205167038618),(106,1080949682677350433),(108,295391017029750342997252148751844354760726),(109,4612231017210392829981),(112,174245343343131867210388476601326780039199),(113,117570471175457090184601610),(120,1135039057962737692),(124,136355549028406),(125,2351232),(127,1425454),(132,124258908258418),(134,12215132183),(136,1121521664158687392),(137,1288047087694594070),(143,1026927378205712529),(144,12618608874393092939858),(150,1026941674339901585),(155,1974318),(157,9187523509178924023961),(158,873792345753075846),(159,873796743799586950),(160,124804368777350),(161,14905419600110310195234),(163,1139547610224803985),(164,626472924476845017257135718572),(170,435789652622731293624763629590),(171,86),(174,1121528813668810912),(176,76473745663680668939780273),(177,1139547609755000993),(178,1026927380219035805),(179,792729753094529159),(180,55011733179191314822586398),(181,1135039059909247105),(182,9187505476085763776657),(183,8412652152997415166097),(184,626471714997487953734813327505),(185,14832697374),(186,12618608893640854659154),(187,6826115059173484216454),(189,1612345298024603689),(190,7302553858654636807934968194465862),(194,16980025497),(196,54408008319310170467590161),(197,2072771),(201,8634103164322522349682),(202,12215058455),(205,2170465435547780508135207559380998),(207,9298239962832291504161),(208,344406966260201916149949758067361049960470),(209,163425616307353245215308726278),(216,1049465171041722536),(217,12349472913),(218,1053937981860438154),(219,1053944578930204810),(225,4722884429266077171738),(226,76472970760792691828850833),(229,97863179329587),(230,886401642377635721902182555727),(231,13577366650333239771216),(232,16107552880),(233,98967590600848),(234,1135039062928793702),(236,9335169525958701285505),(238,9298239935891034996766),(239,37781108803955435071840278),(241,138554573103233),(245,56221692228169096567693370),(246,9187505490381696663697),(247,8633778867209890963487),(249,16980459677),(254,1135039059976003642),(255,138554572283958),(256,1085466478122246174),(259,76473745663677369062719657),(261,133603213615258),(265,16980263066),(269,13208413748962376736809),(270,55011438031267439006965786),(271,86746921329209985479163926),(272,282270278373146871828672757766),(273,284744042720789780945392836630),(277,73148867591322213893497014),(279,1116976276444995614),(280,1932160244524965910),(282,1089971177462849682),(283,1135033558256771143),(288,12550815901),(289,37783174879836731571675161),(290,4237315833064303522959802078134545244209348674),(291,1072091135083769661873400815641),(294,16711491737),(296,136904768463029),(299,940943844543340039500693594210),(301,139104932765884),(303,100066363301942),(308,4612231017211802509372),(309,139104932765880),(310,9187505479386580361361),(311,136905507012789),(312,810742502202146895),(313,136901748498592),(314,75264635376617605148655798),(315,1103514964915355808),(320,10737918009),(324,12027678003709698695174),(326,13208985781440457523230),(327,8634112154473641828406),(330,1026942224095715473),(331,1139513522142937256),(332,133603213615274),(343,128655411232915),(348,86447051377359418423115798),(354,1932092624492707862),(356,1085492867542286489),(360,53199082504201348198834314),(366,8412688181794434130065),(369,96218878574749),(376,9187320821904978485377),(382,1026935077941559449),(383,22951780374),(384,11437526291493953937430),(385,2332724718724998253256490438705158),(386,85772108693537),(391,14794739153262386675778),(392,103365435662481),(394,12618117929805699014681),(396,1139547611231699154),(398,1117024659453255708),(399,544997684231733304),(406,12027664488512367419398),(408,136355885244595),(409,6641625096038930120737),(415,4722884455657577693222),(421,1139544312495554773),(424,921139219441970303187357696050),(425,15368577071),(427,1035913683047555097),(428,102815948341393),(429,128656552321162),(432,1026924081147371680),(433,139102986346675),(435,10551803339584254976022),(438,16242286797),(439,1026942225639678146),(440,1117024661466521658),(442,113643639274792352479641625),(443,1597487),(446,1504246261309063238),(448,133055672647882),(451,1139543762336907468),(453,1026937277300359313),(461,120960037904523),(468,851282596369686674),(470,68916889258320375925964945),(472,1089999763020071050),(476,139101241344154),(479,8892357585203552075936),(482,1540279456911474710),(484,1540278906820018198),(489,1892398),(493,136901010129049),(503,8966171587494737887377),(506,120959836307539),(507,128656954572938),(509,684613669787197518),(511,133603750527158),(516,563016481593196636),(517,8929066404873044705419),(519,8412688181794434162833),(523,126449676247070),(525,107214934532267),(528,16980582641),(540,194621209395299),(542,1089999767449796812),(543,16242229475),(545,138555110064257),(546,1876112),(547,3506304),(549,9298239976027773534337),(557,139100771729578),(565,1094477525197996179),(566,136901345673373),(567,940945656935814670477473579088),(571,136905372278944),(577,9187451442788121706641),(578,1080992019110232232),(583,14497161361),(584,1040411787533533215),(589,1080992561818869790),(600,138554572406913),(601,931005871429744064899861381174),(602,702645109988270111),(603,83566574952471),(617,136900943093920),(619,13490135185),(624,1026924081214480544),(626,130307833077937),(630,576509136654090262),(635,16926990787607296603275286),(648,1135043453391888414),(651,136355549028382),(654,13724936101522781667380),(659,136900540366993),(665,139104463233197),(670,73450656103665879947215002),(675,100065758928919),(678,12349464721),(684,7158178969948368552070),(687,12483674170),(688,810742502202146832),(689,3440768),(696,3539072),(700,14351864145614343323654),(701,133605831098419),(702,14315123789751604543522),(703,14942159955973048975366),(704,15089733908562725388294),(705,15089887040847405711394),(706,3449143),(708,3514655),(709,3547451),(710,4722830402015615115286),(712,3514649),(721,14794739135668052885538),(723,14942159963120948469778),(725,76473745663674068514472104),(726,1135043461780512846),(728,1026919682966675591),(729,2548015),(733,563016481593032760),(736,136905506881717),(740,3547447),(741,576491542320398358),(743,3121467),(744,3416379),(747,950361788171845811),(750,80273610948638),(751,14942313105852063088706),(752,4722911466257004249113),(753,1035908187906162790),(755,68915929865480813361356946),(756,1080944184179867760),(760,576527280542253112),(761,3408000),(763,3481935),(764,3514703),(765,9187473962983000055944),(769,3449175),(772,3473536),(773,576478346570055702),(774,1053922586415644778),(775,10551929453568162258970),(778,563012083009781840),(779,3449191),(780,544999334170386520),(783,3416427),(784,3481963),(787,563016481593065532),(788,4612194984014454849553),(789,563012083009585200),(790,28455182449),(791,3416435),(792,3449203),(794,9335174022962534170784),(796,15705358563),(798,563012083009732650),(799,576487143736950822),(802,1859759),(803,136355885326525),(806,4722762847470307696671),(807,4722884429816101527578),(810,56220806572717846978355222),(813,14765604947),(820,68916889222287180860489881),(844,1139547611030438069),(867,1925166),(872,16980476092),(884,15771230239),(890,819754099772031030),(892,837768498281513018),(898,98967590600790),(899,8633923006042299809964),(900,12618117929806504124441),(903,8633918497494601515146),(906,9187559540726467076264),(912,76171514204262965718745248),(914,1932092074401251350),(920,563013732679901244),(923,1058448728716075162),(955,1089987120515678387),(957,1139536063070675089),(982,12550750365),(1007,8929070911221921120426),(1008,1318959),(1010,13872496542763753201752),(1014,3481959),(1017,114852675792881974466011165),(1021,3547423),(1022,11142297321521979711530),(1025,8965991420966902775942),(1030,1026941674339958938),(1031,132503500562592),(1037,1139536064882999490),(1039,1802435),(1040,107214867234971),(1042,2810167),(1044,16980418780),(1049,139099966382240),(1053,13208413754460270542886),(1058,16980418748),(1060,16309330098),(1061,139100771729562),(1066,1139547611231699122),(1071,1135039057694302232),(1072,1053905541636317214),(1075,1035930179346415643),(1078,16711983288),(1082,1116994424628682904),(1083,102816753819802),(1084,100059182391327),(1087,684613667639451678),(1088,13208332681418425950255),(1093,11585073225236054728730),(1095,98967590600734),(1096,1099011912761753775),(1097,1597594),(1098,1134973634403524686),(1100,14020088508102268911676),(1102,16242270413),(1104,1121521666105114818),(1106,125359158264002),(1113,12148146336),(1115,316947410622438421332469669935),(1117,9150431837357522288792),(1120,14497194144),(1121,136353200472216),(1122,42041703724427696156305433852374433964),(1123,9335151511563212128460),(1126,102815948423322),(1127,12349448352),(1128,14765596832),(1129,9335169527061367455961),(1130,120960843423946),(1132,16980541628),(1134,819750799357165599),(1135,102265051004955),(1136,14094540954),(1137,851278746333962378),(1140,14765629585),(1142,1099011915513651410),(1143,13758603409),(1146,13356005721448725102666),(1147,1026940025743884441),(1154,16712106137),(1157,13208413754460270772294),(1160,3514711),(1161,1026942224498704541),(1163,102816485294234),(1175,15906521293),(1178,15906570445),(1184,12147990681),(1188,100065222246431),(1189,9298276039463033012434),(1190,129206710657163),(1191,11437373169657520209951),(1194,11611119761),(1198,1094478076094660755),(1200,13872496542763753201720),(1201,851280396406726710),(1203,544755278406032920444406988938),(1206,124525262923408076350095440),(1207,8855265913380808163472),(1208,12349341757),(1209,132503701921952),(1211,9335169527061367455956),(1214,8966135548799832473746),(1215,1080994218401956011),(1220,1080966175620202523),(1221,139100771664026),(1222,1135043461982617789),(1223,8929066404872709161106),(1225,11437499272096421175334),(1226,132503702012077),(1228,1058470171004715162),(1233,13651113095330943262770),(1238,1179695),(1242,1425552),(1246,101716571013289),(1249,923341288442667156),(1264,136901010202784),(1274,1035926881885814886),(1277,1116992773347287094),(1288,103915124400158),(1291,16174948399),(1292,101716369276958),(1293,16711647385),(1296,819754100107386934),(1297,1026927378407071898),(1300,9298276039463032750258),(1301,108203104088588605979025455),(1310,10804772880),(1311,725141667850084382),(1312,247605237042488134778759692312),(1313,9298276032309361516649),(1335,124806650757288),(1337,1026919682631073959),(1342,9150404784419448447030),(1344,136901815558313),(1345,9187451429043555442858),(1347,842274296126644254),(1355,136903225057464),(1358,1080943078694838302),(1367,11812544665),(1368,11437499272096421175318),(1370,1026919682631098536),(1372,98967590600782),(1373,1035927975088218151),(1382,103365838373009),(1390,1914089222441812010),(1396,3383424),(1405,1139547611231649980),(1410,576493741612089370),(1412,96768768688167),(1415,12617949337),(1416,136347495292959),(1418,128649974374431),(1419,108202661326189092844003375),(1426,12214255663),(1429,83566038081560),(1434,98967590600751),(1440,12482723887),(1447,108202698242195238399959087),(1449,1135039063197065294),(1457,16107044911),(1469,138548129792079),(1470,16912613500),(1471,6862891436128740794384),(1488,126450682683423),(1507,136349106503711),(1516,9150666045427524239504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe014884500f1 0x96c2b784bb0879 0xa4419803f080a 0xec201fc01d01fe) (w 0x3400885ab01de 0x2114540803f052e 0x7cc01484210d32 0x1b1a008c01d01fe)) (q (w 0x460088029803a 0x139440d82770ad1 0x21b40b08635152e 0xbac01181d9099a) (w 0x3fc0fd81f705de 0xa400882e1003a 0x2ad453981e68047 0x7407f84051052))) (q (q (w 0x4417082e50046 0x28fc20b837c807f 0xae408980a70bee 0xb0c445821f0baa) (w 0x8c00882d905ce 0x2c2405f4073822a 0x237c4708329072a 0x6dc03980d710ce)) (q (w 0xe0421e834d06aa 0xb940108047032a 0x108401482d905ce 0x441268163099a) (w 0x7407f802313c2 0x85c01f82a104d6 0x2541d44073809e 0xa8403982070292)))) (q (q (q (w 0xb94010803f029a 0xa400882d905c2 0x3fc2a68031007f 0x131c0ec4031803a) (w 0x1ce008801d01fe 0x131c1a581c50125 0x44185803105da 0xfc039814d0052)) (q (w 0x2f62018c01d01fe 0xffc28081c50c8e 0x8417684c70696 0x18e40a6801105b2) (w 0xa400e80ff099a 0x17442bd82aa80f3 0x12dc06e81130b2a 0xb9c161831d0a2e))) (q (q (w 0xa426686390022 0xc403c82fb022a 0x3fc01f8073155e 0x3fc2638023003a) (w 0x3740aa4029803a 0x15c18e8517096e 0x2abc00882e7022a 0x13c011803f00e6)) (q (w 0x12dc28b40318052 0xb0c01884c70342 0x1cc557814d0022 0x8c00e80ff007e) (w 0x2522011c029009e 0x1b4c3a2873d028e 0x84011805701f2 0x7dc05589e08047))))) (q (q (q (q (w 0xb9437c801d01fe 0x4416c802305c2 0xa426383708053 0x3fc00882d90046) (w 0x131c2214011803a 0x8e008801d01fe 0x3fc26380110141 0x2c2427b4029803a)) (q (w 0x3c40cf81fd01ba 0x5ac25b82e305aa 0xbec17c83db04f2 0xa4011801d01fe) (w 0xc6008805703fe 0xc401fc1310961 0xa2018c01100ae 0x4402b81ff0446))) (q (q (w 0x112c0b5803c80e7 0x7dc02b801103ea 0xf600e80ff0062 0x170203cc01d07a5) (w 0x112c011826f0e2a 0x7dc02b801103ea 0x1e400e80ff0062 0x7d4128844a8127)) (q (w 0x8c00883dd090a 0x7407f803103ee 0x2df2050c05700f2 0xbdc17881fd0486) (w 0x841f0885f0142 0x7d40b581ff0046 0xc40fc803d01e2 0x4402b801d01fe)))) (q (q (q (w 0x286049804f0052 0x7d40b585530045 0x15c00e80ff0062 0x1f32051c0a10022) (w 0x18dc1a884330996 0x18bc44582c70b06 0x1654099815b0ba2 0xd9c06e80730486)) (q (w 0x22c011853b042e 0xf4078844b0472 0x7dc049804f03aa 0x3fc01881f500f2) (w 0xa425b885f003a 0xa6008805703fe 0x286c0148a8303f9 0x7d4225816b0046))) (q (q (w 0xc40fb80a10022 0xa602b801d01fe 0xa41778721085d 0x24c05080a30362) (w 0x7dc0fa816b00f2 0x7407f80570062 0x12c2014c0230022 0xa40e3816b0a9a)) (q (w 0x76008801d01fe 0xa40f1803f0221 0x460088023003a 0x4200ec275009d) (w 0x183c07d801180ae 0xa600885708047 0xb72018c46b009d 0x2524369403d87c2)))))) (q (q (q (q (q (w 0x15602a86c4807f 0x70c10b81db0121 0x2ec02340578022 0x2d0436d88df00ae) (w 0x25c45824073964a 0x9cc5a08b25042e 0x1e60088021053a 0x22e1bb8153028d)) (q (w 0x50c13f803d0d0d 0xaa40ed81991326 0x15fc04586ed0596 0x1b34354807901be) (w 0x1a403586df0dae 0x162c236807300c6 0x85c2b185710b0a 0x8e40a982731682))) (q (q (w 0x441bb8021164a 0xf64d6804f0262 0x13a034c227009d 0x140402740738a06) (w 0x22e282804e80f3 0x13a048c509009d 0x13ac11a40939006 0x28e00885448143)) (q (w 0x13a053c0110a7d 0xe8402740ab873a 0x34600884d4817f 0x13a06ec0110ab5) (w 0x13ac21f40df8a46 0x3c64a5804e81df 0x178207cc0110b95 0x4432640fb8022)))) (q (q (q (w 0x51627589768267 0x17c20a4c01115d1 0x442b1414b8022 0x55600885f2829f) (w 0x18220acc011088d 0x44305415b8022 0x58e008824482c3 0x22720b5c4eb0701)) (q (w 0x13ac469417989d6 0x61e275840a82ff 0x13a0c6c011067d 0x2154027418f92ba) (w 0x676448804e8333 0x13a0cfca29009d 0x2bec02741a192fa 0x6e6008863e8363))) (q (q (w 0x1f7a0e1c011116d 0x4432741c589d6 0x756476804e8393 0x1fca0ecc4eb0a65) (w 0x4432a41db8022 0x79e275836c83c7 0x13a0fac53d009d 0x13ac2d641fd87fe)) (q (w 0x116275804483ff 0xe1a103c4eb0761 0xc64027421589d6 0x88e1f7804e843f) (w 0x14a112c0110b19 0x13ac11540538022 0x8ae00884ec844f 0x9da116c4eb131d))))) (q (q (q (q (w 0x2124027423389d6 0x876008821c846b 0x1b20b4c01102d1 0x234027406d8022) (w 0x82e105804e811b 0x10a027c299009d 0x13ac3bb40438022 0x36600880d88487)) (q (w 0xf2008c01101c1 0xa54096403d89d6 0x63c2ac82be81c3 0x9160a48648831f) (w 0x92e0ad843315b9 0x372128c78d0f1e 0x4bc25b42558b9e 0x474474866a84b3))) (q (q (w 0x96e12f873e823b 0x19aa0b5c8d502d5 0xf840ca425d8ef6 0x79c47b819484c7) (w 0x1cf43a2826302fe 0xd9c369426b880a 0x5642c480710e72 0x5fc0f388f70d1e)) (q (w 0x1014358873d0e8a 0x18c07f417f84d6 0xc9c1e28303099a 0x8ac3a389110656) (w 0xd7439f822502b2 0x1d0c135817f1142 0xf2c39e87450de6 0x5843694063808e)))) (q (q (q (w 0xf141ca83f101ae 0x100c1f0868f023a 0x24443a2873d1142 0x1ac402383cb02b2) (w 0x9a43a5411d84c6 0x5e4164874902ff 0x29020bcc73d0e8a 0x4bc0bc82cd059e)) (q (w 0x1b4c0ca80af11ee 0x1cf43a286f30e86 0x18ec05381830d62 0x16ec0238a7d0292) (w 0x18c3a8811d0e9e 0x36434740af8796 0x2bc08e874f14fa 0x1b4c02380630ea2))) (q (q (w 0x294097817881b3 0x36447b835d0bbe 0x8ac1e28337072e 0x16ec0538183015e) (w 0x244408e874f14fa 0x1d440a481590c76 0x1d0c358804700c6 0x1cf43a2873b0de6)) (q (w 0x7dc46e40638796 0xb7c4b182fb1442 0x16ec13c812905ee 0x29636980630796) (w 0x1d3c1ee826d1291 0x18c39e8745014a 0x9b401f40a58da6 0x18c1ee87450e7a))))))) (q (q (q (q (q (q (w 0x8cc17388d8814f 0xfc406b8161022a 0x5644888709072a 0x1b4c3a280470a8e) (w 0x29c3a7868f082a 0x18e03180a50ea2 0x1d44031877b1291 0x1cf43a286d3014a)) (q (w 0x1ac408b86d280c7 0x29e3478415014b 0x1cf43a2811904b9 0x1ac2053c0a70da6) (w 0x1dea053c0a7082a 0x1a3a057c73d0e8a 0x15b2052c0af014a 0x29447782e702e2))) (q (q (w 0x29c08a873d0e8a 0x23dc06589c2814b 0xb9c347842905ee 0x1cf43a286d30236) (w 0x29433580a7022a 0x1ac408c86d2814f 0x296052866b014e 0x464347812d0cd5)) (q (w 0x1cf43a286d3022e 0xdbc16e40a78d62 0x19ac08a873d0e8a 0x5bc08b868f0232) (w 0x4643358745014e 0x45439e81170d1e 0x47a053c6d30d62 0x2be053873d0e8a)))) (q (q (q (w 0x27e04f80fd0759 0x244c026806f0cd1 0x2bc01f402d805a 0x23dc04f80ce807f) (w 0x64437a404d809a 0x1be05381b312aa 0x88a04fc20d0115 0x654112874703aa)) (q (w 0xedc03183cb007e 0x11c39f838b075e 0x1bc03e87450e7a 0x22ea037ca21022a) (w 0xd24510807f0202 0x1bc489836f07ba 0x29c08a873d0e8a 0x46c369406f807e))) (q (q (w 0x1a3c037807d8cd6 0xe3c03e406f807e 0x1d14214842d1226 0x1a3c05381150e7a) (w 0x16ea037c06f007e 0xfc052875113f6 0xbdc14e874f04f2 0x1bc08a80a705be)) (q (w 0x1c241ca808a80fb 0x1f402381591222 0xa743a782530492 0x1b4c16f811505ee) (w 0x29c037803f0d1e 0x1be093840e807f 0x1d3c3a3846712d9 0x13240c9407d8292))))) (q (q (q (q (w 0x18c39e874500fa 0xd041c8838b0e96 0x5b408f89fb06fe 0x1d1439e806f024e) (w 0x18c203842a80c7 0x18e3698949024e 0x1be087810b00ad 0x56203ec50d013d)) (q (w 0x91444c409f8e4a 0x29e24f824a814b 0x8d4106894f0dc1 0x2be3a2814f0b0a) (w 0x32e07f83530f15 0x32a067c90b0f6d 0x4c413840d9898e 0x40626680ca81fb))) (q (q (w 0x842a68279015d 0x54c0a887050196 0x5340a98271029a 0x3f2057c78b02a2) (w 0x1e2c0a8814d02a6 0x13c424180ce81fb 0x4cc4a783c90796 0x153413c888f0176)) (q (w 0x1ec407e80af088a 0x4044fa832901b2 0x53c2e486030c2e 0x1e2c06587050052) (w 0xc843b880210e8a 0x2be0a9814d02a2 0x32e4108407103d 0x33e05782fd0609)))) (q (q (q (w 0x203a06cc98902c1 0x2bc19140fd853e 0x43e057880c8203 0x228208bc0af1189) (w 0x2bc47b411d815e 0x36057800c8267 0x30a0a6c0af077d 0x2bc2f340c3815e)) (q (w 0x54e05785b082a3 0x4b20b7c0af0715 0x2bc08f412d815e 0x5c60578ab4823f) (w 0x22920bcc0af03e9 0x2bc1114183815e 0x75605784e08367 0x288a0fac0af0ef5))) (q (q (w 0x2bc09d41f7815e 0x59605781648277 0xb220b6c0af02d9 0x2bc1b04223815e) (w 0x576057815c8457 0x7b2088c0af0221 0x2bc0a341ed815e 0x38605780e0828f)) (q (w 0x2220c9c0af0325 0x2bc0164089815e 0x136057804c805b 0x1b5a057c0b10601) (w 0x180c3b682ff0176 0x8439d4233829e 0xd8c05042338466 0x28e23380a2846b)))))) (q (q (q (q (q (w 0x1e820e8c73703a1 0x1d2c37380d70046 0x38433e40238042 0x1b1437380d50232) (w 0x394009802301ab 0x9165b183d28047 0x1b9a020c0410e1d 0x2c3c883f70dd2)) (q (w 0x94e05f80230493 0x77a06cc0d501b1 0x77e37386c501aa 0x25601180950491) (w 0x10600582290081 0x2d8c07f873707ed 0x742114c0230016 0x91406441d18046))) (q (q (w 0x1043a580bb0792 0x1e841ca86e703a2 0x8c0ac89110452 0xb40264041812a) (w 0x259c1b9842a805b 0x48c2038103005a 0xb600580130136 0x1f4c202812f021d)) (q (w 0x23c1f8404d83be 0x4c0268407005a 0x8e02087630046 0x1f4402d816d0cf9) (w 0x1d2c10b879101f6 0xb409380bc805b 0x8c35080d90f22 0x843a582170176)))) (q (q (q (w 0x94c02087630026 0x2ba011c7a10dce 0xe5403e402d82be 0x37c0b783928083) (w 0x241421688c1152e 0x13609783e10546 0x1602047c2330335 0x8cc18740958466)) (q (w 0x2be11985788137 0x58a000c2330001 0x8cc0d140bd8466 0x37e11985a681b3) (w 0x882071c23301c5 0x8cc01341038466 0x461198010804f 0x1f60a5807d01f1))) (q (q (w 0x1a62044c18b0111 0x84086410f8842 0x48e01088ba821b 0x31a093c02104bd) (w 0x12a406840c78042 0x18cc1bf809b0b46 0x4bc11f851d085a 0x1fb43538961016a)) (q (w 0xf3c1e686250c76 0x56c07c83cb07a2 0x1ee4521831f0292 0x14ec3a887c50e32) (w 0x56427782c48137 0xa0c058806d01f2 0x1e5414186968163 0x346057857c816b))))) (q (q (q (q (w 0x52e14d829f0ac1 0x17720b1c37701fd 0x106c084419b8922 0x68e09e81410616) (w 0x1e120e8c1630279 0x18342f480a70316 0x68c0e884cb098e 0x66c2f1813d032e)) (q (w 0x29c36887848347 0x18340cd85e3032e 0xc4c263897f0bd2 0x132c0db81c7027a) (w 0x840fe419b8346 0x58c0d1813d0336 0x32c449413d827a 0x58e0ea81c48197))) (q (q (w 0x3e20cdc209018d 0x68e10b81c90502 0x1be010806f007d 0x5de2a681f902ed) (w 0x9920a1c0df0285 0x17b20dbc7fd0b66 0x15436540018002 0xb0c587816280ab)) (q (w 0x1a0c06d86270cda 0x8408a81190d02 0x15e02b8b4081b7 0x6600c801b0319) (w 0x72a0b1c1a501fd 0x57c58b8267041a 0x564118807c834b 0x10e404a861280fb)))) (q (q (q (w 0x72e05d8156838f 0x7dc0b580e7012d 0x25e203842b0852 0xaaa073cb0901fd) (w 0x83428680d704aa 0x5ae084807907e2 0xe54463892f0ad1 0x74627a84f90a1a)) (q (w 0x4e4386863d0e31 0x123c0c141df826a 0x4a40fb42218852 0x78c114c0d703ef) (w 0x8820f1c0cb02c2 0x2ec0f142218262 0x21e426680ff02ae 0x8c601084cd01fe))) (q (q (w 0x1e52119c12f0445 0x42c0d1423f87f6 0xfc00380bb022a 0x15a0d1c0210462) (w 0x8401f80bb0216 0x1a4202bc231000e 0x88407083cb0162 0x1d54010803f000e)) (q (w 0x7b41ee81828217 0x23441c941ed8442 0x25040f542458856 0x46434886b30152) (w 0x1d9a08cc1150236 0x1d5408a810b03da 0x3fc0d181190cda 0x1e5a02bc23100ae)))))))) (q (q (q (q (q (q (q (w 0x1ac0ef87890022 0x1ac25a401196c6 0x460088b148217 0x840fe81f51369) (w 0x7cc085405780ae 0xfc07f801100ae 0x132426680210462 0x46266855f098a)) (q (w 0xa2a02bc139038d 0x173422b817b08ce 0x2dc10780df00ae 0x1bfc55d826704ca) (w 0x16140108b630f1a 0x194035814f0c2e 0xcb202bc0bb00be 0x2ec05c80b30002))) (q (q (w 0x99411d81028003 0xd40af806504ce 0xd63fd85c90226 0x840e586e90e7d) (w 0x2dc0f186c6816f 0x2d411f80a2816f 0x28e3c8878d0f2a 0x16c1e582210cd9)) (q (w 0x2ec3af8757044a 0x44010803f000e 0x2e403786c68173 0x6240a5406f816e) (w 0xc1404380a90536 0x23041c98407068a 0x37e08a842d0852 0x18ec08f806b0145)))) (q (q (q (w 0x15c5a041138292 0x1c243810b018a 0x8405b806f007e 0x5b408940578022) (w 0x1c08a8057135a 0x4401080b7007e 0x132c4da40578d8e 0x32c261805680df)) (q (w 0x72c114816080af 0x7b40fc80c6816f 0x2dc03140c581c2 0xee406240638042) (w 0x237c02d8b7f0262 0x15c267816101ae 0x12ca031c0630022 0x7b42a683cb04f2))) (q (q (w 0x1cfc09389490442 0x18ec03181cb0e96 0x15c26780210292 0xe5409040638022) (w 0x10a407283cb0342 0x244420381f7012e 0x15c008863902b2 0x18c00381150042)) (q (w 0x10144688116816f 0x153406288751186 0x84070822103da 0x4540088057099e) (w 0x482062c0b700c6 0x9141e583690cb6 0x32e01084290856 0x9e43ec8ab10135))))) (q (q (q (q (w 0xd0c467846f0276 0x4cc06780df06fe 0xfe42018183080a 0x3140f783050196) (w 0x2e405d80b701aa 0x18c08a8007007e 0x17243128649099e 0x56401481491222)) (q (w 0x46008802100ae 0x23440a680970325 0x15c0088129080e 0x26d40fd80c680af) (w 0x8cc0ae80890336 0x2dfa031c0570022 0x25e0b088df00b6 0x4c404b825904b5))) (q (q (w 0x18e02b802100c6 0xc140ae80890335 0x8cc02b8063022a 0x20cc0e940118022) (w 0x19c202bc0a9030a 0x1ac02d80ff02ee 0x24009813d0042 0x46008876b001e)) (q (w 0x1e343ca88951345 0xb4412831480c7 0x6642eb821e805b 0x17402b80fe8113) (w 0x1b6c36c81f50cc6 0x1b8c36d81690022 0x55a02bc0210022 0x1a1c141831f045e)))) (q (q (q (w 0x1b8c3758057025e 0x2c202bc0110dce 0x51c037409787a2 0x74204dc0110db2) (w 0x43c0448861042e 0x4436a8021080a 0x18c431c80110dc6 0x15c044c09b029e)) (q (w 0x55c5a786c680af 0x1b9c37186eb08ce 0x18b43f680110db6 0x15c00886e70dda) (w 0x5cc1ef81688137 0xdfc51f842b085a 0x1b9436d846703ba 0x8437386e30dd6))) (q (q (w 0x15c04d80110153 0x5cc1a280868137 0xf84151842d0852 0x2de0f6806e810f) (w 0x1b6405b813100dd 0x654013406f8022 0x1aa41ae83cb0756 0x284412284290e62)) (q (w 0x27841fc82790586 0x7c423782fb05f2 0x198c314838303d2 0x1b9c36686df0042) (w 0x7b4013c6db0d0e 0x1bb43728087016f 0x35c1a683f48173 0x85c0e488f509f2)))))) (q (q (q (q (q (w 0x187c0a7863110c2 0x5d2062c6e502aa 0x5ac00e8157072a 0x1cc41fc850d018a) (w 0x4a435482cb03b6 0x1bb4372849b0172 0x8436a86e70dc6 0x24442c886390022)) (q (w 0x524324862502b2 0x26c36c801d80de 0x5a202bc01100ae 0x1b6c00880210466) (w 0x15c00886e30dd6 0x3fa037c0110db2 0x131c20b809f034a 0x185c36d8157032a))) (q (q (w 0xa40a7812f0b92 0x4401086e302ba 0x15c03786d90137 0x1741e940578022) (w 0xf14020806c80df 0x1a1c1e580fb0162 0x3841108157032a 0x1bac36d806f0cc6)) (q (w 0x4401081591222 0x1b626689b48083 0x3fa020c04100ad 0x75c0da4057835a) (w 0x2e60d580fe8163 0x3fa062c1e501fd 0x191407f40c783c2 0x3560eb896e819f)))) (q (q (q (w 0x3fa06fc18701fd 0x54c07f40e582a2 0x43e4de80fe81f7 0x3fa089c19d01fd) (w 0x5e407f41179502 0x46e56680fe8233 0x1c1a022c1d70089 0x75c157411f83ae)) (q (w 0x4a60b380fe824f 0x3fa099c54d01fd 0x63c07f41398ab2 0x3fe26980fe8277) (w 0x10600886d90081 0x1040a3806d0111 0x7b4037866280db 0x2240378a3c8113))) (q (q (w 0x1b400e80110db6 0x131404d401d8082 0x4436c8041003a 0x4601080110da6) (w 0x57200ec325013d 0x5cc09640418db2 0x42036c6d909ae 0x1eb4008406f854e)) (q (w 0x1c603880108113 0xb0406f824307ed 0x1bb204dc011122e 0x1a4008412d814e) (w 0x4f6169801080d3 0x420a3c1a90021 0x15c008414b835e 0x24e049801080af))))) (q (q (q (q (w 0x42076c0ed0021 0x3a400840eb81d6 0x536159801081d3 0x420a8c2d70021) (w 0x58c00841538582 0x2e605c801082ab 0x420abc2d50021 0x69c008415d8562)) (q (w 0x59e15a801082c7 0x420b5c8cd0021 0x34c008416d92e6 0xc6018801081a7) (w 0x4206fc0df0021 0x1bc06c41739316 0x5d643b801081b3 0x19a0bbc94d0021))) (q (q (w 0x116c008406780de 0x40e037810282f3 0x420c2c9950021 0x2a1c008418786b2) (w 0x63e1cd80108313 0x4208cc1190021 0x1dc0084193838a 0x47e08f801080ef)) (q (w 0x42093c1270021 0x8b4008419b844e 0x5960b28010833b 0x42046c08d0021) (w 0x13c00841a18416 0x68e4258010809f 0x420d3c2410021 0x9cc00841a984ae)))) (q (q (q (w 0x6b648b80108357 0x4209cc1390021 0x1bc01a40118276 0x20c14784f8806b) (w 0x422037c0b30102 0x20609c8093017e 0x20e0a683e90361 0x2ec049c0e704cd)) (q (w 0x29c3a840bf8b92 0x263408940e78e8e 0x186c0be411382ba 0x942071c0e30002) (w 0x1b1c04d413b96a6 0x85449a814482fb 0x73433d4145880a 0x88400f805b178e))) (q (q (w 0x4ec0ad87ed0152 0xf2c0a281370046 0xe541cf89110242 0x15c09c83f702b2) (w 0x5f402380df032e 0x67402b8206803f 0x1606f801f000a 0x7e20080ab07e1)) (q (w 0x231a011c0b90101 0x84c0c78331026e 0x27ec0904081880a 0xa40548911017e) (w 0x34557804702b2 0x8340d6816b01ca 0x4fc0408137072a 0x18e401181530062))))))) (q (q (q (q (q (q (w 0x263403c80050d8e 0xc40a9813f0102 0x18e400f80110046 0x482008c0050d8e) (w 0x10940ac83cb1222 0x10141f9835b06d2 0x92011c3f7072a 0x3040ca8191003a)) (q (w 0x4640238aaf05ea 0x8c08980c7018a 0xfdc1ca8047003e 0x1436380110006) (w 0x3ec09480c28007 0xc0a981ad02d6 0x4b437240038022 0x39c3a540118dc6))) (q (q (w 0x44373401d8e92 0x15bc0f3819a8023 0x29c33c4023880a 0x965bd867d0cf6) (w 0x58402d84b701c2 0x8c00e813b0022 0x65c06b8137003b 0x8e02b800302ce)) (q (w 0x3ac202823502f1 0x11a02bc0030046 0x5fc3a840798c1e 0x1e4040c74f0e92) (w 0x33404c40798586 0x6fc04080f701ea 0x2bc06c858f037a 0x8e400e8135006e)))) (q (q (q (w 0x1bc00b80790326 0x5242c980d702c2 0x53c31881590b12 0x15c02a80230d8e) (w 0x15c054800301d2 0x252200ec1370d8e 0x4c408d40238c1e 0x1c40548023006f)) (q (w 0x8e0ac8589008e 0xc36380d702ce 0x67c471802280af 0x13c07680e901ae) (w 0x18e4001805700e2 0x65200ec01d0d8e 0x11c10e816101c2 0x7609b801c8047))) (q (q (w 0x15e0b380c705f1 0x384127810f0549 0x32a037c1330236 0x1bc18280db07f2) (w 0x2444074805500ae 0x4dc054800702b2 0x7403886c7022a 0x5340454005800a)) (q (w 0x6cc08d83e90c8e 0x10041f480f080ab 0x1c0ac89110196 0x15403881370c72) (w 0x7408a86c7000a 0x3fc0b840038006 0x92002c1550356 0x4ec002813100b6))))) (q (q (q (q (w 0x65c03881370022 0x1b1c04d86c70006 0x1cc40198b52803b 0x1924064823701ba) (w 0x11c0868149013e 0x1cc28683950262 0x45c161815d0212 0x6840aa800502e2)) (q (w 0x1606786c7026e 0xa42e480931291 0x99c22981a8804b 0x1bb43738a3f03ba) (w 0x1b8c36986e50db6 0x17243248621004a 0x4dc014814902b6 0x30c4f0820d0d8e))) (q (q (w 0x4340a981a102d6 0x30c150813313c2 0x3940a981a102d6 0x1c4002803102a6) (w 0x16001801d0342 0x1b9404380270dd9 0x1c406b81ed0046 0x18940ac85910006)) (q (w 0x1436381490c92 0x58425b8948803b 0xb3428a8246804b 0xec033821104f6) (w 0x18ac47a81810376 0x28fc3548861039e 0x4437686e70d0e 0x1b8c36986e50db6)))) (q (q (q (w 0x4c409780250dbe 0x56c3128621003a 0x35c03880290292 0x4dc00286c701d2) (w 0x664041821e8023 0xfb41fc80bc803b 0xdf41ca834d069e 0x11c20b8225013e)) (q (w 0x2dc51f861508d2 0x1b6c37686e70936 0x192436f86e30dca 0x8c2c885f90c4a) (w 0x65429d81590292 0x7436380d7009a 0x4409b8005019e 0x17ec18240058006))) (q (q (w 0x10a40c18345071e 0x4608a8165085a 0x4740c188e90609 0x59400883dd07c2) (w 0x840018005022a 0x1600b81608007 0xfc2001c3d30005 0x4940ea40118306)) (q (w 0xb4200bc9ad02a2 0x26b410180170262 0xc0a5814702e2 0x1ea00bc0030092) (w 0x4c411080110682 0x34c077899900a2 0x674005820300ee 0x54c0618243135a)))))) (q (q (q (q (q (w 0x4600b800301a6 0xc00881270339 0x80c17a4011802e 0x26b400140178542) (w 0x130c00580b0803b 0x5cc0d181d90142 0x8e26180108017 0x2e008800b0005)) (q (w 0x96108827d04c1 0x6e40e086ff0285 0x86410d808f0496 0x1e3c03187890866) (w 0x1fb4012806500d6 0x53c318858502b6 0xc588800302be 0x342013c0031742))) (q (q (w 0x14c00c84a30072 0x6c04740198496 0x13d401282190032 0x21840af821b1102) (w 0x144437586e50dda 0x9c36686df0dc6 0x18c42c2815b0fda 0x8c5928003029e)) (q (w 0x6200dc00b0006 0x21411d817b011e 0x38c0b0826504ce 0x10cc515818d066e) (w 0x1e3c3cb87890dfe 0x57c032806b00be 0x56c3f6853b09a2 0x2e84001814f0b0a)))) (q (q (q (w 0x285c27440198006 0x8041bd848b093a 0x220423289ad0db6 0x1b8c37288611456) (w 0x56c3f686210032 0x6c00580030046 0x2e0018b250022 0xbec10482050ac1)) (q (w 0x99413c8059030a 0xfc05d811502be 0xc0a78585000e 0x6e13c83748033) (w 0x11dc17d869d0f86 0x1f144fa820501fa 0x18ec00c807102da 0x1c08a80110292))) (q (q (w 0x70c36d40198016 0x6437184c30dca 0xc0058007007e 0x1f8417b400b8022) (w 0xc0058175027a 0x4619b80008017 0xa00cc15f0371 0x2c9400140239742)) (q (w 0x63420b8046804b 0xcd400040278dca 0x1e5437f86191076 0x57c01e8b6303fe) (w 0x1ac0ad87ed0f1a 0x35c261805f02c2 0x1ac39f80030016 0x2c3c34340018006))))) (q (q (q (q (w 0xf437580430506 0x18ec00086d30dce 0x4f400184c30292 0x149c0c38ab88003) (w 0x1f94144883a8063 0x17bc01881ff0f2a 0x1a5c37f812b012a 0x1e340af8b630ce6)) (q (w 0x430780ad0166 0x52431d800500d6 0x1640b0815b0fda 0x130c0ac858900be) (w 0x1cfc001800b01ae 0x10a002c00300d6 0x5c18886eb10fe 0x51c00c8171153a))) (q (q (w 0x1b9c371819702ce 0xa3200bc1490c76 0x223c4d681310a4e 0x1fb400b819302ae) (w 0x1b8c369815f02b6 0xc2618001000a 0x6941e440018016 0x60388000800b)) (q (w 0x1bfc51580110319 0x1fb4011815f0f1e 0x17c0b0806b02b6 0xc00580d70002) (w 0x57c00080268023 0x2c9400180110dc6 0x6c34340018006 0x46098806d0312)))) (q (q (q (w 0xc200bc4c90001 0x26b403581310356 0x27459a40198006 0x1ae408381050096) (w 0x35c079812b0622 0x11c04b860f0d2e 0x102406e83f90586 0x1e5c5a981ff0f2a)) (q (w 0x1c400c89ad00d6 0x52432481590b12 0x426280170006 0x198c54e86288003) (w 0x4450c40178dce 0x28f436e8189030e 0x1c437681490c76 0x436d805d135a))) (q (q (w 0xa000c0250006 0x84000401b80d6 0x2240a8822a8003 0xa8c06a4023834e) (w 0x81c0b18044804b 0x9e09380e90112 0x1ac4d680e10969 0xc00084c9004e)) (q (w 0xc141268024804f 0x9608a800303da 0x26b403580e10145 0x3a401281490c76) (w 0x2c0018007007e 0x42a018c001004e 0xc08a80e90446 0x4013800b0062))))))))) (q (q (q (q (q (w 0x104012400b8042 0x9600081150016 0x940a881110325 0x401081150356) (w 0x18ec00889ac804b 0x1c437680070292 0x9437580030002 0xca400240018016)) (q (w 0x2b401a8028800b 0x6c34b873f0f1a 0x1f2003c0030002 0xd43c6400b87a2) (w 0xc000802900d6 0x460018b2b015a 0x1400140258992 0x198c51e81ec800b))) (q (q (w 0xc00c86db00ba 0x1b8c01686ea804f 0xc0128687082e 0x9c01080470992) (w 0x960108003164a 0x149c0d58187111d 0x1b9437680170262 0x9403880030db6)) (q (w 0x4400bc019098a 0x460018021164a 0x185c02381950009 0x1b8c0a785850c06) (w 0x5c00886db0da6 0x8f439840058042 0x19402f81030a32 0x1e5c3c880f902c2)))) (q (q (q (w 0x6c3ca80b50f1e 0x940388021032a 0x426280050006 0x460018021164a) (w 0xa0c02381950015 0x4434386d30dd6 0x2e00280210002 0x1baa003c021000e)) (q (w 0x1c36d86e302d2 0x1601080050016 0x1fa003c20300e9 0xd24006833300a2) (w 0x230c0b78101005e 0xc140c38221004e 0x2e00281150046 0x1a006c3570d39))) (q (q (w 0x2440a08a6f0056 0x2ac00f8177029a 0x48c030800b011a 0x61c1108071004e) (w 0x408a8023060a 0x9e40db4007800a 0x13c17b81e9032e 0x454000813d1166)) (q (w 0x1401f815f032a 0x3400380030042 0x132400281150046 0x1a409e811e800f) (w 0x61c0d984010016 0x40018023060a 0x60038005022a 0x600080e10039))))) (q (q (w 0x3c00040038012 0x1e0098000800b 0xda004c3770001 0x16c05280150586) (w 0x62c40f878507f2 0xc00086c70ef2 0x17a43b586d90012 0xc00280070002)) (w 0xc1bb81368007 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2576199 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1224,(R u112 (R u109 Z2356 109) 112),Z3716⟩,⟨(R u1 Z420 1),Z1403,Z2692,Z3916⟩,⟨Z717,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R u18 Z983 18),Z2014,Z3327,Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R u112 Z2476 112),Z3806⟩,⟨(R Z507 u66 66),(R u96 Z1438 96),Z2761,Z3936⟩,⟨(R u96 Z815 96),(R u98 Z1742 98),Z2992,Z4020⟩,⟨Z1039,(R u109 Z2109 109),Z3489,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1499 u95 95) u125 125),Z2804,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),(R Z3093 u59 59),(R Z4039 u107 107)⟩,⟨(R u18 Z1089 18),Z2179,Z3574,Z4155⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1363 u31 31) u59 59),(R u119 Z2633 119),Z3896⟩,⟨Z630,(R u96 Z1539 96),(R u119 Z2895 119),(R Z3974 u79 79)⟩,⟨Z938,(R u34 Z1911 34),Z3220,Z4060⟩,⟨(R u119 Z1159 119),(R u112 Z2268 112),Z3632,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1228 96),(R u109 Z2361 109),Z3745⟩,⟨(R u65 Z437 65),(R Z1415 u32 32),Z2707,Z3920⟩,⟨Z723,(R u98 (R u65 Z1692 65) 98),(R Z2963 u125 125),Z4005⟩,⟨(R u82 Z1000 82),(R u112 Z2051 112),Z3337,(R Z4106 u103 103)⟩⟩,⟨⟨Z159,Z1273,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3828⟩,⟨Z516,(R (R Z1469 u31 31) u61 61),Z2769,(R Z3940 u79 79)⟩,⟨(R u112 (R u96 Z819 96) 112),Z1763,Z2998,Z4026⟩,⟨Z1058,(R u34 Z2131 34),Z3496,Z4142⟩⟩,⟨⟨Z282,(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z590,Z1509,(R u127 (R u119 Z2843 119) 127),Z3959⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z3113,Z4045⟩,⟨(R u82 Z1109 82),(R Z2196 u59 59),Z3579,Z4159⟩⟩,⟨⟨(R u7 Z319 7),Z1369,Z2653,Z3900⟩,⟨(R u109 Z654 109),Z1551,(R Z2911 u128 128),(R Z3978 u79 79)⟩,⟨Z951,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨Z1182,(R u109 Z2309 109),Z3639,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1239,(R u112 Z2369 112),Z3773⟩,⟨(R u65 Z449 65),(R u96 Z1425 96),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u7 Z735 7),(R u98 Z1730 98),Z2968,Z4009⟩,⟨(R u82 Z1010 82),(R u112 Z2057 112),Z3437,(R Z4110 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),Z1282,Z2488,Z3837⟩,⟨Z522,Z1478,Z2788,Z3944⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z1794 u103 103) u107 107),Z3012,Z4030⟩,⟨Z1070,(R u98 Z2148 98),Z3524,Z4146⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1328 82),Z2594,Z3880⟩,⟨Z614,(R Z1521 u32 32),Z2859,(R Z3963 u79 79)⟩,⟨(R u82 Z912 82),(R Z1877 u45 45),(R (R Z3120 u123 123) u128 128),Z4049⟩,⟨(R u82 Z1119 82),Z2233,Z3591,Z4163⟩⟩,⟨⟨Z395,(R (R Z1389 u95 95) u123 123),Z2664,Z3905⟩,⟨Z671,(R u96 Z1649 96),Z2932,Z3982⟩,⟨Z963,(R u98 Z1943 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4090⟩,⟨Z1198,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3661,Z1198⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1251,(R u63 Z2401 63),Z3789⟩,⟨(R Z483 u2 2),Z1429,(R u119 Z2739 119),(R Z3929 u107 107)⟩,⟨Z779,(R u98 Z1736 98),Z2978,Z4015⟩,⟨Z1025,Z2080,Z3464,(R Z4116 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1288,Z2513,Z3854⟩,⟨Z529,(R Z1494 u95 95),Z2795,(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z3017,Z4034⟩,⟨Z1076,(R u98 Z2158 98),Z3553,Z4151⟩⟩,⟨⟨(R u7 Z308 7),Z1337,(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨Z619,(R u96 Z1530 96),(R Z2883 u55 55),(R Z3968 u79 79)⟩,⟨Z922,(R u109 Z1898 109),(R Z3198 u61 61),(R Z4054 u107 107)⟩,⟨(R u7 Z1135 7),(R u112 Z2262 112),Z3596,Z4167⟩⟩,⟨⟨(R Z402 u71 71),Z1394,Z2681,Z3912⟩,⟨Z701,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨Z970,(R u7 Z1965 7),Z3317,Z4094⟩,⟨(R u96 Z1216 96),Z2329,Z3686,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1225 96),(R u112 (R u109 Z2357 109) 112),Z3719⟩,⟨(R u1 Z421 1),Z1404,Z2693,Z3917⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨(R u18 Z985 18),Z2021,Z3328,Z4100⟩⟩,⟨⟨(R u65 Z129 65),Z1262,(R u112 Z2479 112),Z3823⟩,⟨(R Z510 u66 66),(R u96 Z1439 96),Z2762,Z3937⟩,⟨(R u112 Z816 112),(R u98 (R Z1745 u66 66) 98),Z2994,Z4021⟩,⟨Z1044,(R Z2114 u107 107),Z3491,(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R (R Z563 u79 79) u107 107),Z1500,(R u127 (R u119 Z2834 119) 127),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R Z3094 u59 59),Z4042⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3575,Z4156⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1364 u31 31) u59 59),(R Z2644 u123 123),(R Z3897 u79 79)⟩,⟨Z632,(R u96 Z1540 96),Z2897,(R Z3975 u79 79)⟩,⟨Z941,(R u34 Z1916 34),Z3221,Z4061⟩,⟨(R u119 Z1162 119),Z2269,Z3633,(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1231,(R u109 Z2363 109),Z3756⟩,⟨(R u65 Z443 65),(R Z1420 u32 32),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨(R u7 Z726 7),(R u98 (R u65 Z1694 65) 98),(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨(R u82 Z1007 82),(R u112 Z2052 112),Z3339,(R Z4107 u103 103)⟩⟩,⟨⟨Z173,Z1274,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3829⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),Z2781,Z3941⟩,⟨(R u96 Z820 96),Z1764,Z3003,Z4027⟩,⟨Z1063,(R u34 Z2134 34),Z3501,Z4143⟩⟩,⟨⟨Z287,(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z607,Z1510,(R u127 (R u119 Z2847 119) 127),Z3960⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z3117,Z4046⟩,⟨(R u82 Z1113 82),Z2223,Z3582,Z4160⟩⟩,⟨⟨(R u7 Z320 7),Z1370,Z2654,Z3901⟩,⟨(R u109 Z663 109),(R u96 Z1643 96),Z2912,(R Z3979 u79 79)⟩,⟨Z952,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),(R Z4080 u103 103)⟩,⟨Z1186,(R u109 Z2320 109),Z3641,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1242,(R u112 Z2370 112),Z3774⟩,⟨(R u65 Z450 65),(R u96 Z1426 96),(R u119 Z2727 119),Z3926⟩,⟨(R Z747 u31 31),(R u98 Z1731 98),Z2969,Z4010⟩,⟨(R u82 Z1011 82),(R Z2060 u103 103),Z3451,(R Z4111 u103 103)⟩⟩,⟨⟨(R Z191 u66 66),Z1283,Z2499,Z3847⟩,⟨Z524,Z1479,Z2789,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z3013,Z4031⟩,⟨Z1071,(R u98 Z2151 98),Z3539,Z4148⟩⟩,⟨⟨(R u7 Z302 7),(R u82 Z1329 82),Z2598,Z3881⟩,⟨Z616,(R u96 Z1527 96),Z2872,(R Z3964 u79 79)⟩,⟨(R u82 Z914 82),(R u109 Z1886 109),(R (R Z3122 u123 123) u128 128),Z4051⟩,⟨(R u82 Z1120 82),Z2239,Z3593,Z4164⟩⟩,⟨⟨Z398,(R (R Z1390 u95 95) u123 123),Z2665,(R Z3906 u103 103)⟩,⟨Z681,(R u96 (R Z1653 u95 95) 96),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨Z965,(R u98 Z1944 98),(R u63 Z3265 63),Z4091⟩,⟨Z1201,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3665,Z1201⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1254,(R u63 Z2402 63),Z3793⟩,⟨Z486,(R u96 Z1432 96),(R Z2751 u125 125),Z3933⟩,⟨Z782,(R u98 Z1737 98),Z2989,Z4016⟩,⟨Z1027,(R Z2089 u45 45),Z3465,(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),Z2525,Z3858⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),Z2799,(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z3071,Z4036⟩,⟨(R u18 Z1077 18),(R u98 Z2160 98),Z3560,Z4152⟩⟩,⟨⟨(R u7 Z309 7),Z1341,(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨Z620,Z1533,(R Z2884 u55 55),(R (R Z3969 u79 79) u103 103)⟩,⟨Z926,(R Z1901 u103 103),(R Z3199 u61 61),Z4057⟩,⟨(R u7 Z1141 7),Z2265,Z3604,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z403 u71 71),Z1397,Z2682,Z3913⟩,⟨Z706,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2947,Z3991⟩,⟨(R u18 Z972 18),(R u7 Z1971 7),Z3318,Z4095⟩,⟨(R u96 Z1217 96),Z2348,Z3703,(R u96 Z1217 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1226 96),(R u112 (R u109 Z2358 109) 112),Z3722⟩,⟨(R u1 Z423 1),Z1410,Z2696,Z3918⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3996 u107 107)⟩,⟨(R u82 Z997 82),Z2027,Z3333,Z4102⟩⟩,⟨⟨(R Z139 u71 71),Z1265,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3826⟩,⟨Z512,Z1444,Z2767,Z3938⟩,⟨(R u96 Z817 96),Z1746,Z2995,(R Z4022 u103 103)⟩,⟨Z1051,Z2117,Z3493,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z565,Z1507,(R u127 (R u119 Z2837 119) 127),Z3957⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),(R Z3096 u59 59),Z4043⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),Z3577,Z4157⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1366 u31 31) u59 59),Z2647,Z3898⟩,⟨(R u109 Z651 109),(R u96 Z1541 96),Z2901,(R Z3976 u79 79)⟩,⟨Z948,(R u34 Z1917 34),Z3222,Z4062⟩,⟨(R u119 Z1168 119),(R Z2273 u107 107),Z3635,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,(R u112 Z2367 112),Z3763⟩,⟨(R u65 Z446 65),(R u96 Z1421 96),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z728,(R u98 (R u65 Z1695 65) 98),Z2965,Z4007⟩,⟨(R u82 Z1008 82),(R u112 Z2054 112),Z3341,(R Z4108 u103 103)⟩⟩,⟨⟨Z185,Z1277,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3830⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),Z2782,Z3942⟩,⟨(R u112 Z821 112),Z1768,Z3004,Z4028⟩,⟨Z1064,(R u34 Z2135 34),Z3506,Z4144⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z612,Z1519,(R u127 (R u119 Z2850 119) 127),(R Z3961 u79 79)⟩,⟨(R u82 Z909 82),Z1852,(R (R Z3118 u123 123) u128 128),Z4047⟩,⟨(R u82 Z1114 82),Z2226,Z3586,Z4161⟩⟩,⟨⟨(R u7 Z363 7),Z1381,Z2655,Z3902⟩,⟨(R u109 Z664 109),(R u96 Z1644 96),Z2921,(R Z3980 u79 79)⟩,⟨Z960,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),(R Z4081 u107 107)⟩,⟨Z1189,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3644,Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1247,(R u112 Z2371 112),Z3784⟩,⟨(R u65 Z452 65),(R u96 Z1427 96),(R u119 Z2729 119),Z3927⟩,⟨Z777,(R u98 Z1732 98),Z2972,Z4012⟩,⟨(R u82 Z1012 82),Z2064,Z3462,(R Z4112 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1285,Z2511,Z3848⟩,⟨Z525,Z1481,Z2793,Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z3015,Z4032⟩,⟨Z1072,(R u98 Z2154 98),Z3540,Z4149⟩⟩,⟨⟨(R u7 Z305 7),(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨Z617,(R u96 Z1528 96),(R Z2880 u55 55),(R Z3965 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),(R Z3123 u128 128),Z4052⟩,⟨(R u82 Z1121 82),Z2243,Z3594,Z4165⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1392 u95 95) u123 123),Z2673,(R Z3907 u107 107)⟩,⟨Z692,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨Z966,(R u98 Z1948 98),(R u63 Z3266 63),Z4092⟩,⟨(R u96 Z1210 96),(R (R u109 Z2327 109) u125 125),Z3670,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1256,(R u112 Z2472 112),Z3801⟩,⟨Z497,(R u96 Z1433 96),Z2753,Z3934⟩,⟨Z788,(R u98 Z1739 98),Z2990,Z4017⟩,⟨Z1037,(R u109 Z2096 109),Z3467,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2537,Z3859⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),Z2800,Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z3086,Z4037⟩,⟨(R u18 Z1081 18),(R u98 Z2161 98),Z3570,Z4153⟩⟩,⟨⟨(R u7 Z310 7),Z1344,Z2624,Z3886⟩,⟨Z621,Z1535,(R u119 Z2891 119),(R (R Z3970 u79 79) u107 107)⟩,⟨Z934,Z1905,(R Z3200 u61 61),Z4058⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2266 112),Z3613,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z404 u71 71),Z1398,Z2690,Z3914⟩,⟨Z715,Z1659,Z2948,Z3992⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),Z3319,Z4096⟩,⟨(R u96 Z1222 96),Z2349,Z3704,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1227,(R u112 (R u109 Z2359 109) 112),Z3724⟩,⟨(R u65 Z434 65),Z1414,Z2700,(R Z3919 u79 79)⟩,⟨Z721,(R u98 (R u65 Z1689 65) 98),(R Z2962 u123 123),Z4004⟩,⟨(R u82 Z998 82),Z2030,Z3335,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨Z158,Z1268,(R u112 (R Z2483 u111 111) 112),Z3827⟩,⟨Z513,Z1447,Z2768,Z3939⟩,⟨(R u112 Z818 112),Z1751,Z2997,(R Z4023 u107 107)⟩,⟨Z1057,(R u34 Z2125 34),Z3495,(R Z4123 u107 107)⟩⟩,⟨⟨(R Z244 u71 71),Z1311,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z588,Z1508,(R u127 (R u119 Z2841 119) 127),Z3958⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),Z3112,Z4044⟩,⟨(R u82 Z1107 82),(R Z2195 u59 59),Z3578,Z4158⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1367 u31 31) u59 59),Z2652,Z3899⟩,⟨(R u109 Z653 109),(R u96 Z1542 96),Z2904,(R Z3977 u79 79)⟩,⟨Z949,(R u34 Z1922 34),Z3223,Z4063⟩,⟨(R (R Z1176 u71 71) u95 95),(R u109 Z2307 109),Z3637,(R (R Z1176 u71 71) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1236,(R u112 Z2368 112),Z3769⟩,⟨(R u65 Z447 65),Z1424,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u7 Z729 7),(R u34 (R Z1729 u2 2) 34),Z2966,Z4008⟩,⟨(R u82 Z1009 82),(R u112 Z2055 112),Z3412,(R Z4109 u103 103)⟩⟩,⟨⟨Z186,Z1280,(R (R u112 Z2487 112) u128 128),Z3835⟩,⟨Z519,(R (R Z1473 u31 31) u61 61),Z2787,Z3943⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z1793 u103 103) u107 107),Z3010,Z4029⟩,⟨Z1069,(R u98 Z2145 98),Z3517,Z4145⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z613,Z1520,(R u119 (R Z2855 u103 103) 119),(R Z3962 u79 79)⟩,⟨(R u82 Z910 82),Z1855,(R (R Z3119 u123 123) u128 128),Z4048⟩,⟨(R u82 Z1115 82),Z2231,Z3589,Z4162⟩⟩,⟨⟨Z392,(R Z1388 u95 95),Z2656,Z3904⟩,⟨(R Z665 u79 79),(R u96 Z1646 96),Z2922,Z3981⟩,⟨Z961,(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),(R Z4082 u107 107)⟩,⟨Z1192,(R (R u109 Z2324 109) u111 111),Z3651,Z1192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1248,(R u63 Z2399 63),Z3787⟩,⟨Z471,Z1428,(R u119 Z2730 119),(R Z3928 u103 103)⟩,⟨Z778,(R u98 Z1735 98),Z2977,Z4014⟩,⟨Z1023,Z2067,Z3463,(R Z4113 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1286,Z2512,Z3849⟩,⟨Z528,Z1490,Z2794,Z3948⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z3016,Z4033⟩,⟨Z1074,(R u98 Z2157 98),Z3543,Z4150⟩⟩,⟨⟨(R u7 Z306 7),(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨Z618,(R u96 Z1529 96),(R Z2881 u55 55),(R Z3967 u79 79)⟩,⟨Z917,Z1888,Z3177,(R Z4053 u103 103)⟩,⟨Z1129,(R u112 Z2261 112),Z3595,Z4166⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1393 u95 95) u123 123),Z2678,Z3911⟩,⟨Z695,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨Z967,(R u98 Z1949 98),(R u63 Z3269 63),Z4093⟩,⟨(R u96 Z1213 96),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3684,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1259,(R u112 Z2474 112),Z3803⟩,⟨Z498,(R u96 Z1437 96),Z2755,Z3935⟩,⟨Z814,(R u98 Z1740 98),Z2991,Z4018⟩,⟨Z1038,(R u109 Z2097 109),Z3488,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2538,Z3860⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1497 u95 95) u125 125),Z2802,Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R Z3092 u59 59),(R Z4038 u103 103)⟩,⟨(R u18 Z1082 18),Z2172,Z3572,Z4154⟩⟩,⟨⟨(R u7 Z314 7),Z1349,(R u119 Z2627 119),Z3895⟩,⟨Z624,(R u96 Z1538 96),(R u119 Z2892 119),(R Z3973 u79 79)⟩,⟨Z935,(R u34 Z1906 34),(R Z3201 u61 61),Z4059⟩,⟨Z1156,(R u112 Z2267 112),Z3620,Z1156⟩⟩,⟨⟨Z405,Z1402,Z2691,Z3915⟩,⟨Z716,(R u34 (R u1 Z1663 1) 34),Z2958,(R Z3993 u103 103)⟩,⟨(R u18 Z981 18),Z2011,Z3325,Z4098⟩,⟨(R u96 Z1223 96),(R (R Z2351 u45 45) u48 48),Z3706,(R u96 Z1223 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
