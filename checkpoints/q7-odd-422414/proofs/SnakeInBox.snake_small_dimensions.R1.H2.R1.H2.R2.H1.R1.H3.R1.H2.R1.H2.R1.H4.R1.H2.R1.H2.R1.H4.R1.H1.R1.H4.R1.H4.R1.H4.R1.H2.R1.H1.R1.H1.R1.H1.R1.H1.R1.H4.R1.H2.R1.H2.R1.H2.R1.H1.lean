import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133052584837166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 53332287348809) (lf 3293443)) (node (node (lf 81605370723237347941498886) (lf 128657491050586) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 101716906541208) (lf 139103322218701) (lf 3244349)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 132506789404873) (lf 3408241)) (node (lf 3825541159) (lf 6510207049) (lf 16443662515) (lf 15369175064))) (node (node (node (lf 4764852231) (lf 13825065027) (lf 4764852231) (lf 4764852231)) (lf 16174686381) (lf 123709622509721) (lf 3277077)) (node (node (lf 5570207763) (lf 15705350250) (lf 5570207763) (lf 5570207763)) (lf 33539064504349) (lf 778319) (lf 3457359)) (node (lf 14832345243) (lf 15638012041) (lf 129207851638955) (lf 3506553)) (node (lf 32438747504683) (lf 63228026216531) (lf 112434676557187076642734132) (lf 123155772080156))) (node (node (node (lf 900812294115631238) (lf 16107724912) (lf 900812294115631238) (lf 900812294115631238)) (lf 133603213598867) (lf 121510733439131) (lf 3260709)) (node (node (lf 46731190542357) (lf 15704457322) (lf 46731190542357) (lf 46731190542357)) (lf 1630403) (lf 827491) (lf 3490139)) (node (lf 1843345) (lf 120410416439435) (lf 110016824881924623227781164) (lf 3277185)) (node (lf 8633913991695816810658) (lf 8929206032956583854226) (lf 13872528070710125199416) (lf 13825761358))) (node (node (node (lf 11476885643) (lf 13825409102) (lf 11476885643) (lf 11476885643)) (lf 1098979476296319124) (lf 68725718605853) (lf 3277107)) (node (lf 1269787) (lf 56630687948871) (lf 15638257831) (lf 3506535)) (node (lf 1876141) (lf 15906480269) (lf 132507057856689) (lf 131951059927056)) (node (lf 1062946280693907596) (lf 9003002018649834406036) (lf 16980541660) (lf 983075)))) (node (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (lf 26941189333009) (lf 48934106505241) (lf 3449251)) (node (node (lf 113811198713999) (lf 138553095848026) (lf 113811198713999) (lf 113811198713999)) (lf 33539064422427) (lf 139103053652125) (lf 3547567)) (node (lf 120409073885339) (lf 5973286983) (lf 1049465172316979368) (lf 3539313)) (node (lf 7046832169) (lf 6510206993) (lf 16309313715) (lf 133051108442136))) (node (node (node (lf 11208302727) (lf 14630469699) (lf 11208302727) (lf 11208302727)) (lf 16174686353) (lf 1008925627905638552) (lf 3522841)) (node (node (lf 10109185075051814354963) (lf 16242221170) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 68723570860061) (lf 15101305049) (lf 3293523)) (node (lf 19193905178) (lf 43435877294091) (lf 1062978719843958954) (lf 3375485)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 1135041812513980628) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 1597560) (lf 1812062219) (lf 1812062219)) (lf 1482805) (lf 990912328639266970) (lf 3260711)) (node (node (lf 954848893111279762) (lf 138554572243056) (lf 954848893111279762) (lf 954848893111279762)) (lf 11953940565911115726914) (lf 1876195) (lf 3375457)) (node (lf 417827) (lf 8634004080183119200394) (lf 139104127639757) (lf 10939924496)) (node (lf 1417261) (lf 5704933397) (lf 2072701) (lf 14631067738))) (node (node (node (lf 24740957921293) (lf 14362124374) (lf 24740957921293) (lf 24740957921293)) (lf 20804206630) (lf 105180088500219139439820828) (lf 3424567)) (node (lf 6107144219) (lf 98530627489893313900199942) (lf 127008828350631) (lf 3359083)) (node (lf 3154452519) (lf 5302181903) (lf 16175136944) (lf 85772107743256)) (node (lf 25841409253391) (lf 1540282755513507922) (lf 25636634718) (lf 102266258800686)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 66526426865689) (lf 3383707)) (node (node (lf 927820697673220230) (lf 128657893703776) (lf 927820697673220230) (lf 927820697673220230)) (lf 1414163272302936090) (lf 6510338139) (lf 3260741)) (node (lf 981870491076804746) (lf 860233) (lf 59930565173291) (lf 3539315)) (node (lf 15637749927) (lf 7584096329) (lf 2007157) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 7717953587) (lf 51133398278219) (lf 3408159)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 11658900734477227950124) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 10537345169) (lf 58829979607051) (lf 62129722712141) (lf 3539325)) (node (lf 102816082665643) (lf 118211795902611) (lf 1990887) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 7852171315) (lf 120410617757850) (lf 3309867)) (node (lf 117657945956498) (lf 1745097) (lf 1892455) (lf 3514795)) (node (lf 1466531) (lf 6241755211) (lf 8855504637150434525356) (lf 13087408144)) (node (lf 4094042157) (lf 6241820693) (lf 68727329235005) (lf 15435874339))) (node (node (node (lf 3154255887) (lf 131955757547606) (lf 3154255887) (lf 3154255887)) (lf 8120639541) (lf 139103322218715) (lf 3178809)) (node (lf 50031738724379) (lf 127007486189767) (lf 66528037642343) (lf 3506539)) (node (lf 6912532487) (lf 13893189830) (lf 64329148555315) (lf 102264782405656)) (node (lf 1360112928808026126) (lf 14564384979) (lf 8658034801) (lf 117659421818926)))) (node (node (node (node (lf 1006706695) (lf 131953878499386) (lf 1006706695) (lf 1006706695)) (lf 11879702673) (lf 66526426767385) (lf 3244303)) (node (node (lf 11879456911) (lf 138553498501216) (lf 11879456911) (lf 11879456911)) (lf 12550815898) (lf 6376087631) (lf 3211591)) (node (lf 33537051025429) (lf 14564270279) (lf 1630361895557480490) (lf 3375481)) (node (lf 12416524425) (lf 50033618231379) (lf 68727597867093) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 7717937171) (lf 12765570287955625000986) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 15436021862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 581699) (lf 8634112179769926238370) (lf 3359067)) (node (lf 1843357) (lf 129206509478091) (lf 59930564993069) (lf 3441023)) (node (lf 129205167055019) (lf 120410953375891) (lf 66528306077785) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 126457662455886) (lf 13624254603) (lf 13624254603)) (lf 12416622771) (lf 68725987057755) (lf 3457327)) (node (lf 1261056277933662228) (lf 1876181) (lf 1612345848116068390) (lf 3342691)) (node (lf 1417385) (lf 893005) (lf 7584194665) (lf 123154966773776)) (node (lf 11611234445) (lf 16443416787) (lf 14020102025498287898684) (lf 16107044899))) (node (node (node (lf 5301723147) (lf 123159932829786) (lf 5301723147) (lf 5301723147)) (lf 66524279021593) (lf 139103053766861) (lf 3440955)) (node (lf 6107127819) (lf 127008023109831) (lf 66528037642313) (lf 3309933)) (node (lf 127005338427527) (lf 13893157006) (lf 1666395641519685682) (lf 117657945423896)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3162371) (lf 15369355310))))) (node (node (node (node (node (lf 1138823) (lf 11677925422) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 66526963769431) (lf 3326211)) (node (node (lf 113809185431691) (lf 131956025983066) (lf 113809185431691) (lf 113809185431691)) (lf 1531963) (lf 123709890863261) (lf 3277117)) (node (lf 120407060603027) (lf 8486466154191170060422) (lf 132506789404841) (lf 3441009)) (node (lf 2751782921) (lf 7583948873) (lf 134706483716275) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 4765048839) (lf 4765048839)) (lf 11879653521) (lf 119311441666201) (lf 3375385)) (node (node (lf 3422773267) (lf 16107044965) (lf 3422773267) (lf 3422773267)) (lf 68723570860085) (lf 1843297) (lf 3490127)) (node (lf 6375563279) (lf 1044953874296258696) (lf 129758144512202) (lf 3539321)) (node (lf 58827026571307) (lf 50033618214931) (lf 139104664576213) (lf 10469810204))) (node (node (node (lf 900812294652502150) (lf 16241279043) (lf 900812294652502150) (lf 900812294652502150)) (lf 837768498751226002) (lf 121510733373595) (lf 3309861)) (node (node (lf 10182981059645553156114) (lf 138554169589866) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1663171) (lf 860261) (lf 3539291)) (node (lf 123155772539024) (lf 129206509461643) (lf 139104396091627) (lf 83572547584016)) (node (lf 8633859947400709554314) (lf 1744981) (lf 13872528070710125068344) (lf 14362001443))) (node (node (node (lf 13624369291) (lf 138552290541646) (lf 13624369291) (lf 13624369291)) (lf 3825623079) (lf 68725987057749) (lf 3309875)) (node (lf 1946378259) (lf 47834057990151) (lf 128108608413863) (lf 3539303)) (node (lf 1876149) (lf 1695823) (lf 16175169768) (lf 133050571571216)) (node (lf 1433647) (lf 1761367) (lf 16980476124) (lf 1335416)))) (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 62125695688745) (lf 66526426882073) (lf 3482023)) (node (node (lf 113811198697611) (lf 15033213024) (lf 113811198697611) (lf 113811198697611)) (lf 32439015923739) (lf 8265136760400524181660) (lf 3178821)) (node (lf 120409073868947) (lf 7047028807) (lf 1080992018976014504) (lf 3359091)) (node (lf 7046897705) (lf 7583948817) (lf 16309182643) (lf 10201530392))) (node (node (node (lf 10134610055) (lf 14631329882) (lf 10134610055) (lf 10134610055)) (lf 8855234388183685070992) (lf 977398781112287384) (lf 3244315)) (node (node (lf 10403094675) (lf 983141) (lf 10403094675) (lf 10403094675)) (lf 68723570810909) (lf 15101296856) (lf 3342675)) (node (lf 157236471218190) (lf 58829979623499) (lf 129207784521898) (lf 3391869)) (node (lf 58827026554891) (lf 102158438002440724053245970) (lf 1135041812513980596) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 3825639475) (lf 120960977617050) (lf 3309863)) (node (node (lf 954862087519273109) (lf 16241328242) (lf 954862087519273109) (lf 954862087519273109)) (lf 1646787) (lf 1908965) (lf 3408225)) (node (lf 811043) (lf 8634058123378647646346) (lf 139104127639725) (lf 95667175669776)) (node (lf 3288703019) (lf 6241853525) (lf 70926889558109) (lf 15033172003))) (node (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 20804157478) (lf 105181121517887267174711324) (lf 3473719)) (node (lf 32437539397651) (lf 98531217785703672605851654) (lf 15503777959) (lf 3391851)) (node (lf 6912548903) (lf 43435743043599) (lf 132506990739632) (lf 10200834072)) (node (lf 1360113478899417126) (lf 1540282755513507910) (lf 8658067577) (lf 11677491246)))) (node (node (node (node (lf 1597587) (lf 12483076154) (lf 1597587) (lf 1597587)) (lf 11879702697) (lf 66526963769417) (lf 3424519)) (node (node (lf 927837190347636870) (lf 131956428636256) (lf 927837190347636870) (lf 927837190347636870)) (lf 1414162721943142426) (lf 6510338135) (lf 3293509)) (node (lf 981886983818403986) (lf 598025) (lf 1630362445917470794) (lf 3309941)) (node (lf 12416589993) (lf 7583899665) (lf 68727597867123) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 1597541) (lf 13356032135) (lf 13356032135)) (lf 63225475784723) (lf 51133398278171) (lf 3440927)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 11658900734476825231388) (lf 106994141352965631956762658) (lf 3473751)) (node (lf 1286297) (lf 99739700883462732043010058) (lf 62129722712109) (lf 3359103)) (node (lf 102815948431499) (lf 133605361361107) (lf 1990871) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 123159127523406) (lf 5033517067) (lf 5033517067)) (lf 4094107701) (lf 1810525) (lf 3359023)) (node (lf 117657945956486) (lf 1876169) (lf 57731273252903) (lf 3539297)) (node (lf 1859747) (lf 7315497035) (lf 9298226494919463764140) (lf 113259361976336)) (node (lf 7315267629) (lf 7852433429) (lf 14020102025498824900700) (lf 15436374118))) (node (node (node (lf 5301739535) (lf 133055269191766) (lf 5301739535) (lf 5301739535)) (lf 3825541145) (lf 123709890977949) (lf 3309881)) (node (lf 3959644179) (lf 113812943986823) (lf 62129454243881) (lf 3539307)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 64329148424243) (lf 10201096216)) (node (lf 97318524510375) (lf 14564384967) (lf 8658034785) (lf 119858445107246)))) (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 16174686383) (lf 123709622509781) (lf 3457297)) (node (node (lf 792713258540826760) (lf 15435874405) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550750362) (lf 778331) (lf 3293511)) (node (lf 10478164980977407000588) (lf 15638012103) (lf 130307900334283) (lf 3408249)) (node (lf 15637881001) (lf 63227757764691) (lf 68727597867061) (lf 113260167282716))) (node (node (node (lf 40133852274697) (lf 15704342595) (lf 40133852274697) (lf 40133852274697)) (lf 92487031319405306755432466) (lf 12765570287955624935450) (lf 3178789)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 614467) (lf 8929260084949279064226) (lf 3391835)) (node (lf 1253521) (lf 113813212455051) (lf 68727060930637) (lf 3473791)) (node (lf 129204361715851) (lf 133605361344659) (lf 66528306077753) (lf 1597475))) (node (node (node (lf 10403045515) (lf 128656685744206) (lf 10403045515) (lf 10403045515)) (lf 12148170901) (lf 53332555816989) (lf 3506479)) (node (lf 1261056277933662216) (lf 1026937276964864194) (lf 1612345298024710182) (lf 3359079)) (node (lf 1482921) (lf 14832738507) (lf 62129722695729) (lf 9664503824)) (node (lf 15906218155) (lf 14832836821) (lf 139104664527069) (lf 16107462768))) (node (node (node (lf 3154239495) (lf 14630559834) (lf 3154239495) (lf 3154239495)) (lf 11511308765289616048152) (lf 139103053766813) (lf 3473723)) (node (lf 6107389979) (lf 118211393151111) (lf 66528037642281) (lf 3342701)) (node (lf 783718705347707014) (lf 113813011087502) (lf 1666395090623021106) (lf 119856968712216)) (node (lf 96768768688294) (lf 1777753) (lf 3187075) (lf 126455514972206))))) (node (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (lf 26941189365777) (lf 53332287348761) (lf 3350935)) (node (node (lf 96216999387271) (lf 133055537627226) (lf 96216999387271) (lf 96216999387271)) (lf 33539064487979) (lf 139103322218653) (lf 3326269)) (node (lf 102814874558603) (lf 1646665) (lf 132506789159081) (lf 3457393)) (node (lf 3825606697) (lf 5302198289) (lf 134706483585203) (lf 128653061865496))) (node (node (node (lf 9666409167489381498887) (lf 14362001475) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 16174686377) (lf 123709622493337) (lf 3424537)) (node (node (lf 5570256915) (lf 16108003440) (lf 5570256915) (lf 5570256915)) (lf 33539064438813) (lf 6510321753) (lf 3162451)) (node (lf 19193348110) (lf 1663051) (lf 129758144512170) (lf 3187075)) (node (lf 58827831877675) (lf 63227757748243) (lf 139104664576181) (lf 15369207836))) (node (node (node (lf 1138699) (lf 16241942642) (lf 1138699) (lf 1138699)) (lf 1089973376486105250) (lf 120410684874907) (lf 3326245)) (node (node (lf 117108525670547) (lf 133057014022256) (lf 117108525670547) (lf 117108525670547)) (lf 1728707) (lf 893029) (lf 3244381)) (node (lf 319523) (lf 129207314768011) (lf 132507057873101) (lf 85771570872336)) (node (lf 8633913990596238000266) (lf 5973385299) (lf 13872496542763149099064) (lf 14362632278))) (node (node (node (lf 13624500363) (lf 119861129461846) (lf 13624500363) (lf 13624500363)) (lf 170428060811302) (lf 68725987057741) (lf 3359031)) (node (lf 1946378251) (lf 56630151012359) (lf 15504007367) (lf 3211625)) (node (lf 1026919682631073954) (lf 5302214727) (lf 132506990739632) (lf 9664659472)) (node (lf 26941189349415) (lf 48934106587207) (lf 139104597410012) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 66526963769429) (lf 3514795)) (node (node (lf 113811198697607) (lf 15369764960) (lf 113811198697607) (lf 113811198697607)) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 3195205)) (node (lf 120409073868939) (lf 4899528713) (lf 1925227) (lf 3391859)) (node (lf 11879653543) (lf 7584096333) (lf 133605898215603) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 1008925627905540248) (lf 3391773)) (node (node (lf 12013707411) (lf 1876088) (lf 12013707411) (lf 12013707411)) (lf 68723570745373) (lf 1859683) (lf 3359063)) (node (lf 19193905166) (lf 58829979639883) (lf 1941613) (lf 3416479)) (node (lf 90067113590792198824411146) (lf 102158438020455122562727954) (lf 1103514964915290292) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 4094074931) (lf 120960977551514) (lf 3162411)) (node (node (lf 118207768879251) (lf 138554706460786) (lf 118207768879251) (lf 118207768879251)) (lf 1679555) (lf 1941733) (lf 3440993)) (node (lf 1368227) (lf 1679437) (lf 139104396091597) (lf 102264245534736)) (node (lf 4094009387) (lf 7852466261) (lf 70926889558077) (lf 15033720928))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 123709890978005) (lf 3506487)) (node (lf 50029725442067) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 3441003)) (node (lf 3154436103) (lf 12322848423038629232654) (lf 1990771) (lf 10939990040)) (node (lf 1360113478899417102) (lf 1540282755446358086) (lf 8658067569) (lf 13087653934)))) (node (node (node (node (lf 873787397950750854) (lf 126456320278586) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524493969) (lf 53332287234073) (lf 3211529)) (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 102816351084699) (lf 794719) (lf 3342661)) (node (lf 981886983818403978) (lf 7047159881) (lf 1630362445917470762) (lf 3342709)) (node (lf 11879653513) (lf 7584096273) (lf 66528306159701) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 1876163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959840787) (lf 51133398212635) (lf 3473695)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 1515697) (lf 106994141370980030466244642) (lf 3490135)) (node (lf 15100780697) (lf 99740291179273090748661770) (lf 68726792478797) (lf 3383707)) (node (lf 129205167038635) (lf 133604958691475) (lf 1892567) (lf 11678277678))) (node (node (node (lf 80396297311661228071944203) (lf 13825253454) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7852204085) (lf 53332555817045) (lf 3408175)) (node (lf 117657878806662) (lf 1745101) (lf 1612345848116297798) (lf 3162467)) (node (lf 10773348927599370633250) (lf 5167996941) (lf 9298240007367613317292) (lf 117657408552976)) (node (lf 7315365933) (lf 14564368595) (lf 14020102025498824900668) (lf 15704342563))) (node (node (node (lf 43433863553039) (lf 14362280022) (lf 43433863553039) (lf 43433863553039)) (lf 8120639529) (lf 139103053766869) (lf 3359035)) (node (lf 6107127827) (lf 118210990497927) (lf 66527500755017) (lf 3178861)) (node (lf 96218610196615) (lf 113813011087502) (lf 1666395641519816786) (lf 13087473688)) (node (lf 97318524510351) (lf 14430134471) (lf 8657969249) (lf 123156980039726)))) (node (node (node (node (lf 4764803079) (lf 12483231802) (lf 4764803079) (lf 4764803079)) (lf 132503030849681) (lf 119311441764505) (lf 3424531)) (node (node (lf 1812111379) (lf 15436914790) (lf 1812111379) (lf 1812111379)) (lf 102816283967642) (lf 6376054863) (lf 3162443)) (node (lf 10478164998020038606868) (lf 13490512009) (lf 130307900334251) (lf 3424633)) (node (lf 15637749897) (lf 63228026200147) (lf 112434528969722038816768052) (lf 117658213859356))) (node (node (node (lf 9740205152083120300038) (lf 15705071722) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816485367955) (lf 12765570287405265141786) (lf 3195173)) (node (node (lf 15944596496403) (lf 131957099724906) (lf 15944596496403) (lf 15944596496403)) (lf 680003) (lf 8929278099347788546210) (lf 3440987)) (node (lf 15100747921) (lf 129207314784459) (lf 68727060930605) (lf 3506559)) (node (lf 129205167022219) (lf 8043744303020015894674) (lf 66528305946681) (lf 1597603))) (node (node (node (lf 11476787339) (lf 131955220676686) (lf 11476787339) (lf 11476787339)) (lf 16443154611) (lf 68725718605909) (lf 3522863)) (node (lf 10268893321) (lf 1630279) (lf 15638257891) (lf 3424615)) (node (lf 1876137) (lf 15906480331) (lf 7584161841) (lf 126453501706256)) (node (lf 15906250925) (lf 16443449557) (lf 139104597410012) (lf 16241279011))) (node (node (node (lf 5301723143) (lf 15369715802) (lf 5301723143) (lf 5301723143)) (lf 12416622745) (lf 139103322218709) (lf 3506491)) (node (lf 50031738707979) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 1035920284480454790) (lf 6510207053) (lf 16443662563) (lf 123155503644696)) (node (lf 96768768688270) (lf 53332287348821) (lf 3195139) (lf 128654538260526))))) (node (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 62125695688749) (lf 66526426882121) (lf 3416479)) (node (node (lf 113809185431687) (lf 14630715482) (lf 113809185431687) (lf 113809185431687)) (lf 33539064487963) (lf 139103053717661) (lf 3350935)) (node (lf 120407060603019) (lf 598087) (lf 1080992019110461608) (lf 3482023)) (node (lf 3288670217) (lf 7584096335) (lf 16309313747) (lf 131951596797976))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 123709622395033) (lf 3490073)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 68723570860077) (lf 12987084341976450695256) (lf 3277139)) (node (lf 157236471218190) (lf 58829174317131) (lf 129758144315562) (lf 3219847)) (node (lf 32438747488267) (lf 63228026183699) (lf 139104664330421) (lf 126454307012636))) (node (node (node (lf 2885787659) (lf 983107) (lf 2885787659) (lf 2885787659)) (lf 1089970077883973778) (lf 120960977617098) (lf 3211559)) (node (node (lf 117108525703317) (lf 16107110512) (lf 117108525703317) (lf 117108525703317)) (lf 1859779) (lf 958565) (lf 3318163)) (node (lf 352291) (lf 8043708269824413548682) (lf 132507057873069) (lf 9663963152)) (node (lf 8633913991695749628042) (lf 6241820755) (lf 13872528070709319761976) (lf 14630469667))) (node (node (node (lf 15944059559947) (lf 123159664394326) (lf 15944059559947) (lf 15944059559947)) (lf 20804206642) (lf 68725987057693) (lf 3408183)) (node (lf 3959660571) (lf 56630687883271) (lf 15504007335) (lf 3342697)) (node (lf 1368103) (lf 5302214671) (lf 16175169712) (lf 138548129792016)) (node (lf 26941189316623) (lf 12617996333166656897094) (lf 1056863) (lf 16912769148)))) (node (node (node (node (lf 1597579) (lf 119859250413626) (lf 1597579) (lf 1597579)) (lf 11879702701) (lf 53332287332377) (lf 3547567)) (node (node (lf 783705509597364358) (lf 126458870415456) (lf 783705509597364358) (lf 783705509597364358)) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3227973)) (node (lf 837755303000948874) (lf 729161) (lf 59930565173323) (lf 3424627)) (node (lf 12416524455) (lf 7583932433) (lf 1099011914909499570) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 1794139) (lf 3359007)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 11658617006051033448476) (lf 63229100089443) (lf 3408215)) (node (lf 157236471218190) (lf 58829174300683) (lf 68727060930667) (lf 3441021)) (node (lf 90068884478223274941366282) (lf 120410953392339) (lf 9298262528114529304756) (lf 10469965852))) (node (node (node (lf 2885902347) (lf 117661569302606) (lf 2885902347) (lf 2885902347)) (lf 3557187605) (lf 990912328639266970) (lf 3244331)) (node (node (lf 118207768879239) (lf 16912449656) (lf 118207768879239) (lf 118207768879239)) (lf 1679561) (lf 2007269) (lf 3490145)) (node (lf 1400995) (lf 630859) (lf 139104396091565) (lf 9664225296)) (node (lf 7315234859) (lf 7852499029) (lf 68727329366109) (lf 1876003))) (node (node (node (lf 1140973575) (lf 128657222615126) (lf 1140973575) (lf 1140973575)) (lf 3825639449) (lf 123709890977997) (lf 3522871)) (node (lf 32437539397643) (lf 118211393167559) (lf 1908841) (lf 3457387)) (node (lf 6912598055) (lf 113813078204559) (lf 64329148555347) (lf 95667712540696)) (node (lf 1360113478899384334) (lf 119311441748167) (lf 8658067553) (lf 113261375242286)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 66526963769369) (lf 3391755)) (node (node (lf 10035244958226898321416) (lf 15033368672) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12550815914) (lf 6376087639) (lf 3162439)) (node (lf 1286173) (lf 7047028745) (lf 1630362445917274154) (lf 3252619)) (node (lf 15637815465) (lf 1728595) (lf 66528306159669) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 15435874371) (lf 13745036271623) (lf 13745036271623)) (lf 7718002739) (lf 12765570287955625001034) (lf 3490079)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 1507504) (lf 133606435250403) (lf 3539287)) (node (lf 1286289) (lf 120410416455883) (lf 68726792478765) (lf 3408255)) (node (lf 102816082649227) (lf 133605361377491) (lf 16242229462) (lf 12482723875))) (node (node (node (lf 10403029131) (lf 15369617486) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 53332555817037) (lf 3440943)) (node (lf 1253401) (lf 1876173) (lf 1612345848116297766) (lf 3309923)) (node (lf 1384611) (lf 761933) (lf 1974385) (lf 119856431841296)) (node (lf 11879686315) (lf 14832804051) (lf 14020102025498824769596) (lf 15704809578))) (node (node (node (lf 3154239499) (lf 138552827412566) (lf 3154239499) (lf 3154239499)) (lf 8120639513) (lf 121510733455517) (lf 3391803)) (node (lf 3959644171) (lf 127007083520135) (lf 66527500754985) (lf 3244397)) (node (lf 127005338443943) (lf 13893189774) (lf 1666395641519816754) (lf 113259898847256)) (node (lf 97318524477583) (lf 14430134423) (lf 14167680481138641338464) (lf 11677769774)))) (node (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 11879686289) (lf 123709622509769) (lf 3178773)) (node (node (lf 3422724115) (lf 15704342629) (lf 3422724115) (lf 3422724115)) (lf 102816283967642) (lf 778327) (lf 3342667)) (node (lf 10478164998020038606860) (lf 15638143177) (lf 130307900137643) (lf 3449251)) (node (lf 1400875) (lf 63227623530515) (lf 112434676543674628493180980) (lf 119857237147676))) (node (node (node (lf 756688309946753158) (lf 16107044931) (lf 756688309946753158) (lf 756688309946753158)) (lf 133603213615283) (lf 121510733439179) (lf 3227941)) (node (node (lf 29139004497941) (lf 133056611369066) (lf 29139004497941) (lf 29139004497941)) (lf 811075) (lf 1876069) (lf 3473755)) (node (lf 1843353) (lf 129207314800843) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 6862972516324592599178) (lf 8929188018558074372242) (lf 13872528070710125199448) (lf 13825064995))) (node (node (node (lf 13624270987) (lf 133054732320846) (lf 13624270987) (lf 13624270987)) (lf 16443187381) (lf 51133398294557) (lf 3162419)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 15638257863) (lf 3457383)) (node (lf 1482925) (lf 15906611405) (lf 13577380161132188991536) (lf 128652524994576)) (node (lf 15906218125) (lf 16443482325) (lf 16980541676) (lf 16241680498))) (node (node (node (lf 5301985295) (lf 126458467762266) (lf 5301985295) (lf 5301985295)) (lf 12416524441) (lf 123709890928797) (lf 3522875)) (node (lf 85232590957988797898440714) (lf 7896134315035445444742) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 1384489) (lf 7583948877) (lf 16443662547) (lf 10201374744)) (node (lf 96768768655502) (lf 66526426882133) (lf 3227907) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23463ac820d0fe9 0x135a469c38710c1 0x7b246ac1450296 0x1cd436d48d780e2) (w 0x18be39a862e8db7 0xdda46cc71f0cad 0x13c444b48db80ba 0x105c3c148dd911e)) (q (w 0x238607d812891bf 0x223a471c05d011d 0x1c7246fc8b911be 0x1c7c38148e58e3e) (w 0x3ec40847038e3a 0x170c307872291cf 0x108c16d48e98c72 0x194e39a86528847))) (q (q (w 0x23ae38e871f0d99 0x2052476c4f10b7d 0x1b22477c87f01f6 0x1ccc2f448f18c5e) (w 0x1cd438c48f38c22 0x23de036837691eb 0x1b2447cc7350e65 0x1b6c38c48fb8bd2)) (q (w 0x13c447684d511fb 0x19d639a867491ff 0x240645a83950eb9 0x55434986c70c85) (w 0x182c36f49038592 0x1c62483c4db120b 0x24262f488f991f2 0x1c642e0490b91da)))) (q (q (q (w 0x23d647a8664921b 0xa5a487c33f088d 0xb1c29149118372 0xb741b849138586) (w 0x245e17c8370922b 0xde248cc2fb06e1 0x16c1bb491b80be 0x247e1a0844d123b)) (q (w 0xde2490c60f0c71 0x6e41004923810e 0x249e0b781ea924b 0x1d92494c19f0535) (w 0x24ae4638897072a 0xa6a496c6530dfd 0x1cf42f4492f81c2 0x24ce31b860d1263))) (q (q (w 0x24d632c87070c69 0x1b449bc2dd06f1 0x24ee07d812a9273 0x24f624a849b10f1) (w 0x5249fc1a903d9 0x197a4a0c1510482 0x138c284465f8e4a 0xa8c2ea44e38636)) (q (w 0x157a4a1c5eb0b36 0x14bc27885c70e06 0x24d409547038bd6 0x251e0ed85de928b) (w 0x1a3a4a4c5430ac5 0x11a416486c50e2e 0x252e2a1852288d3 0x524a6c27d02c9))))) (q (q (q (q (w 0x1ca24a7c8270f8a 0x1b4436749518c22 0x1a8638386a08d9f 0x19a2351c6d10d45) (w 0x255613489538c12 0x40e08181070029 0x1ae636487350d71 0x19da4abc60d0cf9)) (q (w 0x256e31889598e5a 0x524abc9570d81 0x523e4c82b0f92 0x524aec7e7109a) (w 0x524afc7cd105e 0x17a23dcc8090f72 0x11f416d49618e72 0x9fc4a649638902))) (q (q (w 0x11e419b844c929b 0x107620e842292cb 0x44a211c60b0cb1 0x21da089c1150016) (w 0x127c4274115893e 0x3c009810e92cf 0x259e250896692d3 0x25ae16182c5088d)) (q (w 0x9a2332c7350cc9 0x225c2e1896d91ea 0x25c6306866c92df 0x17724b9c63704d2) (w 0x1ac24bac4cd099e 0x25e631989778e3e 0x1cd4356497b87d6 0x18ca4bfc71912fb)))) (q (q (q (w 0x2bc06a498192a6 0x2616383873a9307 0x7bc32cc5e90cb2 0x1976307865c930f) (w 0x11e416d498983de 0x2636396872a9317 0x196a4c7c60d0c6d 0x183631b81ef0c1a)) (q (w 0x1f1643587c502c9 0xa5a4c8c68b0591 0x177a4c9c14f02a2 0x25344cac4cd099e) (w 0x1f9c0b249939326 0x9fc4c987e79162 0x1814322499784fa 0x75c14b460582aa))) (q (q (w 0x18414b4645856e 0x86c15b49998532 0x26764ac86669337 0x1abc4cfc72d0d75) (w 0x26864c081248d5f 0xde24d1c2f906f1 0x1a8431a49a585de 0x17bc2f58896934f)) (q (w 0x17c42fa88969353 0x236646c86689357 0x23a4d6c49f0fe1 0x26be1bc837100be) (w 0x21aa4d8c2c10605 0x25ec09649b3893e 0x1fba4dbc7f1136b 0x126c43249b98942)))))) (q (q (q (q (q (w 0xd0422349bb893e 0x26fe24f8826937b 0x13624e0c49b110d 0x128443049c389e2) (w 0x271e24f8874938b 0x27263da87ed0029 0x1f0641187c10029 0x272e24f849510cd)) (q (w 0x22424e6c495111d 0x125444a89cf895e 0x274e24a888c93a3 0x21e24eac4950f99) (w 0x22e24ebc7a101d2 0x4b24ecc88f0be6 0x1e9a4edc1ef126a 0x1cf24eec81501ce))) (q (q (w 0x18de31b873d8da2 0x231a4efc9330259 0x26ae4d588930be6 0x1c124f0c31f0ad1) (w 0x100c401460b8c16 0x118443c47058fe2 0x1ba24f1c7a11132 0x279638c86e98e6a)) (q (w 0x15a24f3c2fd06f1 0x6a414849e989de 0x57c14049eb8552 0xa6440849ed82b2) (w 0x224a4f7c22d046e 0x2cc12349f18ad2 0x157a4f9c2970536 0x83446e81f1125a)))) (q (q (q (w 0x224c0b780710a5e 0x76c0d885670fea 0x1f342f389f3033e 0x1c7c387492d911e) (w 0xa3c2bb867913eb 0x39c4fbc2a9046e 0x25343d0892d1022 0x22343e6813304fa)) (q (w 0x22542c9888f095e 0x27c2496c2b5112e 0x1c642e084ef11ba 0x179c2bb870b0c22) (w 0x164c448888f095e 0x50a4a6c8971132 0x254496893d0212 0xfec1fc492d9122))) (q (q (w 0x59c018844512de 0x22417d81ff06f6 0x42c0e1885312be 0x4ec49e89ed0942) (w 0xa5c030892d0eb2 0x8b411b88110532 0x9b42f382b5129a 0x22542c985b50f9a)) (q (w 0x226424f88670b66 0x1cd4385492d912e 0x27e6296856493e3 0xde24fdc19b0ad1) (w 0xe543ab49fd85f6 0xb04161837093ff 0x280e0b7887e9403 0xcdc1b7841d07f1))))) (q (q (q (q (w 0x28161dc80cd08a2 0x199a503c9a505b5 0x994504c70d0e5a 0xa5a505c2370aee) (w 0x283e0cf8a0d845a 0x28461b883f508a1 0x175c4a8c9510e15 0x179c11b82a90aee)) (q (w 0x24b624a892c9427 0x21c250ac7190b8d 0x159c4384a17872a 0x154a50cc52d0a5e) (w 0x16cc45b4a1b899a 0x16c44394a1d8b6a 0x287650e8a1f90da 0x1c6a510c2590531))) (q (q (w 0x23641324a23931a 0x289611b81a903e2 0x18ec513c7250bf1 0x6ac514c1550002) (w 0x70c14b41ab8346 0x204414c805b0c8a 0x24b43e68895144a 0x289611681e300da)) (q (w 0x2892515c5950b85 0x12544484a25892a 0x170a512ca25145b 0x16cc4e54a2f882e) (w 0x2532512ca251463 0x28c444a494d89a2 0x195c0f78203129a 0x289413286690c12)))) (q (q (q (w 0xa62334c49500da 0x25bc1fd83f90162 0x179c085845106de 0x16cc44a88970b26) (w 0x25361dc84a110a6 0x20424b7c72d0e19 0x22c4af894d1416 0x12842c98853011a)) (q (w 0x22643fa8897112a 0x24f42d989d1092a 0x99a334c6691396 0x164c4f785771412) (w 0x125444a8899112e 0x25364e585b313a2 0x42c3d089f71021 0x253407089f78206))) (q (q (w 0x214c046808b12be 0x225c44a84a10b26 0x125441788990fea 0x24f44ea85b313a2) (w 0x19a6334816f1396 0x25364e585b51399 0x2532505c2030acd 0x14b42b146698cd2)) (q (w 0x289613b877c929b 0x15dc504ca0904d5 0x196c4c781249463 0x5400b81ab03e2) (w 0x8dc11c88110216 0x222c41687cb00da 0x16c07087cd105e 0x27dc4af4a319462))))))) (q (q (q (q (q (q (w 0x1f3607087cd105e 0x2343fa816f1461 0x214c257805b0f9a 0x80c15b47cd8942) (w 0x181c32a81ef13ef 0x27bc2bb4a318e1a 0x1b43fa816f1462 0x257a4f7c891095e)) (q (w 0x28144f7808d0116 0x24f425088530f9a 0x9d413882770efa 0x225c44788950b26) (w 0x22444e585b50b66 0x24b4417888d1132 0x16d443a46698cd2 0xc9428947cd9172))) (q (q (w 0x232c2d9887493df 0x19a624a8668940b 0x17e62fd85f90001 0xada2fdc34106ed) (w 0x2812518c1c303ae 0x9a41358277046e 0x28d610d85689467 0x15e251bc03306f1)) (q (w 0x9dc4aa4a398b26 0x9a447a85c692ab 0x28f60eb81c49477 0x19dc51fc72d0ca9) (w 0x290651b82008cef 0x28f61008a3d03fd 0x28f40a6814f0401 0x290e11282b6947b)))) (q (q (q (w 0x291640e81a91005 0x182437689290a31 0xa6411685770e1e 0xde2523c451064a) (w 0x28942e14a4987ea 0x289641783fb083a 0x257c25089fd10a5 0x164c523810b021a)) (q (w 0x29242d98895112e 0xfe2523c4a110a6 0x41c51e82fb0062 0x6a43d087f50206) (w 0x38414782930552 0x204411b8891105e 0x1fd2083c5b3112a 0x14bc0d488931336))) (q (q (w 0x114c19285d30a32 0x292e2f3844b08a2 0xfcc512833706f5 0x19e43768a4b020e) (w 0x184430487190e52 0x8dc2bb870b0e1e 0x214c5248a471022 0x225c44a85930942)) (q (w 0x24b42f388991122 0x27544e9893d0cd2 0x16d44e685b313a2 0xa4a083c4951396) (w 0x5bc0f84609846e 0x183e307867e8c23 0x175a334c7310c12 0x9dc517467f8b26))))) (q (q (q (q (w 0x1c2e0b784da8ddb 0x1c3e0a984c90975 0x14aa496c4670ba5 0xdea512c06100c6) (w 0x164c44a4a2f867e 0x174a523c5b3112e 0x42c22988110cd2 0xbec1fa895f088e)) (q (w 0x226452380e10bce 0x14ac0cf8a25112a 0x214c19f85230a5a 0x16cc387893d0942) (w 0x272c2da8495105e 0x214c19f8371020e 0x24f424a81070942 0x284619f8a108cd3))) (q (q (w 0x2844523c4a110a5 0x1254083893d0cd2 0xe5442e41079396 0x28462788a148cd3) (w 0x149250ac4f10b8d 0x12545234a4b8a86 0x293649e833f148f 0x802527c5910bb9)) (q (w 0x1782528c167033e 0x12543be4a538b22 0x295e50b875494ab 0x1d5252cc2370af5) (w 0xb1c25d4a5b872a 0x11d44c54a5d82a6 0x114252fc4471317 0xb6a530c10b0772)))) (q (q (q (w 0xbbc2a4844708ea 0xdec29182c107ea 0x291c2da85b314ba 0x293408389cb13a6) (w 0x24645234a63927a 0x257a48cca4d1396 0xbbc1b84a65892a 0x11d4534c2db14cf)) (q (w 0x299400983b9088e 0x148c02e85491232 0x16d42d98a5d0a56 0x298c4e589d3148e) (w 0x24660838a4d127a 0x29360af85ad128d 0x111c0858475038a 0xf742d64a5d88a2))) (q (q (w 0xfe40af894714c7 0x16cc08580af038a 0x15442ef4a6b8772 0x8f42d683f913c2) (w 0x70c0fa82990162 0x11d416d8a4d038a 0xcdc1b78a6b0896 0x274c48c810714ba)) (q (w 0x4c2d98a4713aa 0x29764e5893d0772 0x299452e810b0535 0x40c2254a5d927a) (w 0x2684133410388f6 0x3341fc49a184ee 0x2682535c013083a 0x20443d0823701ce)))))) (q (q (q (q (q (w 0x29b624a8897112a 0xdbc52e8a6b14aa 0x16cc52389d3066e 0x272c1dc810300da) (w 0x24f44ea8a650026 0x11e45344103820e 0xee4081844708ea 0x272c0838a650026)) (q (w 0x40e52389d3127a 0x91c0af81c30535 0x110c23d8a6d0532 0x275449e8919020e) (w 0x178223cc9cb0b66 0xa5c4f98a5d84ba 0x27cc0ed81c293e7 0x16cc4ea89190bc6))) (q (q (w 0xcdc20e8a5508f2 0x274c00482fb06e2 0x14523808d020e 0x24f44e5806d0206) (w 0x204411b89a094d3 0x29a424a8897112a 0x295423c844b01c2 0xfc41b88337083a)) (q (w 0x1b42d989d3127a 0x272c17d8009000a 0x10765238103011a 0x184423cca3f0e19) (w 0x1fd411b81a90af6 0x125444888951022 0x28242bd4a5593a2 0x67c14b4a0982de)))) (q (q (q (w 0x293e2968a4e94d3 0x1c3428a8a6d8aea 0x184432a86070dd6 0x8b414c844114d2) (w 0x224444a87f51412 0x274449e8107092a 0x10741fc839714aa 0x40c046802b05f6)) (q (w 0x16d44e6806d148e 0x40e48c89cb0b66 0x295220eca4d0385 0x17c22883970536) (w 0x40c02d805d0116 0x291c49e891900da 0x272c2da89cd0b66 0x10fc20e89f28207))) (q (q (w 0xfd41d7837b0682 0x11d450346078b66 0x112c4f9c2c30e1b 0x1fd2503c96508a2) (w 0x27f45324a09892a 0x40c3038a070216 0x24f44e989d5148e 0x281e08389191396)) (q (w 0x112a526c45314a5 0x299423a8a558216 0xcdc17782fb05b6 0x272c083837706f2) (w 0x40c52389d3127a 0x4341a0845094cb 0x24640838607140e 0x27544e9893d1396))))) (q (q (q (q (w 0x26f2303c103148e 0xdec1fa82ef1316 0x262a503c00f0682 0xdec22382c105de) (w 0x29bc19b89f294df 0x41c4e589d30206 0x1bba4f9ca47127a 0x29c633d86ef8e0e)) (q (w 0x20440d486090a32 0x112c0708495112a 0x41c537832513e6 0x274452389d3127a) (w 0x40c2d985b5139a 0x282448c8a2d1396 0x291c0818a490c0e 0x7740fe46079396))) (q (q (w 0x7f2304c5e303b6 0x7140be89cd831a 0xde453282fb147a 0x281c2da89d50c12) (w 0x40c3038a490586 0x272c49e89d3148e 0xcdc38681071232 0x274c52381030586)) (q (w 0x181e08389cb127a 0x181c1bd83f514dd 0x24f44e98a470206 0xa3a081c1071396) (w 0x6a428b4107846e 0x182639686ea8c0f 0x16442ef470d8cce 0x11d41d984469233)))) (q (q (q (w 0xa445388514927b 0x27461ec83be9397 0x274e3e684af1409 0xa324eac52d0bc5) (w 0x14042b149f38c1e 0x28b60b384ec940f 0x2312375ca3f0dd5 0x80c2b44a3f872a)) (q (w 0x29261ef85e2948f 0x299616182c508a1 0x1a9634587250d49 0xccc34587250d39) (w 0x164c431469d8592 0x29c623884aa94df 0x171a539c33f08a1 0x179c50a4a758816))) (q (q (w 0x29de29785d8942b 0x29e61ea83d70955 0x1b721dbc3b708a1 0x11bc16d4a7b8e3e) (w 0x29fe237844694fb 0xb6a4b6c96d0b81 0x65c2844a8187b6 0xb6a541c5630ace)) (q (w 0x7aa542c41b083e 0x2a261348a8791b2 0xd6c21f8a8507f1 0x2a361eb82da9517) (w 0x1c8a53ec46d14f9 0x102c2e149899312 0x2a46116829e951f 0x802536ca6d0a25)))))))) (q (q (q (q (q (q (q (w 0x1bbc28b41bb8376 0x5bc4c48a149527 0x1dd43b680149313 0x4513868a8edb) (w 0x8d45144a278592 0x55c00a4a95845e 0x2a5e1ee85dc82af 0x12763f7849d0fe1)) (q (w 0x2a6643280f10f39 0x1fca543ca8704d5 0x12e254dc7f1092e 0xcfc1b844b98992) (w 0x1fec17087ef153b 0x178254fc2dd096e 0x17844024aa188e2 0x2a9610c81fc9547))) (q (q (w 0x4a4553c8f1094d 0x11441ad844a9553 0x2ab624f81289557 0x18c2557c4e90e1d) (w 0x23e42e14ab18e5a 0x2ace2c988f98bd2 0x1cda47dc8fb094d 0x2ad62f48437133e)) (q (w 0x2ade24885ef08b2 0x12ee2d985b50975 0x112c22380630691 0x99c4c0812c9573) (w 0x9742c285ac9577 0x154e1af8552957b 0x1592290c521053d 0x14bc2894abf844a)))) (q (q (q (w 0x2ac655886ba9583 0x2b0e07d843b11c2 0x1aec09783670875 0x1cdc344872d0c72) (w 0x289a31cc49b0e7e 0xb6a1ccc3a30732 0x10ea562c427084a 0x2b261968ac781d2)) (q (w 0x15a42b181dd0aa5 0x2b3612e82969597 0x10ea567c0e70251 0x27341004ad188b2) (w 0x2476031891c939b 0x1ae621c86b9094d 0x18de2f486370255 0xcd430186870d3d))) (q (q (w 0xcdc1bb43358002 0x99c4b886b495a7 0x31e063879292e3 0x99a56ac9330251) (w 0x2b660948ad79302 0x277a56dc5431009 0x2b6c3ff4add80e6 0xdd256dc5f10bd6)) (q (w 0x25e4096437580da 0xe1c3ff4adf87d2 0x2b8e402854315c3 0x2b8a4bdc97b0251) (w 0x1cf435a4ae388b2 0x2b961f5873d8bd2 0x17a2573c93311c1 0x119c47d4ae98e6e))))) (q (q (q (q (w 0x2a8e22c8aa295d7 0x2bb6395872d15d1 0x116447d4aef8ba6 0x2a8e2298aa295e3) (w 0x2bce395872d0e6d 0x129a34ac6950591 0x114c2534ae395c6 0x2bde25587f495eb)) (q (w 0x1b7e2f489850dbd 0x26163ff84f109aa 0x13c426a88fd0b8d 0xdc247ec7fb0ffe) (w 0x2be63f685b30606 0x176257dc6d10d69 0x2b92579c5e915e6 0xb8424c8afd8e0a))) (q (q (w 0xf7c2554aff8fe2 0x31c1f04b0187ba 0x2b92063c45308c2 0x12645724b0385c2) (w 0x1fbc2d987f105c2 0x2c163fd87f315f2 0xa4c583c60f0e7d 0x18e42f44b098bd2)) (q (w 0x11fc3c9849901d2 0xfec31cc4ab08a6 0x16cc57f87f5160a 0x1fec3f98af90fde) (w 0x2bd4478812895f3 0x1fd450485b30e0a 0x114422380e108da 0x1b2c25348f195f2)))) (q (q (q (w 0x11642e9872b0e5a 0x168c40285910a5a 0x16cc54d87f315ee 0x1dba365c3df07ba) (w 0x102c3fa872b827e 0x16cc3f886cb0e0a 0x3ec56846cb9006 0x17a439b872d0d76)) (q (w 0x28263f689410fd2 0xd0c57acb030fdd 0xc943fd8a0915f3 0x1d2a504c5b30fe2) (w 0x1fba57fc3950276 0x2c161a18b03870e 0x20142a18aff0ffd 0x1fd42d9842d1412))) (q (q (w 0x2a6c50487f29617 0x146c365858f0b66 0x114c47d4a098fea 0x5405683e1161b) (w 0x163c58287ed0f6a 0x282440285430ffe 0x2a6c3f987f51616 0x146c365858f0b66)) (q (w 0x1a243374a0991e2 0x17a4133873f0cdf 0x1e4a585c277160b 0x114c23f85d90552) (w 0x2c2c3b7842507c2 0x544a080ad0fd2 0x1ccc39a872915f2 0x1fc43f687b50bd2)))))) (q (q (q (q (q (w 0x163c11688030b66 0x109425540ad8ff6 0x20144b18b0b0ede 0x14b43fc8a09015a) (w 0x16cc54d88030fda 0x146c365858f045a 0x3a43c940ad91e2 0x12ac229847f0876)) (q (w 0x17a439b872d0d76 0xfec38287f5064a 0x23c43f98a9b015a 0xaa457940ad8b66) (w 0x1e4c2c789410fd2 0x1fb4229847707be 0xfec3828af69413 0x1fc45048ae515f3))) (q (q (w 0x2cc2c74a09893a 0x201423a85a30896 0x1fbc00a82e11412 0x1fc4056833f068a) (w 0x1ed4478851b0b66 0x2b63fd852d0fda 0xdc2478c3dd0955 0x2c0c504c377005e)) (q (w 0x2bf2587c7f50ffe 0x1fec588c7f105c2 0xcfc3f7849d15ee 0xf741ef86cb088e) (w 0x27ec15b46cb8b66 0x2bd258ac2251627 0x2b9257ac7fb1412 0x1d2c043837905ba)))) (q (q (q (w 0x23ea58bc7ff072a 0x1b2c3fa87051546 0x2a8e2d98a9b0fe6 0x2a6c0568af50fe1) (w 0x18e43f74af58b66 0x2b457a83fb1412 0x178231ccaa30fe6 0x2c2c3954af592c6)) (q (w 0x2a6c11688031633 0x18e428d858f0b66 0x6fa31cc6cb1546 0x2a8e2c4852b052a) (w 0x2bcc15482970fd1 0x151c551858f0a3a 0x20143c98103161e 0x24f4229847708da))) (q (q (w 0x14b43da8451088e 0x18e405686cb0006 0x24f61fd84aa88ef 0x11b422580e112f6) (w 0x12743ff83870fea 0x16cc3f887ef05c2 0x2bf657e87f09547 0x19b4133826d1485)) (q (w 0x5941f586b50da2 0x8b43fc87b5047e 0xf84212876e961f 0x2c3c121825b1616) (w 0x2bf43fa846d127a 0x8b41708aa30a8e 0xcfc2c787ef093a 0x1b2c31c84770a36))))) (q (q (q (q (w 0x142d987f11006 0x16c43da87fb015a 0x90e337826a815b 0x2b60568adb1005) (w 0xc0e1b88a090605 0xe1c3fa893d15c9 0x2a6c18187ef05c2 0x1fec2d984470fe2)) (q (w 0x1ffc2f6835f06ba 0xb6c2a488050a8a 0x16c43fc87ed015a 0x1cd43648ae2815b) (w 0x1fbc17083e70d5a 0x1fbc2fa8b1688ef 0x18e624887ff070e 0x1d2a365c35f0955))) (q (q (w 0x1c943454aa38716 0x166425a82c90daa 0x23b426a868b8706 0x1cd436887190dc2) (w 0x13c41f386ad0d6a 0x1b1c38946ad85c2 0x1ad6164859f0d26 0x16fc2e3838d04aa)) (q (w 0x13c42fa87190722 0x2b8e27884d48dc3 0xfa2356c37f0d59 0x1a3c1644afd92ee) (w 0x127457c86ac8d1f 0xd7c18188050fde 0x1ecc3f5835d0a92 0x1fec28687ed0fee)))) (q (q (q (w 0x1ffc4018adb0fe2 0xd0c31c80148d5b 0x1fb43da81db0a56 0x172447986e08c73) (w 0xe1c3f786390aaa 0x1fe43fb87eb0e0a 0x200c3ff8adb0fe2 0x9dc39546398ff6)) (q (w 0x2a6c31c8af68dc3 0xecc1ea83d70fe6 0x1ab416d83c3076a 0xe5c2b687ed0ff2) (w 0x16cc2d880ad0b0e 0x10dc1928302876b 0x1ac438f86bd0c73 0x11643f887ed07d2))) (q (q (w 0x1fc43fd870508ee 0x2a6c57b880315b6 0xecc1ea83d70fe6 0x150c2a2880505b6) (w 0xe5c2d885b3076a 0x2b63f687f9015a 0xc0a1dac0fb0525 0x2c0c3f684778672)) (q (w 0x11de23b82da8d5b 0x1ffa35ec33d14fd 0x1a4c16446ad8d5a 0x1cae24d85e88d27) (w 0xb2239dc73b0bd1 0x8a43a546a58d4a 0x29fe27785628f6b 0x1142360c6d10d81))))))) (q (q (q (q (q (q (w 0x2c1c2f44af7821a 0x2c0e48587fe95f3 0x1fea4c2c9850ff5 0x2a0c3ff4b039606) (w 0x148c0328346960f 0x1b342534b0f8a4a 0x2be414746cd88b2 0x1fbc19f830295f3)) (q (w 0x243c23687f4962f 0x124e3f88a9b0926 0x168c58dc47d0bb9 0x17ac2f988050fea) (w 0x201458685dc963b 0x2612586cb1d15e2 0x10bc5878b1d895a 0x1fbc17082d50fda))) (q (q (w 0xb844bd4b1f8ff6 0x11b4225893d01c2 0x2b44018b1f0fe6 0x1fec2d987f10fde) (w 0x2c7e05687f91506 0x10ec30080f90001 0x1b5c06383250d8e 0xe8c0b8876f0a46)) (q (w 0xfec20584ad096a 0x2b944c283ed09b2 0x14343fb87b30fd6 0x1aec3fd87ff09e2) (w 0x1b7435887370e5a 0x1ac639587390e3e 0xf943b780c70c71 0x1fc43f683fb0816)))) (q (q (q (w 0x31c37085c6818f 0x1cb438c86bb0d62 0x1cac39987370e6a 0x1fec3ff84f10fe2) (w 0x2c6c40285b30ada 0x31e4018b1f015a 0x31a31cc46d121d 0x2c7c31c87f31506)) (q (w 0x2c32063c0ad0ff2 0x200c06387f50e0a 0xada31cc0ad0b66 0x2b8458b46b18336) (w 0x16cc06387f50fda 0x1fe454186390fe6 0x2c7429140c7815a 0x1fbc170893d06b6))) (q (q (w 0x1a2c4c246398ff6 0x1fdc3d987eb1606 0x1a2e3ff87fb05c2 0x1a2a36ec9630bb9) (w 0x1fbc1a6850d0c72 0x11dc36e88051506 0x16cc3f880ad0ada 0x1fb406382db1006)) (q (w 0x2a0c356472b8ff2 0x31c16d872b0fea 0x16cc05687ed0ff2 0x12742498476818f) (w 0x242a249c7ed0ff2 0x2c0416d84770c72 0x1fec3f687f90ffe 0x31c2c888030fe2))))) (q (q (q (q (w 0x2a0c05685b30926 0x201231cc0ad0ff2 0xb6c3f985a30d9a 0xe1c3f78339067e) (w 0x1fe4476871d0e3e 0x1c1458385910fda 0x15f429186390fea 0x1fec05687f9018e)) (q (w 0x31e2d984931006 0x200c06385f1160d 0x31e2d880ad0ff2 0x1cb435d80e90871) (w 0x4aa249c5e90e6e 0xb1c387463980e6 0x1aee1608aae8d5b 0x5ea25cc1530971))) (q (q (w 0x133c2d4417b829a 0xef616283bc8b53 0x16ba2d6c4cf0b59 0x54c25e45af899e) (w 0xbfe16082fe897b 0xf02123c151048d 0x53c0df43c1858a 0x7060a781c0837f)) (q (w 0x70a0e2c14f0389 0xb0c1a341c3829e 0xefe16283be868f 0x138a0bec14d02f9) (w 0xb0418044e38996 0x16ae26785aa8603 0x71a122c1510489 0xb0c1a541c7829e)))) (q (q (q (w 0x154626685508697 0x141a1a4c2c30691 0x132c28545078996 0x155626685548a17) (w 0x2742284c4cb0a11 0x133c53146cd858a 0x1c762678abc8e1f 0x6ba25dc1530975)) (q (w 0x17c447641af828e 0x13f626184fc8e57 0xbb22cfc4c70b3d 0xaec19942ed8572) (w 0x13fe26184fe8667 0x16722d0c4c70b41 0x52411d459d898e 0x150626285408477))) (q (q (w 0xeb229fc4c50a7d 0xaf41d443ad857a 0xeae15e83aa8753 0x5ca0d6c1470359) (w 0xae41754173828a 0xba615c82e885d7 0x12c2259c14b0965 0x52c25a44b18296)) (q (w 0x1cce24a812c896b 0x2382376c5f30dd9 0x124456847358936 0x1ce62f888fe8e6f) (w 0xcd2470c14f1461 0x51c0d543358576 0x23b61618a8a8357 0xe6247fc49115e1)))))) (q (q (q (q (q (w 0x124435c4399857a 0x10760a7841c8d73 0x24dbc9ad136d 0x180c00046018c02) (w 0x17f62fe80008c07 0x92000c5ff0001 0x185c02a40258c26 0x2a630e80a880ab)) (q (w 0x5522ffc63b02a9 0x18fc0aa46138c7a 0x187632081548c2f 0xb220aac64302a9) (w 0x1a44164463b8d1a 0x17a639f85e88593 0x18b22fbc7410bed 0x1cb402a462d8e5a))) (q (q (w 0x189638f862480ab 0x2a2012c71f0049 0x1c1c30d40a98e3e 0x189e36886268c37) (w 0x1b52314c6890c51 0x1c9434b463d8e4a 0x1906392864c8c7f 0x184a2fec7270bf9)) (q (w 0x1c9c31d46138e4e 0x638b80008c77 0x1a3a30bc7170c2d 0x1bf432446438e2e) (w 0x187637e861c8c93 0x1a6a164c6fd0591 0x1b1c354464d8d8e 0x180636386008d13)))) (q (q (q (w 0x1a12346c6c70d25 0x1a1c30146858d0e 0x5360a680148c07 0x520a9c1530029) (w 0x54400a414f829e 0x1a1e3e9801482a3 0x52347c7df0029 0x1e4400a46918fb6)) (q (w 0x1a5e3f180148d27 0x5234dc7d70029 0x1c0b240158e92 0x360068164800f) (w 0x592008c01102c9 0xafc25941658f7a 0x12c615f84b08967 0x12ca25ac2bf0969))) (q (q (w 0x130425844b38982 0x12d626084b48963 0x12f2354c2c70971 0x64427144bd8992) (w 0x1b1e1ec871c89c7 0x54a25dc2c70975 0x20d40b24153858e 0x1a1e41c868682cb)) (q (w 0x1a42347c8450d1d 0x1e6434946919082 0x1a5e42486968d27 0x5234dc83d0d35) (w 0x126c56140158ea2 0x1b562f788fe8da3 0xb6a37ec49f15c9 0x31c3fc87ed14f2))))) (q (q (q (q (w 0x101c1ff868c8e0f 0x2a0c49e868a8e2f 0x12743f785eb06b6 0x11dc4018523100a) (w 0x16cc2c386dd0fe2 0x1c1c16a834d0afe 0x14342b687f90fda 0x11de2d880c7015a)) (q (w 0x7740ac85090ad1 0x1a2e541849d9436 0x1b76006800702a1 0x2ba2383c49b0fe5) (w 0xcb455a471d933e 0x1c9618789028e3f 0x1c9e27a84f71205 0xa62396c0610385))) (q (q (w 0x1cc4db473f816a 0x198e30086628e83 0x24c43a4c98f1559 0x170c4bf83e88f23) (w 0x1cf639e83e88f7b 0x2c623e9c3370605 0xf5c1ef858f045a 0x1fe416d88030972)) (q (w 0x11dc2d98a9b0fda 0x1dbc1168b0a8faf 0x12ac1ea84250b1e 0x200c25c87d711e2) (w 0x2a6c3f687f905b6 0x1782212c4770b66 0x20144b187d78b46 0xb6c40184250bd6)))) (q (q (q (w 0x19b2212c7ed0ff2 0x8b43a4c2670e92 0x1b841ee858f0fb7 0x16cc3f884b90956) (w 0x112c07084771006 0x1fe416d846d0766 0xe62212c4250fda 0x10dc0b883830092)) (q (w 0x1b0426c836d0876 0x1cec4988a7b0d42 0x13c419682e112c2 0x2a0c18187ff0fde) (w 0x1fb4229835f06b6 0x1fec3d987f70ff2 0x10941a688030fe2 0x1ff43f985b31536))) (q (q (w 0x3a4556447788ee 0x4d43f1c7930fbf 0x17a449084ab0856 0x109416a87f108ee) (w 0x11de3f985b31536 0x1ffc41ac54d1505 0x1fe42f585f1100a 0x1d2a478c4251006)) (q (w 0x10ac170813d0e82 0x1f4c25587ef07f6 0xb54478847708de 0x1fb42d987f1084a) (w 0x269c095413d8ff6 0x1cc074842586da 0x50409c874b0f26 0x1d0602f834a88ef))))))))) (q (q (q (q (q (q (q (q (w 0x286a478c37906e2 0x23fe2b1856903ba 0x1ffc56086ef0e75 0xc941bb497f8ffa) (w 0xb8c16f8a26934f 0x4f62d8813c85bf 0x1d2a4e8c1411545 0x1740e14a3195ba)) (q (w 0x29e630186aa94c7 0x3400880071391 0x2a6e13b88f89517 0x1f8a551c06d0255) (w 0x14bc57947e38272 0x2bf2557c7fd0ffe 0xada55ec6330816 0xe5c2254ac384da))) (q (q (w 0x2bec55683e901c2 0x289a568c931131e 0x3a456a4add880e 0x11fc24d8ae58f26) (w 0x1fe416d846d0fe6 0x1abc1f44af18fda 0x2bce1d0840b0872 0x124a57ec52d15dd)) (q (w 0x10e2249c7f10742 0x2c060748aad1562 0x10dc2ba850f0ba5 0x26c41bc450f931a) (w 0x159a02fc05f0006 0x2bc42554b078a8e 0x49e4bc8126961b 0x2b6258bc3d90bc1)))) (q (q (q (w 0x76c2aa4ad9846e 0x2c6e291852b1633 0x1f8a58ec2031585 0x4fc3b783a1157a) (w 0x2c7e016814c957b 0x2b7a3dec2770f79 0x1a3437c4b218816 0x18da591c1d50a7e)) (q (w 0x1b9427e463780e6 0x2af43f84b258c26 0x1fe416d8b0d0836 0x4f440088030fda) (w 0x1cac4f28ac0964f 0x2722395c593095e 0x1116222891d1412 0x4fc3b780731641))) (q (q (w 0x2a6e2c98a9a93cb 0x2ca622580e10f21 0x2c3420d83d50fe2 0x1fe416d8b270fe6) (w 0x2722586caf10fda 0x26b2593ca6b019e 0xb6c58684ab0836 0x2bc657887ed0ff2)) (q (w 0x2c3629e853b1205 0x111a595c3a10fe1 0xcfc58d4b2d864a 0x3a423084389637) (w 0x3841168298965f 0x144c0e785409663 0x1fe45454b338a32 0x2cd635283aa9517))))) (q (q (q (q (w 0x2a2a59bc4530bc5 0x62c27e4b398b4a 0x23e459dc5bf09fb 0x258447284af0ade) (w 0x190c37286f71666 0xcb438f839d0c76 0x144a2b7cae90c12 0x150c3fe832d095e)) (q (w 0x122416d4b338a5a 0x1ed42b34487890e 0x181437d44898712 0x1ed61ed8a968df7) (w 0x2ccc54bc5b50ff5 0xe041be856e9667 0x2cf629785d28adf 0x14fa59fc5430911))) (q (q (w 0x14fe2e985d703aa 0xe243a5813115c9 0x175c1be8b228263 0x16d45414ae58ba6) (w 0x105c098876e9647 0x2cfc40241319006 0x2536277894c967f 0x2cfc2c985bf0ba6)) (q (w 0x2ba44c6896111ca 0x62c29b8154967f 0x16fc2e985d704a6 0xe742c98ab30d1a) (w 0x2cfc3fe871f0ade 0x2634098838106fa 0x1fdc4b08ae911ca 0x1ffc40187b30fd6)))) (q (q (q (w 0x15be252839d870e 0x2cce2448b331009 0x1fc459fc3a107d1 0x2ba457d86091666) (w 0x1ffc1ce84591262 0xeaa1cec56f070e 0x10ec16480f50d4e 0x1c7c574899f06fa)) (q (w 0x15be3f587f7065a 0x2adc39b80a50755 0x1b5c25a84d506ca 0xdf4164868d0d4e) (w 0x267c4c685d30b72 0x1fdc4b08ae914f6 0x150c402852d0fd6 0x15bc3fe85b50ff6))) (q (q (w 0xd962098403081a 0x12222b7c31b0ac5 0xe743828ae106ca 0x8a42b443659006) (w 0x23ea55bc4ef0913 0xb8c1f5436586ca 0x171c12a859e9667 0x2d0e2d988009683)) (q (w 0x2d042df4b45873a 0x1fec2d888009683 0x1ff21cec39d168f 0x178c29685430a2e) (w 0xdb41c083990096 0x1a8c1f384311666 0x2ba449889770c12 0x1ffc1ce82e112c2)))))) (q (q (q (q (q (w 0x1fdc5a287f1070e 0x201422b84530f66 0x12e098836508b2 0x17742c88a7f0b7d) (w 0x294c2df41319006 0x114c114856909de 0xd964b088e50e96 0x2d1c2c98b3b1565)) (q (w 0x2014231863b0dca 0xe041be838906ca 0x1c1440187eb0fee 0x25844728b110aae) (w 0xe761ae834886cb 0x1b942df84fd0b85 0x1b1423544fd8c76 0xd94570446b8c86))) (q (q (w 0x15d405383a886cb 0x1b5c25846c58aee 0xe2409b874a8dcb 0x4aa53fc4670f26) (w 0xc9422680e106ce 0x16d43fd84af0a26 0x4c429685430ffa 0x17a4490836508a6)) (q (w 0x2ba4304896111ca 0x12c3f98a7f100a 0x12941b28b4315c2 0x177a1b2c8fb0263) (w 0x1be429f4a7f8a9e 0x1434572453f8d1a 0x103420987eb0fee 0x1b1237cc5930aae)))) (q (q (q (w 0x12bc29a8ae58d4a 0x26342e986f90ffa 0x1fec4b08ae913ea 0x1fdc40085930b6a) (w 0x103420184130fd6 0x12c38281310b66 0xfe2098c80306ca 0x178c4c5856f164e)) (q (w 0x178a37cc7f90fda 0xcf41a286f9087e 0x150c2da86ad0a46 0xc9c29c8512867b) (w 0xdf416443278bfe 0x1fac3fb86c50d4e 0xc9e19389908d4f 0x272411c80450bf1))) (q (q (w 0x1fac06680cf160a 0x11042f146f98f66 0x1074289829f0a5a 0x17e43f48045065e) (w 0x15ec1168239046e 0x1be41fc8397075e 0xb74172816b064e 0x16f42cb84d509ae)) (q (w 0x1fec25786a70b72 0x29ec4fa86090b6a 0xcf43fe896115d2 0x1fac3fb87f91002) (w 0x100c20983fb0f66 0x105c3b78705081a 0x12c3f9880306ca 0x1c142d98131100a))))) (q (q (q (q (w 0x164c59e404586ca 0x1160228ae08097 0xa62098c25d0b59 0x161414c43278886) (w 0xc7c4a4432f8bc2 0x33c06689c886cb 0x113405a83be819f 0x107618f88fe875f)) (q (w 0x4fc3b7840b1535 0x2dc39f4585900a 0x28c2353c3bf0b7b 0x18f425946f98282) (w 0x2a6e0da85549463 0x148a570c51d0b1d 0xa6a54dc52b1536 0x13bc4fc4b11836a))) (q (q (w 0xb3c28088fe93f3 0x112c1cb8578964f 0x2cee2a685e29667 0x1fd259ec3490899) (w 0x1ab2022c0450df2 0x150c4a48b0f0a02 0x2c3e59c85de8df3 0x148c295835f1631)) (q (w 0x185c32781ae9633 0xe5c1928a6c835f 0x148a327c44b089a 0xebc2234a6d8a8a) (w 0x2ce62a585e2875f 0xa5c14d80b3048d 0x17fc32081ac9687 0x25844fa85748c83)))) (q (q (q (w 0x2d1e27784d8968b 0x2d2616882d515e1 0x12aa5a5c6ad0a45 0x14b459b4b4d88a6) (w 0x16d43f84b4f8a26 0x2d4e1d0873c96a3 0x111a5aac52d0bbd 0xdc25abc35f06ba)) (q (w 0xc9448a4b598672 0x243c1ea83ae96b7 0x1a76029869c96bb 0x2d7e1b883190605) (w 0xeba5b0c8fb0fe9 0x3840954b63866e 0x1b41f3839708a2 0xf9e1b8837705ba))) (q (q (w 0x13525b2c1db037d 0x245c16e87fb095e 0x20c4e44b6786e2 0x9442d04083810e) (w 0x177a2d0c5750af6 0xd041b84b698a96 0x2db60708aa296d7 0x42c22880b70531)) (q (w 0x2dc603689de96df 0x2dce16d85490bc5 0xd662e983590a7d 0xd0c29fc8db0a55) (w 0x29b619c8a6c91b7 0x1134222c0b50889 0x129a5bac33f121e 0xe3431d48eb91d6))))))) (q (q (q (q (q (q (w 0x72c28a4b778d32 0x6040aa85330abe 0x165c2e384d70d1a 0x13c41c8838d0b2a) (w 0x1fac3fb87ff1606 0x1c6437f84af0f66 0x18244b08a7b11e6 0x1a625bcc7fb15d2)) (q (w 0x2ddc1744b7b8c76 0x261427884d70046 0x1143f587f70ffe 0x2df6168848a96ef) (w 0x1ffc20b8aff0edd 0x1fdc394835895ff 0x164c47985570fd6 0x2dfe40188050a1a))) (q (q (w 0x2ad25c0c2ef1645 0x33c5c083f9072e 0x148c3f983250686 0xfec5bf8543067a) (w 0x105c3b7840d0826 0x20044018b6115fe 0x1fbc3fc84bb0fea 0xf8c5bb40cf808a)) (q (w 0x104c4b08a7b095e 0x16d43fd88fb081a 0x13dc0b584d6867b 0x2ad613185c089ef) (w 0x29a428a4aff89ae 0x2bfc27785630a5a 0x15dc11682370fd2 0xcf457486090e32)))) (q (q (q (w 0x23cc4b089f514f6 0xcf62da87fb095e 0x184c29c834f0a25 0x8c17486990c76) (w 0x165c2dc84d509ae 0x104c20684f7067a 0x2ba453d860911f6 0x33c3fe84af12c2)) (q (w 0x1fdc1f185b50ff6 0x1fd402287b30fd6 0x99a067c8011006 0x150c2ef433d8ae6) (w 0x16e638288fa8a73 0x2522067c7f5019e 0x1c4c2ce4aff89ba 0x1b41bc459d8d1a))) (q (q (w 0xfac49c812c96c3 0x2dfe01082ea96ef 0x1672540c35b1501 0xdda12bc257079a) (w 0x167604189c90686 0x95e2ec82570ba5 0x27261dd810b08a1 0xb6a5c0c35d0ac5)) (q (w 0x2e0e2a183650f6a 0xbe448b874106f1 0x2e1617788f08e83 0x23fa24ec35d0939) (w 0x12745414b819702 0x2afe2818abe893b 0x159a5c3cab1025d 0xd6c5464b898a86))))) (q (q (q (q (w 0x15fc2c385dd0a46 0x1fe43f680c7015a 0x9dc09d876e815b 0x242648485c6818f) (w 0x1fd406785b30b71 0x16e63468712819f 0x182428a83910d39 0x1fdc2578ae912fe)) (q (w 0x1ffc29780450fd6 0x2dfc4ef469d8ffa 0x18fc4b0897707d6 0x118c25283911322) (w 0x2b4c47f497f88ca 0x2a361f189b700da 0x1c64490897d16ed 0xc2c5464ad38e46))) (q (q (w 0x2b4c27e85bf09de 0x1143f787eb0fee 0x114c5ba44fd8aae 0x33c22c87f3151b) (w 0x2b4e02287ef0fea 0x118c569869d152d 0x1fd4067845908ca 0x25fa54bc8051002)) (q (w 0x1fd406787eb0fee 0x1fc45ba869d008a 0x1143f787ff152e 0x1fcc232846308a6) (w 0x20043fa80cf08b2 0x2a34067469d900a 0x1a924bfc0450fde 0x164c2df86c50622)))) (q (q (q (w 0x2ba438c896f1006 0x16d43fd84af11e6 0x119423187eb0fee 0x20143fa80cf08b2) (w 0x2b92352c7f10ffa 0x25bc40185930826 0x16d43fd84af15d2 0x1fac3fb87f10d4a)) (q (w 0x33c22c846508c6 0x1a963fe88050fea 0x1344401859309f9 0x11643f9846508c6) (w 0x2b4c35287f5019e 0x13f6400869d100a 0xe5c22580e115a9 0xc9428985cf0aea))) (q (q (w 0x2bec304896f07ce 0x12bc4988ae9131e 0x1fcc22984fd0ff6 0x1fbc3fa80cf08b2) (w 0x2b4c35287fd008a 0xf8c3828801100a 0x20043fa8ad30d4a 0x1fc21f3c5b3100a)) (q (w 0x11643f983e715a2 0x33c22987f5100a 0xf9e06787f5094a 0x20e2ce808313f9) (w 0xf8227ec06d0e65 0x200c581859107e6 0xbbc16d83b1018a 0x13f41bb83790672)))))) (q (q (q (q (q (w 0x114c3fc87ed0106 0x1fbc067845b0f26 0x1d2c498898f008a 0x20e3fa87ff072a) (w 0x2de42d08431169d 0x18243fd85c9095e 0x1a343898ae912de 0x1fac3fb87ff0722)) (q (w 0x33c3fa845708aa 0x31404187fc818b 0x2cda041c7f107ce 0x153459b40c58a86) (w 0x2a8c1bb43b191e2 0x14b42898325086a 0xb7426a84ef0ac6 0x263c3048a7b0762))) (q (q (w 0x12bc4988ae912c2 0x1fec04180c50ffa 0xf9c3f9880116a2 0x20e02287ef019e) (w 0xec606784a50fe9 0x1c642df40838106 0x16762a185e287c3 0x1fcc4008b530105)) (q (w 0x20e06787f5094a 0x1e443f845a192fe 0xe5c22580e10b6a 0x173e04180cf08a6) (w 0x1fc234ec18d02f5 0x1c142e785b50e7a 0x1ffa2e7c7f50b6a 0x135427785590ac6)))) (q (q (q (w 0x144c1bc852d05ba 0x263c3048a7b16da 0x12bc4988ae912c2 0x112c48783250ffa) (w 0x1fbc0678453088e 0x173c3fd8083008a 0x111432746a59002 0x12bc574860912de)) (q (w 0x114c35285a10ffa 0x1fbc04183e7019e 0x20042e787fb008a 0xb7427e83788107) (w 0x31c39188fd1242 0x1c4c3a584b51682 0x264434683950c7a 0x1fec401830509e2))) (q (q (w 0x3143ff85b1015a 0x1fbc3f587f70a1a 0x20c2b685c9008a 0x1fcc22a845707ce) (w 0xb6a056c7f5019e 0xb541a540c5906a 0x16cc18180c500be 0x1d2c06385c680bf)) (q (w 0xfaa063c39509e2 0x17c16788f105ba 0x2bec47280c70ffe 0x1fc4401893112c2) (w 0x2b42d885b30ff6 0x1143f787f90fda 0xec43fa808307ce 0x2b616a855080bf))))) (q (q (q (q (w 0x111a063c5b30105 0xec619b8965088a 0xf9c06784530bc1 0x114c2bf8b2887cf) (w 0x17c06387f1019e 0xde202fc08307ce 0x2cac21e408385e6 0xddc1bc832505f2)) (q (w 0x13544a68512818f 0xf9e2c98b02819f 0x2842222c3a115bd 0x2dc41bc45a191e6) (w 0xac1e083f88b9f 0xbbc327c9af000a 0x1b1609c805e8d4b 0xbe44018a8307cd))) (q (q (w 0xfec3fc80450fde 0x200c2da8b0287cf 0xdc41ae8b228e0b 0x1c4c57e83e68e27) (w 0x2a1440185930e0a 0x1143f7805f083e 0x1fcc23087ed0ff2 0xfec3628793100a)) (q (w 0x1fc41d08b0087cf 0x1fcc23083e70e0b 0xf9e3628793100a 0x148c3fe804b1005) (w 0x11843ff8ae9131a 0x1b2c3c988050fe6 0xd6c48b856d0d5a 0xf9c25586c5091a)))) (q (q (q (w 0x1143f7805f1692 0x245c2b68b4a8e27 0x2d9a39ec0450fde 0x13bc39e87fd0dbe) (w 0xd6c36587130ac6 0xf9c25586c5091a 0x17c02287ef1692 0x1b7e4ab829087cf)) (q (w 0x1fcc23083e70e09 0xf9e40286c50f26 0xfbc224893316d9 0x11bc19b837106ee) (w 0x1143f7805f150a 0x200a224c7ed0ff2 0x1fc402f85858b0a 0x173a224c3e70892))) (q (q (w 0x2bc402287ef05de 0x1fc2382c05f08de 0x112425587050b0a 0x173a1f3c05f07ce) (w 0x123425584498632 0x1b1402287ef1692 0xf9c400813d059e 0x11243f7458580be)) (q (w 0xf9c400813d008a 0x1c142c2471380be 0x1c1602f87130956 0x2c6c2568a9f1309) (w 0x161409e82cf0b62 0x1143f783e71002 0x200c38287f100be 0x2ab408c80d88e7b)))))))) (q (q (q (q (q (q (q (w 0x4fc3b786e10816 0x2abc2f489210c52 0x1e4c40288030e7a 0x1fc425584530d8a) (w 0x46602f87130e0a 0x4fc3b7840b136d 0xddc16e806d0fe2 0xc6c2e746c586e2)) (q (w 0x200c362833f1596 0x161409e87050232 0x1c4c25583e71002 0x17c02287ef0ff2) (w 0xf9e4b18b728233 0x107c3f883fb0889 0x17c18c837900da 0x2d241f380450fde))) (q (q (w 0x17c08c87ed0ff2 0x12bc4c245859002 0xde406382dd0ff6 0x4ac03680450fde) (w 0x17c09c879301d2 0x24c436085e91242 0xc6447840c79006 0x161406387fc8b9f)) (q (w 0x2cea063c8010fe6 0x1fb43fc8af112c6 0x23c22c2c05f0232 0x1b16167831906ca) (w 0x1143f780c70b0a 0x1b0456340c78232 0xbbc1b883251262 0x1e4c4b184530fe6)))) (q (q (q (w 0x1fe406384ab090a 0x17c02287ef0fda 0x114c3f984930232 0x12ac24287931002) (w 0x31e08c805f018e 0x109c3b782771005 0x1fec2788909027a 0x200c1fd87ff0b62)) (q (w 0x1f7a213c05f018e 0x1e4c3f985e91242 0x1fc408c84ab090a 0x17c06384270b66) (w 0x44405a8ae0884f 0xa5c14c85df037a 0x99c2e0822d0b22 0x1f7c319895311ca))) (q (q (w 0x173a249c7930fe6 0x1fa22c2c2cf1706 0x1b843f984930da2 0x13bc255848508a6) (w 0x200c2c285b30fe2 0x252418d8371064a 0x109c09e87ed0ff2 0x17c02287ef018e)) (q (w 0x24843f144278232 0x23c417787f10bd2 0x31c09e82cf084e 0x17c02287ef0fe6) (w 0xec42248af0818f 0x46406384710956 0x11602f80450fde 0x1fd402fc5f31005))))) (q (q (q (q (w 0x4662f58802818f 0x11260228427900a 0x11406389d10fdd 0x7404b44938ffe) (w 0x1a6430282ed00d2 0x171431d869504f2 0x9242c8845f070a 0x11dc54585e50876)) (q (w 0x13444cf88e50c36 0xcb410181970442 0x2a0c31886330c6a 0x153431c87fd0ace) (w 0x1cc07483e7069a 0x1e4c3a5841b150a 0x4e40a087f10ede 0x258c4008abd027e))) (q (q (w 0x1fb4277831f027a 0x1ecc3f587f70ff2 0x178204bc3fb1006 0x2af440082798b4a) (w 0x2a1454587f10952 0x15a42a6854f044a 0x1fe43f680970ac6 0x16942ef40979006)) (q (w 0x14140eb8b0e85db 0x252429386f90ace 0x2b2419287fd15b6 0x18e4318899f0876) (w 0x12043c9874b01d2 0x4e40a0845312c6 0x1fb440180970956 0x31c3f787f30ff2)))) (q (q (q (w 0x25e2498449008a 0x9a2063c60f0521 0xd7c2b143858cde 0x17c022445f85b6) (w 0x1fc459d8a8488ef 0x1fb409e8801157a 0x1ffc22487f30ff2 0x1fd402288030be2)) (q (w 0x1ffc362896308ee 0x1fe43f688030be2 0x11dc3fa8097008a 0x1a941bc413d8892) (w 0x200455e87f105de 0x12ac4b1847d0fe6 0x11243fc813d0282 0x200c23b87f50fda))) (q (q (w 0x2d6c1f54493812e 0x18cc4cf89770876 0x1fc420587e30c62 0x1dbc07484930b66) (w 0x12143c98803027e 0x4f43f984ab08a6 0x11dc3fa80970892 0xb6c1ea8ab8812f)) (q (w 0xefa09ec54d0a86 0x4f42f14449816e 0x4f623887f90fda 0x2ae43f8839713c9) (w 0x4f4167841f06ca 0x17c43ff81410e96 0x201423887ed1006 0x1fbc23b87f50232)))))) (q (q (q (q (q (w 0x2a8208cc097008a 0x11c41d882db07ba 0x112a09ec7f90fda 0x16943668acd021e) (w 0x145458aa111c2 0x77411282b50682 0x27842b18371135e 0x2a1409e831f0632)) (q (w 0x2dd41d881390282 0x1fd440287ff08e2 0x200c2f985eb0be2 0x1143fc87ed0232) (w 0x11c4213410f812e 0x11402f87f50956 0x177a022c10f012e 0x1664586405f83ba))) (q (q (w 0xe3434a40978b36 0x4660788438821f 0xa7a09ec5830a51 0x12dc29543b18372) (w 0x11de15485d8884f 0x2c32249c19f03f9 0x1a27cc4f909f6 0x3dc3014529847e)) (q (w 0x3e4300458381e6 0x11fc16d458581ea 0x178a23fc4ab0906 0x42414d448388fa) (w 0xb40fb869c8b9f 0x21604281fe8bcb 0x7f230dc1b90535 0x22c1bd46398422)))) (q (q (q (w 0x27340be82008c77 0x1a9601982008d3b 0x111a362c33f16b9 0x112a370c44d016a) (w 0x16da382c3db07aa 0xa5a389c4b90b1e 0xb44216473d847e 0x16e45a044298852)) (q (w 0x424197844a885b 0x90414c432f88f6 0x137c18d85088b73 0x13ae275817c8e97) (w 0x5f23c8c1dd0bc5 0x5dc0fd47938322 0xa6c05982968f67 0x3a424d812a8fc7))) (q (q (w 0x15fc1ec85ac8fd3 0x15fe10d856687b3 0x112a3f6c2fb1245 0x107424e47ef9316) (w 0x1fce11b8576883b 0x159a3fbc25d048d 0x2c40a847f98422 0x1ff647285c08ff7)) (q (w 0xa6a401c38b0eb1 0x5341004805836e 0x19dc14648fd829e 0x2d94291467783da) (w 0x1bac28b49238a56 0x184446c826a9267 0x11ec3ce48d982de 0x255e16e84da929b))))) (q (q (q (q (w 0x15d24bfc33f0a55 0x8dc2bc4985895e 0x9ac0cf8a90936f 0xae45bd82e8939b) (w 0x27964b7857893a3 0x992508c65d03d5 0x13045144a8b846e 0x88415b4a8d857e)) (q (w 0x2a5e2b188a49523 0x113254fca230b81 0x2a8e57b83bf07ae 0x223a557c3d7077d) (w 0xc6c1bc4ab982de 0x2c5c3f74abd91fe 0x11d653282d108ea 0x1fbe11782a30519))) (q (q (w 0x29d2563c2f112c5 0xc6c4d84a758bce 0x19c0348a2895a3 0x3b405e811c80d3) (w 0x2b4e257857681db 0x2b6e292835d0a55 0x2b7e03f80710ea5 0x214a4dcc9b90089)) (q (w 0x19640f84ae59006 0x2bc603f89de8cb3 0x1e6a4c3c16f130d 0x1eaa57bc80b01ce) (w 0x129a57ec81901ce 0x151c2924b0188ce 0x27ce4f985e88a8f 0x6b60d686010ca1)))) (q (q (q (w 0x1a3a328c2190ec5 0x2c0e454800d000e 0x2c3e109820f000d 0x1c0a7814d03f5) (w 0x2c7a0a6c165001a 0x2c5e0fe81fb00b6 0x440a64b1f8fc6 0x2c7e58f829a829b)) (q (w 0xf5c1e04b298362 0xf7c2d643c18882 0x2cde2f18b2b8bbe 0x1ff639784f10ff9) (w 0x170a5a0c1db0acd 0x63c0fd48eb91d6 0x2cac59c4b498326 0xf5c1de4b2b8a96))) (q (q (w 0x292652485ac877b 0xa5a59cc94703b6 0x29242d54b4b84b2 0x19a61c486688b57) (w 0x29263d583950e89 0x2d3e22c845b0f61 0x2d4642883871105 0x2d4e44384170ef5)) (q (w 0x5f25b2c5430ac9 0x1b642594b67831e 0xe1c3b04b6d8c0a 0x1144555834896e3) (w 0x2dce1ca88bc8693 0xa625bac35d1509 0x22225bbca21048e 0x2d3e5a7879f08ce))))))) (q (q (q (q (q (q (w 0x1d8a5bcca6f10bd 0x1d0a5bdc7670b26 0xd7c2a84b7f872a 0x17842ef81b91707) (w 0x2e360dc852a9717 0x224a5c7c5b10e25 0x16da401c8531006 0xe244494b9189da)) (q (w 0x19a45b887529727 0xb4424646699006 0x2d3c4f1448d859e 0x6e42d884b88ea7) (w 0x16e405a87e30b1e 0x2e0c2f044b98026 0x278e12f88038bbe 0x16cc1dec4410779))) (q (q (w 0x5d404244418b1e 0xac01881fe96e3 0x94c1ab87248063 0x17542e981d1030a) (w 0x7120e8c5ed0abe 0x5645a481ff00ba 0x157a0c9c193031e 0x1cb4510472589e2)) (q (w 0x2e5610b85689707 0x10ea5cbc65d0d6d 0x4242254b99865a 0x66c18f850a9737) (w 0x2e7e0d48514973b 0x167a3dec40b0f79 0xe4481459f8e2a 0x17cc46747158076)))) (q (q (q (w 0x1cea5d0c9a91132 0x1a5a483c4af120e 0x1df23b6c76d0816 0x225a5d1c4030816) (w 0x2e965d1878b080a 0x2e9e43384170ef1 0x17525d2cba510ea 0x83c15b495192a2)) (q (w 0x2eae02e81fa9753 0x2eb6138822f1609 0x7fa5d5cbab03fd 0x2af20c8c1970322) (w 0x2dcc3af4abd859e 0x114c225875296e7 0x1a5403b8602975f 0x2ece2d382da9763))) (q (q (w 0x12ea25ec2c70979 0xf8c4dd44bb8992 0xf0605a83c0976b 0x13aa2a9c4cd0aa5) (w 0x2e8c5d344eb8066 0x2a061618a809747 0x19fa36ec0110db9 0x17b453b467f8bd6)) (q (w 0x2e9e24f83e894ef 0x2b2259fc497167d 0x126c5974ac98932 0x24ee24d893a965f) (w 0x2a325dbc49f0259 0x57c5954a8d8296 0x125e24b8af29657 0x6b2579c2bd1669))))) (q (q (q (q (w 0xb6423a41ad828e 0x11d62f8890a85b3 0x1f4a485c5eb1565 0x127c59047d3859e) (w 0x2c362628b0c9567 0x13e237cc2cb0df1 0x131404b44f98986 0x111624d8444812f)) (q (w 0x26d2393c4c30e4d 0x1406949b5893e 0x59436e40d181a2 0x12e612084b881a7) (w 0x1c7a025c5f10095 0xb3c37c46dd8932 0x1c7e0ed85508df3 0x20600086190101))) (q (q (w 0x186627385890d59 0x4c2590c9ed056d 0x110c1a541318b02 0x8742b44b3580c6) (w 0x2eee23886e09773 0x135a5dec4530895 0xcfc1bb4bbf895e 0x2eac0ed81c49783)) (q (w 0xb3c50d4bc383f6 0x2f1e17084d8978b 0x2f26036816703fd 0x15925e5c6d90969) (w 0x159a5e6c4cb099a 0x2f142844bcf9786 0x2f460328376978b 0x233a5e9c38b0ec9)))) (q (q (q (w 0x6fa5eac8bb09e2 0x6fe292852300ca 0x28c62ff8a310a29 0x15562928adb0aa9) (w 0x3447ec01111f9 0x83c1098165161e 0x34008869695b7 0x21da5ebc8ad000e)) (q (w 0x14625ecc8730b26 0xb441804bdb865a 0x2f7e19f8a0897bb 0xa025f0c3f306e1) (w 0x153c2b34be393f6 0x1d2e3a5837097cb 0x50a5f3c3210085 0xd840354be98242))) (q (q (w 0x225c24b887886c3 0x2be0578298892f 0x178a5f5c72d0531 0x2fbe2a18bed88e2) (w 0x29fa5f8c5050ad1 0x22c253fc54f0b56 0x2fce45688a90b26 0x1a5c4ae85931605)) (q (w 0x2fcc003800d0022 0x1d8c1c5885e97eb 0xe4e1c9868c97ef 0x54a5fcc1b90a49) (w 0x1324003800d0022 0x23242c988c48993 0x19060e6864097f7 0x4425fec213056d)))))) (q (q (q (q (q (w 0x2ffe3f1829b00c6 0x2d7e5af82c106e1 0x1702600c1f506ed 0x6e458f4c0389e2) (w 0xb0c1668a9a980b 0x13a41b94a9b858e 0x29060468a4089d3 0x47405e80bf00d1)) (q (w 0x38c3014c07823e 0x4242264c0981ca 0x303610e81fc9817 0x10a24f1c15f13c5) (w 0x102c59f44298952 0x97c38f85de981f 0x66c2858281059e 0x2cdc05685ac9823))) (q (q (w 0x110c5ff40ad9006 0x15540ee85249827 0x159c5e28568982b 0x305e1928450978b) (w 0x2f425dec3971779 0x2bb433f405d80ba 0x8942b44aed8bd6 0x306e11285669833)) (q (w 0x89460ec5030ad1 0x2c5e0858b16983f 0xcfc54e82c10605 0x9dc2058a3a9843) (w 0x308e11b82669477 0x1de24a8c9510aed 0x16d43bc4c25893e 0x1dc2614c49f184f)))) (q (q (q (w 0x1e2c2c98a130532 0x110c1a0802b0ff6 0x114c1b8837911da 0x11c43c684730ed2) (w 0x1e0c2d98789095e 0xbbc54e87851852 0x1e0423682db184a 0x23b6081846f0eea)) (q (w 0x23b4509c49b0ef5 0x30a6250877691db 0x1c0a748ed91da 0x5bc42c4c2b8022) (w 0x30be073879e985b 0x24fa49dc12b1276 0x7aa499c1a91266 0x158a23cc57708f2))) (q (q (w 0x18ca618c4cb099a 0x12bc43f4c3393ea 0x30be07d8c2e986b 0x5bc5cf870d04c9) (w 0x7ea386c237095e 0x217a61bc167033e 0x105c47d4c3980ea 0x40c44a87890be6)) (q (w 0x44003895e9877 0x7140fe4c3d801a 0x1e5261fc003005a 0x30fc0be4c4181d2) (w 0x30f64468c3c987f 0x3400880070d0d 0x445814c43913a 0x14b419285169607))))) (q (q (q (w 0x284650885e8988b 0x1092623c16f1171 0x23a409444258942 0x31262f6873a91d3) (w 0x552625c19f03d5 0x956263818104aa 0x26da626c07f10a5 0x11ec2f049b78742)) (q (w 0x31462978b9e989f 0x10ea629c3dd0855 0x5d40ff46df8dbe 0x315e2f5887498ab) (w 0x39c0924c598bb2 0x3164398892118b7 0x1b409c879d0552 0x12ac229856f0a5a))) (q (q (w 0xddc1b882db0632 0x1c9a62cc86b104e 0x118c34a4c5d88ca 0x1b5c259446388ca) (w 0x164c2cd8b6c88cb 0x317e1c8846296db 0x318613a82710c09 0x1752631cbd90b81)) (q (w 0x1fca2ddc55f0b76 0x29523f9c87317b2 0x21c4f34c658776 0x269e03689a6810f) (w 0x633c6ef0a29 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,15532473782929018912775),(24,96768768532615),(34,11677712430),(37,114852565094406983399596124),(42,126033247002113479417102347),(46,13892935819),(47,139104596926637),(52,16616688715103144019930474951534026758),(64,1582191371073917348503010435743750),(65,113812943519879),(66,792729752825897095),(67,127007485730951),(75,2535600817311215543840439949131810),(84,15532527832722422530067),(86,9335142504363957059756),(87,102816283811987),(98,76473450457222096153542850),(99,1950091627960025114),(103,896376796195283413657660768326),(104,14362542231),(105,1026919683100868776),(118,85837127803408787347546131),(129,1835103),(131,1414193508939948058),(135,123314603015266128867426370),(137,119859250954395),(138,138552827412575),(140,104575551798932480008347677),(147,188572552609806),(152,16443408563),(158,74055672631994578025996458),(166,8412526042313250930856),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(178,107214464712872),(185,10847144907794660253702),(189,95668787273862),(190,126455112851590),(200,128104850071694),(201,1053944579802652841),(213,2170465435547780508135207559380998),(214,163425616307353245215308726278),(215,2150183021712667094620374800023562),(221,1058442130840731787),(223,8707921672960638042284),(224,1053944579064430763),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(232,34714767393885933500583382057903757640672481845282),(285,11289920815357093109778),(289,29058547750),(290,133053390684339),(291,133052988022930),(298,14905496164052754554914),(299,4237315833064303522959802078134545244209348674),(316,139104530170037),(356,14794739153262386675778),(364,139102919499930),(367,16617114724944771795730637837180223498),(372,12027664488512367419398),(373,12027736546106405347334),(374,139104530301109),(383,963883583378350214),(384,1035941177416278150),(385,8486466158039662133442),(403,995415927796752562),(407,1139544311085883549),(409,12175256455500821782538),(410,262466865186225991416331452422),(414,1396180213633278008),(419,981897982156300426),(420,8634062630277010899082),(421,1053962173263995018),(428,517250467903347459517702984790224400875586),(432,1067447680156934282),(434,1139543212648243401),(442,113813011087375),(450,29058596902),(457,122407908650548009623896081),(460,2028466291749516060052333485178886),(462,1067481768373346442),(468,12470404365078758055954),(469,12470512451469814947858),(470,12470512453668838203410),(471,8929215044004330766538),(472,1058448728716075162),(474,1414180314733232170),(475,1094495120404332698),(478,995413179554291858),(479,1089988771796639890),(480,133055739748507),(492,16443400372),(496,15200693644017212915800),(499,76473229087284363116740802),(526,623994626214575619726189887691),(529,3481903),(530,355825057190330382),(531,1094503917571096746),(532,121510599245976),(534,4192714342501109059612010883309064809450373186),(544,73753441132047226266411154),(546,517963990832963598),(548,1089988771796639923),(559,72846340947973834312057026),(561,123315045737123898500644930),(562,222109000056931),(564,2028478672963555933725056765018140),(565,2515266406971510306941989988876316),(570,4464634545523806421080),(571,114852675792881974466011165),(572,287236849347309189185243791398),(575,8412728726288393060509),(577,139104060448981),(579,9335079443521531822237),(580,16175136913),(582,1135028616763613340),(585,96768768458795),(587,554663028300202893545627140121),(590,76171219020333937954742472),(600,194620672491619),(601,194621209362531),(602,194621209395299),(604,1099011912291967123),(605,1859799),(606,16242262243),(612,124806650757288),(625,15637995687),(628,8523418192982236782734),(629,13356040359),(635,1612355193965133865),(636,2535600816102142132265419658395682),(638,19194306657),(639,13282196226605859799080),(643,131957033582760),(644,128108541313192),(645,131957033337000),(647,4650209049288385189583074884517069763633700946),(656,8670992143371883397274),(660,73450656099157882072006791),(668,139104597450987),(671,1058470171139195019),(672,13429788193594314162220),(675,1085496717980573866),(680,1080994218401956012),(681,1135037413930541228),(682,9298240006267967209642),(695,132506990485703),(703,16175169711),(705,15089733922307694616582),(706,14942272563556993163270),(718,139104396075228),(719,15053101674829869383732),(720,38690090848697360352739384),(724,138554908754132),(725,134706416681140),(726,134706416484532),(727,1135041812513849524),(732,133603213394067),(733,63145794043468081231188187460934246448),(734,14161502355),(743,120409073991837),(754,11879637135),(756,28992077918),(763,14757976291497346990176),(764,14351864145614343323654),(765,120410415939723),(766,14499438098204019736582),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,13355929156954310008879),(772,3416427),(773,3481969),(774,1292559484488826894),(775,3547451),(776,1360143715469180942),(777,14499591230488700059682),(779,14647165183078376472610),(780,15235178663),(781,129205167055002),(782,14794739135668052885538),(786,3449113),(787,3514649),(788,3547417),(790,3416349),(791,3383583),(795,576512434651742225),(796,1085463729074946190),(797,932356186829086859),(798,3187043),(799,3187015),(800,2028392006581302911773276692037642),(801,14647165200672710262850),(802,102816686686381),(804,3285287),(806,3318087),(807,40213568972642385775932990387867746447),(808,1089968428347703312),(809,3383599),(812,4722789847075960176654),(814,3547439),(815,3186995),(817,11326598117525976858630),(818,3383607),(820,131956429406352),(823,3547447),(826,3383611),(827,18136064235226508149735438),(831,14020088512500852293692),(834,3350845),(835,1035908187906162790),(836,3318099),(837,76171219020333937954750664),(838,14942313105852063088706),(839,1089951383434608754),(840,1080944184179867760),(841,702641815480746012),(842,15052993570294320398402),(843,80273610948728),(845,1053922586415644778),(846,1035924132972314758),(848,3481935),(849,3514703),(850,896312544523829383),(851,1089988771796639931),(852,15705358563),(854,16242229475),(855,2842967),(856,15637807273),(858,2515308503280075497729613917339700),(860,38689205310399632647012378),(861,133056142303399),(862,1058469622188753101),(864,3514715),(866,73148683047312037668110543),(867,16443400371),(869,130307229155533),(870,1103514963975757970),(871,3514721),(872,50583642390587),(874,68725987041368),(877,3383655),(878,4722848418613416312911),(879,232760536037143348928926007322),(880,120960977551507),(882,222108463186019),(884,3383659),(885,2973999),(886,1693419988130209817),(887,3481963),(892,76473487400253688167121097),(893,13466573562360965169186),(894,70374650470470),(897,309521583996834513706558095408),(898,120411087610010),(899,119858445148206),(901,1612345298024710191),(902,34760602292582298973306927),(903,134706416525492),(905,73753109108664451861070002),(906,16617053857904990317674203731435069449),(907,122408203798455938494070850),(910,23287824478),(911,1080994218401956011),(914,111225898316026438285582384),(915,2454431560583041301546289728946210),(917,309521584070648513799190675530),(918,1053937981860438171),(921,19193929742),(922,19193880635),(923,12765709902292852490266),(924,36574286196931022469922886),(925,28455207006),(926,133603213615274),(927,116011027546259),(928,8634116677871190270156),(932,47832514314266),(933,128106997825704),(937,1135030266030686301),(950,5608467799828595417175),(968,139102986313901),(969,128108541042822),(985,1040428282691272873),(986,139104060383445),(988,837749804301860922),(990,38690090862203210962714649),(992,927821796849270862),(994,963869287847886934),(996,981864992377716826),(998,8053899350),(1001,8486488679886425268418),(1003,139104530170069),(1005,98412129615898),(1007,157236270391325),(1009,12550750355),(1011,1135006073687965820),(1012,157236269916174),(1014,118211392708743),(1015,1414199006430928938),(1017,916151800327005093586069536827),(1019,134706416214162),(1020,132506990272685),(1021,873796744135131270),(1022,115154907229775632706363448),(1025,1139544862251368620),(1026,102816082509963),(1050,9335137995266369102024),(1128,8264925050529462878257),(1129,113257751650401),(1130,196819561537571),(1131,1360113478899417105),(1132,463898252564316174),(1133,129207784562827),(1134,1035951067181686880),(1135,1035951069798907993),(1136,1053943479552794762),(1137,783720353071489158),(1138,3449209),(1139,1008908577555570715),(1140,38690090862203211029610522),(1141,316949224343182218854402818104),(1142,121506236194840),(1143,1035947773545725979),(1144,1053962173465329862),(1145,27717009502),(1146,3088695),(1147,13893189647),(1148,4722911482202540408888),(1149,576514084926357592),(1150,4624869764775942602002249773301894),(1151,1135039612953886924),(1152,1080990364070625377),(1153,2028448957264014187371642338213922),(1154,3481959),(1155,38689869460746878073749542),(1156,4722911475605470642232),(1157,4612231017210527285304),(1158,15200693644017212915768),(1159,1058466873409683663),(1160,129205167079599),(1161,15839617219),(1162,13893189703),(1163,127008023109834),(1164,16980476021),(1165,113813078196363),(1166,13892804747),(1167,120960977592459),(1168,3547423),(1169,8670987639222433071242),(1170,1058448728514674830),(1171,1360143715536330794),(1172,12550619179),(1173,131956428898424),(1174,114852675792886373586575389),(1175,12550750235),(1176,28723642462),(1177,32644945066125572801159182),(1178,2482463),(1179,13892698183),(1180,13892116495),(1181,10552519480648845975566),(1182,15101296729),(1183,11142315338119512449038),(1184,8965991420966902775942),(1185,14020088512500382261301),(1186,166582320054286),(1187,139104596893867),(1188,139104396075240),(1189,1139543212648317130),(1190,9335047917225567240220),(1191,963850593868234838),(1192,316950433269082905973854011442),(1193,3449143),(1194,231455318130713),(1195,1612398074918617126),(1196,3416379),(1197,2580767),(1198,1134987379708313724),(1199,1008886590141939808),(1200,28186771550),(1201,9335079445721964413122),(1202,1139531116141191322),(1203,14362984543),(1204,107214867234971),(1205,14765744323),(1206,4722911482203211235366),(1207,3416435),(1208,23018799154),(1209,19260702758),(1210,16980418780),(1211,3449175),(1212,2810143),(1213,423386749323493402),(1214,3383639),(1215,1058470171944542378),(1216,2547999),(1217,117658147283078),(1218,13651113095330943262802),(1219,4722830405311532490766),(1220,2454451367624075750038007426965518),(1221,9335079443522806939842),(1222,3416445),(1223,3514655),(1224,14315123807345938333762),(1225,1139513522478481561),(1226,2072805),(1227,842274846687830140),(1228,12550815883),(1229,16174743727),(1230,2580791),(1231,3416411),(1232,544963044447559694),(1233,127008023109774),(1234,118211393167502),(1235,13892149263),(1236,15033442429),(1237,16107962497),(1238,117659421892654),(1239,932353986194964614),(1240,1035945575462789254),(1241,15369683039),(1242,48384350666766),(1243,13651113095329869389883),(1244,13825851438),(1245,14631485535),(1246,990912328639307915),(1247,14362894431),(1248,14630715487),(1249,13208413754460270542886),(1250,13825409119),(1251,14362280031),(1252,1094495119531794579),(1253,32644945174212514352021530),(1254,1396218699157168166),(1255,8634085096041432768608),(1256,247614002861602096447494873094),(1257,65977879126102),(1258,16980344941),(1259,1008926173768187931),(1260,126458870636646),(1261,423364756406321166),(1262,1035930179346415643),(1263,8590704654),(1264,132505715417264),(1265,1139542662825058485),(1266,1878064824006098994),(1267,127007485706375),(1268,16174678121),(1269,94905289007684416478355482),(1270,12416557208),(1271,1630414672786972770),(1272,3383667),(1273,4722789854223926706218),(1274,3449203),(1275,1507377),(1276,132502963200105),(1277,132503567728809),(1278,118211392684167),(1279,981863891188064346),(1280,1695939),(1281,1035947767102824487),(1282,8053997654),(1283,132506990731465),(1284,13893189767),(1285,16175169585),(1286,12550750259),(1287,12549775403),(1288,4722789847626051567654),(1289,119856968753176),(1290,113643491664804369251631160),(1291,1080981564823355409),(1292,7895999165808897777750),(1293,1135037413930401964),(1294,7651246166),(1295,117655395418198),(1296,102816753819802),(1297,3121529),(1298,129207784136843),(1299,2028448957264014187361744988487686),(1300,2028404384168011861222355525255174),(1301,113643749955256794804297784),(1302,1044962122311188519),(1303,1058466322848465038),(1304,492747810991224017340240771176099479879714),(1305,1396163167444582425),(1306,16175136943),(1307,113810661818503),(1308,13651153631026661179442),(1309,4722911475605000470553),(1310,8633913992245169733770),(1311,1090003058870198289),(1312,113811198918791),(1313,16174743721),(1314,837765196256469035),(1315,16175136817),(1316,1080949682140356636),(1317,1139543212648317098),(1318,16979501149),(1319,139102985822317),(1320,96216797241383),(1321,16980344949),(1322,990912328639144083),(1323,1080981567977562198),(1324,1666395090623021115),(1325,963849492678582358),(1326,139102986346675),(1327,76472970792326687528386754),(1328,986406529451647123),(1329,1053937981860438159),(1330,14698438810),(1331,118211393175753),(1332,12550815787),(1333,68916704763853643288092819),(1334,1085496717980852429),(1335,9298086821201158496334),(1336,139103322202328),(1337,1058466323049865370),(1338,113643491624267574021652505),(1339,14020088508102268911676),(1340,12507189738243388162054),(1341,3449191),(1342,8412728729038447247554),(1343,1139543762806407341),(1344,1026942225639629000),(1345,1085497268005273800),(1346,8412728726839155589314),(1347,225206372802052134),(1348,252227970566275110),(1349,1396179110363332646),(1350,29922832695026112912244742),(1351,113643749955257344492765209),(1352,16174743725),(1353,1914089222441615402),(1354,2028404386283890317982686632820742),(1355,129757943210096),(1356,8043744272225300602907),(1357,1135039063264878779),(1358,129207314800838),(1359,14056995511447220715576),(1360,139104597319899),(1361,599229175598864247485581377675),(1362,96218677125262),(1363,10589007612394208985176),(1364,4722803383716721393690),(1365,120410617782426),(1366,19193847834),(1367,1089992620221554834),(1368,2842911),(1369,544983389170769934),(1370,113643749955257345633574951),(1371,16174424169),(1372,1035951066040360999),(1373,51680805011470),(1374,9298244509316563935374),(1375,132506990731433),(1376,13356005721448725102666),(1377,1441849),(1378,8412728726838417309849),(1379,626467483757213892971438072002),(1380,12765628834750780792861),(1381,9298244509318241878237),(1382,134702725243050),(1383,157236471488541),(1384,1049465171377447046),(1385,13651113095330943262770),(1386,8590704666),(1387,19260702770),(1388,517965638153994266),(1389,1026919682966675598),(1390,164713282745031409446765345747051963564038),(1391,113259361722383),(1392,73753441181594520896553131),(1393,13208413754460270772294),(1394,1008919575893254240),(1395,70375053156411),(1396,27918336094),(1397,4722929486155689426973),(1398,4612231017210527318076),(1399,4722929496601989464156),(1400,70375053058095),(1401,282280555275775397087943393298),(1402,9335151504965538218178),(1403,927843788289327131),(1404,4722789854223926706202),(1405,3514711),(1406,1080966175620202523),(1407,1139543212648358115),(1408,106390195055573523063570461),(1409,8929251051358054056050),(1410,70375052869682),(1411,132506923172013),(1412,4722789853673566847002),(1413,576527279065546777),(1414,2535581007851665260734022372622370),(1415,1026919682966675591),(1416,129205167038618),(1417,16174678185),(1418,1974441),(1419,66195846802871445708161179),(1420,9298240006267967611082),(1421,76171182131347190535807180),(1422,466993),(1423,873801143859667114),(1424,11812577432),(1425,1085497267870949576),(1426,2271889873848535090615370251567138),(1427,1135039612953878729),(1428,873801143859667117),(1429,139104463184045),(1430,120960977616971),(1431,1558314196654506013),(1432,12549775387),(1433,111833755868118619438080050),(1434,1053963822531436699),(1435,139104463192244),(1436,1139543758712709291),(1437,139104395952333),(1438,70730278001249820706291850),(1439,1540294300586934359),(1440,132502963724459),(1441,133053457793194),(1442,4722888963654916227154),(1443,1612416766616059942),(1444,101716571013289),(1445,102816753819818),(1446,15101263965),(1447,1135026963334570077),(1448,1080983771161567322),(1449,981868288160776281),(1450,16980541549),(1451,130306826453197),(1452,129206509478086),(1453,13892149319),(1454,599234011523580212577161568458),(1455,1035947225669820618),(1456,13893156879),(1457,73148129640483477639520461),(1458,1139543212648366256),(1459,126456253702278),(1460,139104597401773),(1461,120410416398475),(1462,2535600817310809674953263623241762),(1463,120410080764051),(1464,792729753027223687),(1465,1080992563093913697),(1466,71637267540893617756922050),(1467,1089973926577258642),(1468,9298248997517256466510),(1469,9298248963432396005392),(1470,8265136760399987286172),(1471,684626315781611544),(1472,1135039612953886923),(1473,70729060363004822636822699),(1474,8634058129426230116553),(1475,190771575865358),(1476,139104396075184),(1477,76473561182699992212930731),(1478,1058470170803527855),(1479,73753441168072177142481074),(1480,8929269091048149794982),(1481,1080987063388069905),(1482,132506721837225),(1483,2810159),(1484,104576031423286146071388186),(1485,990912328639144093),(1486,131957033476281),(1487,13355929156955920621615),(1488,16913268865),(1489,1008923974476701785),(1490,123159664853081),(1491,188022394642514),(1492,12349464749),(1493,96768768655499),(1494,576527279065620533),(1495,9298167934925336166493),(1496,16617053857906804222925970537476907014),(1497,76473598022154291630325941),(1498,14630510679),(1499,19193847822),(1500,132506721837201),(1501,1139534415481356435),(1502,120406858768467),(1503,13208386729564038815782),(1504,129207314800782),(1505,8744810635517526139046),(1506,76171219020333934464827560),(1507,13208337187767973437478),(1508,96768767614991),(1509,224308023345251),(1510,16175112368),(1511,8892384588107202551974),(1512,113810930253963),(1513,79172891189327),(1514,1135033558256984169),(1515,98967590600824),(1516,9298249001915302977622),(1517,13355924648408021327914),(1518,1035945026109628550),(1519,129207314800775),(1520,119311441715402),(1521,1085469227102896280),(1522,139104395591853),(1523,1049431082355728518),(1524,1008927822968979600),(1525,8633918497494601662635),(1526,139104060448987),(1527,1139543212648308955),(1528,132504641470633),(1529,138554707320949),(1530,9298248983227028275317),(1531,1089984369185931377),(1532,1062978719843836079),(1533,9298249016208954138736),(1534,12349464745),(1535,981896331747737756),(1536,932356185419800747),(1537,113643749955257346237980728),(1538,1058452577610760367),(1539,3166841946425577600608726120151796729356886022),(1540,15089733908563463725062),(1541,990912328102273181),(1542,1085463728873414798),(1543,12618117945200271351833),(1544,76473413581751094210814104),(1545,8154375214119725007003),(1546,9298240006267967250602),(1547,120410617364555),(1548,16175136937),(1549,16175169705),(1550,132506654736553),(1551,16175128745),(1552,8671005662968670707912),(1553,170432020308024),(1554,117657945497624),(1555,127003794259992),(1556,113259898986520),(1557,68915929865476964667949194),(1558,1035941169227751463),(1559,119857236893723),(1560,1974501),(1561,3039519),(1562,8486484121854260568154),(1563,96768767647783),(1564,8929151935873978343439),(1565,8929233021562958790748),(1566,1008905284121591904),(1567,579425458483167335003517681831),(1568,837755298705260571),(1569,1035926881885814886),(1570,1630433370859986986),(1571,126451890642983),(1572,233104854622302),(1573,1360181098931675174),(1574,1008919572671488015),(1575,139104597270685),(1576,109412398870107956040917039),(1577,1103501220080320664),(1578,792729753027199111),(1579,117656402239574),(1580,40047557445083829817525800724370997307),(1581,157234122432526),(1582,170161290163813531935665755039884986646562),(1583,123315045795672343192510530),(1584,15089981642828732006434),(1585,7626810005900735780738608136896568),(1586,1094495670428459155),(1587,1914089222441812010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a52634c33f0dc1 0x24744a74c6b98c2 0x31be07b85f898db 0x31262978c671891) (w 0x1f12063c0c70bd1 0x1cda638c2170422 0xc9419f886501f6 0xc0c1688c588e6f)) (q (w 0xc6c54e4c59904e 0xb43c9856898e7 0x26ea63ac1fb03fa 0x2be263bc967067e) (w 0x31e643289bb01f6 0x295a63dc4eb06f1 0x124a52bc21b0432 0x124e095829100da))) (q (q (w 0x1cca63ec27f0f89 0x4cc3bc8a331792 0x295c24980e70f3a 0x17a4307866f1242) (w 0x31fe09c879c8927 0x320e56a8c8181ce 0x2812249c49310ce 0x124e2b684930bd6)) (q (w 0x5ac04b4c85901a 0x1704134855f0832 0x199c3808097942a 0x199e27885e70e36) (w 0x25a380cc7b0401 0x18d447289530c16 0x1c0403681250c66 0x199c4ac8291033e)))) (q (q (q (w 0x86c109887109e2 0x179c3e188250406 0xa444ce8a32812f 0x7f40ff819f02ce) (w 0x1c0661b82688ccf 0x18cc4ac89530522 0x199c03681250c62 0x281409f8779012e)) (q (w 0x259c2d88c8110da 0x20342b68c850206 0x1bb42e888fa812f 0x219c0998779174a) (w 0x320c2f5896111ca 0x1e742b68a050bd6 0x40a519c80d0552 0xaa43ce8a330272))) (q (q (w 0x124a04bc80d012e 0x40a249c80d1466 0x9dc3bc8493027e 0x25e2b68097140a) (w 0x219a249ca5710cd 0x11bc5b14a05872a 0x9dc43a4a3385aa 0x254c09f87791846)) (q (w 0x2814640828f0cf2 0x86c10c88710eaa 0x295e4068873046e 0x9ac036816703f1) (w 0x183c146819f0e66 0x17bc2f489210cde 0x21cc11b810310ce 0x2d8e4c7812883f3))))) (q (q (q (q (w 0x199c61bc06d0249 0x19f44c7813f0ef2 0x295c0fc8c81051e 0x7e64068873046e) (w 0x21c43aa81391409 0xaa43ce821b0432 0x219c2f78b048ccf 0xadc09c826d0206)) (q (w 0x7e4154879d0cce 0x25c4068873046e 0x7e61c5884e812f 0x15a21c5ca0510e1) (w 0x9644cd46678a02 0x295e2818b64940b 0x2b2263dc5b110d9 0xb43c94c839562))) (q (q (w 0x1704527855e8f27 0x24f42e14a4f89e2 0x321e1438b04990b 0x2bca5f8cbf105b5) (w 0x3b408c83550182 0x18b44cf811f023a 0x25bc0708b3281db 0x47663c8ae915f2)) (q (w 0x1f1208fc16704c9 0x11c44dd4af38a9e 0x2b644394b338206 0x1de263cc5e10b4a) (w 0x1542644c277027e 0x169c51983af18ee 0x26ec55085e30b4a 0x1e740738c7912ce)))) (q (q (q (w 0x124c644821b0272 0x21d410782130f8a 0x11c454c8ad498f3 0x124c63c8b33090a) (w 0x21d410d88710be2 0x124e04b8877101a 0x64a63cc25f0bc1 0xe2c645c19b16ca)) (q (w 0x27b43aa8c790f8a 0x21dc09982b7026e 0x31e415b438b812e 0x2bce6458af2991b) (w 0x219c140813b14b5 0x9fc5d288e894b7 0x1644579887114b6 0x21d42f985e10bc6))) (q (q (w 0xe2c3ce80e7191a 0x25c43b810310ce 0x124c15b826d101a 0x23a62f88c028717) (w 0x178443688710b22 0x18cc2d88c8b11ca 0x323409488730502 0xadc04b887715b2)) (q (w 0x39c09f88751912 0xe2c24981390f3a 0x243c0c94a5b901a 0x2a8412f83d90502) (w 0x4fc52d89671376 0x124c04b8877056e 0x2534432438b8716 0x1b4c4908735159e)))))) (q (q (q (q (q (w 0x40c2298ba5094e 0x253643a88670be6 0x1f143aa8be5142d 0x253413e827f0276) (w 0x25c43b880d056e 0x124e433838b0926 0x18c43688ad901d9 0x114c4348b330252)) (q (w 0x3041d540ed8ef2 0x1a40aa811b0d12 0x21b411a817102d6 0x16c408c826704d2) (w 0x21cc316899f12a6 0xa8415286310c66 0x1de43aa812915b2 0x4fc0a08b3301da))) (q (q (w 0xc144328a991912 0x12144b184710f3a 0x20941c584530926 0x209c3e1886b10d2) (w 0x21d404b8877101a 0x3b611b8b04812f 0xcfc150c53f1245 0x136c18584fe8717)) (q (w 0xd7c16d43ab89ae 0x1d52249c56713c2 0x74c51444ff8452 0x7c42ec816d02d2) (w 0x1134036845303da 0x3ec07b886506ee 0x1fbc148823501c2 0x1f0c4348825051a)))) (q (q (q (w 0x135c2cc8c5c8a7f 0x5bc2ea85d91286 0x14ac436852d095a 0x67c0d084270a4e) (w 0x1f0c41287370a7e 0x5bc50e453f8bde 0x17662b681f10b33 0x5bc135828b025d)) (q (w 0x17a43378931131e 0x1fc2ec8737943a 0x21d43f8853f109e 0x183c32e89310d82) (w 0x29ec47987290bd2 0x219c2f7810312c2 0x1d5229fc56d10ee 0x7c42ecc071026e))) (q (q (w 0x1fc44a1c86d02de 0xa14135494d812e 0x16c4436894d02de 0xaa43ce80970fe2) (w 0x9924a6c80d10ee 0x14fa50bc27502d2 0x19bc32e8097129a 0x219c2f781030bd2)) (q (w 0x250a29fc80d10ee 0xa44073879d0b62 0x2c224a1c86f0352 0x1cca4a6c0f3046a) (w 0x17642f78931131e 0x14fc4a182a90f3a 0x183c32e80970fe2 0x21dc43385ef0bd2))))) (q (q (q (q (w 0x2a3229fc80d0206 0xa9c135816d02d2 0x2534584828d01ee 0x17a4307866f0fde) (w 0x2bb4229811c8bb3 0x250e0b7826a823b 0x253611b85e90cde 0x318430281691515)) (q (w 0xa8c4a684b10db2 0x1f0c434850d023a 0x17640d085e90cde 0x6a4437411d846e) (w 0x1fcc11b85d9023a 0x27d429f887317b2 0x25c3f8887512c2 0x219c2f78103101a))) (q (q (w 0x3cc63742a390ee 0x5b40b485ff0a7f 0xa343f7826b054e 0x17a4307866f1612) (w 0x2536099879c8bb3 0x184443684b70541 0x31dc33d84230fe2 0x17ac4ac8ae912ce)) (q (w 0x23dc04b887710ea 0x2564574896718ee 0xa8643b88750bd6 0x81425bc1410ea9) (w 0x28644e585d516da 0x7b40f8820302d2 0x17ac3e188690c22 0x19d4394867b0846)))) (q (q (q (w 0x1c425b467b8522 0xa84437867b11ef 0x320404b87f10522 0x21dc43a880d0546) (w 0x19ee1548c7e8543 0xa8c43b880d0542 0x17ac2b687368543 0x2a5413a82688e6f)) (q (w 0x2be439b807b03d2 0x32043e18869104a 0x17a433781a1034e 0x7a413547378bd6) (w 0x1cdc142812f1397 0x24c42f4898f0cde 0x12da39bc5eb1902 0x1bfc3928a29841a))) (q (q (w 0x21c427884d70db6 0x12b4296816f18b2 0x14ac293886d0fa6 0x259c4dd8c77084e) (w 0x67c0d4886f0e6e 0x209c43a85eb0542 0x25c15188770fe2 0x5a454a42a1901a)) (q (w 0x1cde0d081a702da 0x114c4878a1910dd 0x15e433f85d5072e 0x19e433a89f50e52) (w 0x8dc33b828d0406 0x26ec47b867b0bd6 0x17ac5ec85d912ce 0x21dc3e18869104a))))))) (q (q (q (q (q (q (w 0x19d643a8873046e 0x258408e89f50fe5 0x2f6443b85eb10e6 0x12b433d8950823b) (w 0x31dc293852b0a5a 0x21dc2f58bd9023a 0x21bc43a8873046e 0xa8433a819f0352)) (q (w 0x25c3f8880d0546 0xa860d489f2823b 0x2a543018bcb09ed 0x11ec4ea42a3846a) (w 0x3f402888650a2e 0x149e561826881fb 0x19de0f586758406 0x80c5b2467982de))) (q (q (w 0x13c4010887103de 0x12d426b84db09de 0xa8c1348c610db2 0x21bc33c81a70342) (w 0x5bc3e18869104a 0x19e60d486768547 0x19e44a182370545 0x258432e866f14f6)) (q (w 0x31ec33cc16f0bd2 0x8dc135467b8be6 0x12c42cb85768fe7 0x180236bc6d702aa) (w 0x1fcc0b686d701e6 0xa3450b81a70342 0x21cc11b81070542 0x25644b7866f0cf6)))) (q (q (q (w 0x209433c8ae90bd2 0x1fc440687c310d2 0x17cc081811d012e 0x2d920d3c86710ea) (w 0x13bc2788871044a 0x1f142a182ec8cf7 0x19ee278867b10e2 0x19ec438822116c9)) (q (w 0x180233dc4ef09e2 0x19da3f9c07b00ee 0x19bc135816f050a 0x21d42f985e90cba) (w 0x20340b788670206 0x19de04b87f1034e 0x21d42f982430bd1 0x219c33b8a1d046e))) (q (q (w 0x1e724a1c80d0206 0x2532077c0ef01fa 0x3ac15940fd854a 0x17fc30e85f90d06) (w 0x9dc138877901fa 0x3ac2ca83a8929b 0xacc2bb857b01e2 0x1a2436c86830962)) (q (w 0x3f436b8c610c3a 0x321c5d682770ef2 0x17243e188690a1a 0x8dc5848ae912de) (w 0x19bc61140eb8be6 0x25342f980ec81fb 0x2c24075886f01de 0x17243e18869104a))))) (q (q (q (q (w 0x8dc2f98ae90c12 0x165c30240eb90e6 0xa240f4812e81db 0x5b40b48c7b01d6) (w 0x17cc498898f1286 0x25c3f8880d10ea 0x69c4338103023a 0x20943f940eb8cee)) (q (w 0x320414840ef8f86 0x17a2097c65512b2 0x3bc0aa41a7870a 0x2e2443882070416) (w 0x4bc0f881eb0406 0x8d411787c310d2 0xace33c8a1c81df 0x88411282ed0f89))) (q (q (w 0x293a1d4c5431712 0xa8a2cbc6ff0e32 0x8dc32986650db6 0xa8c59985968547) (w 0x21cc43783a910e2 0x31dc2134597846e 0x167a213c87310da 0x28542e08605079a)) (q (w 0xa8c2cb87190416 0xea443884270cf6 0x3bc0cf81a10566 0x1f0c434886f0b32) (w 0x8dc439822f0b92 0xa444ce826881df 0x4bc0f881a70246 0x8dc50f41238352)))) (q (q (q (w 0x3be077812302de 0x6a409788f703e1 0x4be1ed84928247 0x48c0d0c16f18f5) (w 0x17c443883a910de 0x3be11b887301de 0x21c42cc8a291511 0x3212091c8730752)) (q (w 0x26ec5998aa10b22 0x163c05a8440834f 0x1c8c0d385e8816b 0x1c409241a7870a) (w 0x21cc0d081a68523 0x2d8c33641a1846e 0xcc436841a784d2 0x1e7443282a5152a))) (q (q (w 0x2094229848508e2 0x3062151c7c310d2 0x169416d87c50a02 0x17842a7854d0b46) (w 0xa8c413886b0bc6 0x5bc0b6816910da 0x179c2f88871034e 0xa14091886f0342)) (q (w 0x21cc43a80ef050e 0x1fc44068c89046e 0x21d4075811d012e 0x1d5403889a081df) (w 0x320409f81410ef2 0x203407787f110ea 0x1d5204bc0eb012e 0x85c64540eb8522)))))) (q (q (q (q (q (w 0x47612f85de81df 0x48e5d581c503f5 0x15020d0c0710ea9 0x182428c42858df6) (w 0x181a151c4af15d2 0x1be44b142a5865a 0xea638784aa8567 0x269c28b43cd9542)) (q (w 0x11061d08a38884f 0x221a249c6630475 0x3fa2cbc8cf08b2 0x7c2000c0010c56) (w 0xa6a07fc12d126a 0x2340ff459f83b6 0xae415e83ec8c0f 0x52405184928c57))) (q (q (w 0x194e170870a8927 0x2eda331c08d0401 0x1c43a2467780da 0x217c1c487628cf3) (w 0x19ee0748aa88713 0x224a2c2c07b0b09 0x6d42a346838bda 0x1a2603f812c8a8f)) (q (w 0x1bee0b2800d1855 0x1c2e3ef845b154d 0x24d6008800d0221 0xf141a7807b1761) (w 0x10e421d87e9074e 0x23ec4cf830f1242 0x3a422d8ae90bd2 0x231c2a188c0874f)))) (q (q (q (w 0x19ee22d867a9287 0x2b5457d843307d1 0x1f8a1f4c93111f6 0x10ce123800b0386) (w 0x2c0a4a6cbeb052d 0x147c0e149519152 0x1b1c2cf844f00ca 0x4242f082990bc6)) (q (w 0xe722cfc5cf08f6 0x1d5a1cec0650a3e 0x4424cec76708b2 0x3a444149a780b6) (w 0x320c3f449d58f56 0x1bec49a829e93e7 0x2bc457b8ad4926b 0x28664c787e8942f))) (q (q (w 0x287e00180050221 0x1eb249ac0d31269 0x9740694a2988ce 0x291652288c0949f) (w 0x34a52dc38108c5 0x89c60e4a8997ca 0x414080895e844f 0x4161c388188203)) (q (w 0xa62546c16f178d 0x14bc42e4a99847e 0x4144054aa790b6 0x1c0088690820b) (w 0x20fc4814aa9801a 0x1f02481c7d91146 0x8b41354ad9870e 0x289a581c29715e7))))) (q (q (q (q (w 0x6a41da4b338736 0x2d8e0b78bbe876b 0x22cc45e8c031181 0x2db60af880296cb) (w 0x233c3d780e713d5 0x17bc46449eb903a 0x57c1154bad8bea 0x1fc4054bb182b6)) (q (w 0x2f2e50386ac978f 0x1d125f5c0750ea9 0x83460cc74d01ce 0x8945c44c2b95fa) (w 0xa644cc811098b3 0x31be506881898bb 0x2afa1f4c40507d1 0x22945544c7b8a86))) (q (q (w 0x2f961108be49553 0x31fe3bb841710c1 0x2072640c6fb052d 0x1d32641c88701f6) (w 0x105c4674c8580e2 0x119c4314c878f1a 0x2a9c4314c898f36 0x323e2af83871917)) (q (w 0x32460958ab11731 0x10b2649c3951339 0xe441ab88e5079e 0x23ec4b084f108ea) (w 0x32560388444885b 0x6fa53fc15f14fd 0x163458c4c978a86 0x11222c6c44d08a2)))) (q (q (q (w 0x11ec5cd829905b2 0x3ec44442d98212 0x3ec3a64449903e 0x4b409480710eae) (w 0x27ae4f588c09737 0x15aa469c8d3118d 0x200a2b5c54f0442 0x774115405f80be)) (q (w 0x1e54074880e9933 0x1d8429787249937 0x2b4a64ec7670ebe 0x327e46288bd17f6) (w 0x2162583c221160d 0x1cd43cf4ca1870e 0x14bc5774ca3959e 0x329e0a7852a994b))) (q (q (w 0x220a4a2c94503d9 0x30e43b14a7794ee 0x2cd61ad8b349873 0xd825f3c19d17cd) (w 0x51412a41df83be 0xd8624a8ace84ab 0x2ba166c2cd0fa5 0x17bc49640af8162)) (q (w 0x12562f887248163 0x2aea320c1470c81 0x52439b4725893e 0x1f4e24f897a8e6f) (w 0xa12385c4910e15 0x52454a4285898a 0x19ee248867a925b 0xa6a4bdc4a115e1)))))))) (q (q (q (q (q (q (q (w 0x128431b4a959826 0xe9e24883a68c6f 0x4ba248c4991731 0x327c45a412f979a) (w 0xb5459e4499918e 0xefe1a483bf07ae 0x3202578c1db0df5 0x2cec5d94b3d81a6)) (q (w 0x2e660b1898b0bc2 0x22425d9c1d70385 0x25bc2874c138a5e 0x42414c450f933e) (w 0x1d9420587429903 0xf3623883cc993f 0x1fa2654cbc110a5 0x22243d887e980e2))) (q (q (w 0x1fa43d64cab8ece 0x12523f4c763110a 0x18ac4124cad8a5e 0x49e07481268c57) (w 0x32be40684031021 0x2a6e0dc8a9b163d 0x2054658cacf0f4d 0x226420188769967)) (q (w 0x135c01189d0996b 0x22d4106875c93a3 0x17042788c42996f 0xe4a65ccaa917ea) (w 0x2c340e84393871e 0xaa4073828e9977 0x1a4456c895e997b 0x80c5aa849495b3)))) (q (q (q (w 0x2f5c2018c3c96ab 0x100c4494cbf8f8a 0x303a660c8c710e2 0x32bc40e4127824e) (w 0x330e0b38a3c995f 0x2c3264ec3951939 0x1b82662c7d51076 0x2142663c33f1632)) (q (w 0x112a664c80b15ce 0x22c2fd4ccb88f6 0x333e170885e999b 0x33460a4814b0af5) (w 0x2cfc1f58ccf116d 0x334e53f8c96999f 0xb3c16b835d1505 0x37a16bc8f106e2))) (q (q (w 0x329a18ec319063a 0x12bc5ed4ca792d6 0x2cce1d28b3299ab 0x214266bc49f10dd) (w 0x1a66cc49b0942 0x128442b4cdb9732 0x337e250885899bb 0x21fa670c4a110b9)) (q (w 0x126c4444ce38936 0x339e24d887c99cb 0x218a3e0c4a10f81 0x126c3e44ce98942) (w 0x33b60cc809a99d7 0x21ca677c49b1105 0x127c4a74cf18e56 0x33d624f886c99e7))))) (q (q (q (q (w 0x2a8a67bc49f10e1 0x2212086c00b021a 0x338c3958aa38936 0x126c4404cf999de) (w 0x33f624d875699f7 0x33fe283803f0645 0x216a680c4a110bd 0x2d6c39c4d038942)) (q (w 0x2fcc257872b0e73 0x33aa5f9c8a91142 0x33f2682c00f0026 0x2a8267eccef041a) (w 0x1542387c15f0e1e 0x11c42f1870f0d8a 0x1072362c1031466 0xb344d98b5f18ee))) (q (q (w 0x107c062441d9376 0xfbc2234d078836 0x132c5c04d0986e2 0x132c345449d893a) (w 0xbbc541835f11fe 0xc7c5c0435f85ae 0x1a2e5af833f093a 0x1f025afc3b914a9)) (q (w 0x202a3e0c00f0026 0x127c3aa44a18942 0x2032685ccf7041a 0x243e0480d893e) (w 0xe5c24e84468f83 0x170c38c89f1130a 0x179c59d8ce90b26 0x1f04542841f07f6)))) (q (q (q (w 0x1084614827719ba 0x259c08189c50956 0x261666f8d011a06 0x40c13b813f1851) (w 0x3384596872a9853 0x12ac4c283fb07e2 0x337c4e28d010206 0x1cae68189670b6a)) (q (w 0x2a142f183f116ad 0x1cac67484ab0206 0x259c3e08cdd0206 0x2a141f886bc8e57) (w 0x1f0439584ab0d7b 0x1cae081896719ba 0x1f0616183371509 0x26160818d091862))) (q (q (w 0x22944588bf31159 0x40c1fd87c1113a 0x1cac4c28d090b6a 0x25d43e08d08913b) (w 0x1f063958103113a 0x1f0454e83ef121d 0xfbe08184ab0e56 0x1c8c092c9210249)) (q (w 0x1f062f385930b7e 0x1b43e0849f1439 0x23fc26889e709de 0x33cc08a83fb083a) (w 0x157c0928708883b 0x26b42768d0b09de 0xbf4036808d005a 0x12f42f389e7010e)))))) (q (q (q (q (q (w 0x21e66b8cf70a5e 0x21c67a849f19e1 0xfec679841d19ee 0x335c08a8a33138e) (w 0x1cac4de810307de 0x111c192844b01c2 0x49624f8096810f 0xfbc0928a55010d)) (q (w 0x21c1ea86a6810f 0x2d72043c3ef024a 0x336a20ec72b18ee 0xb427685010a06) (w 0x12f42db89e705fa 0x107404386c50e1e 0xfbc4d9810312d6 0x295409246a78e56))) (q (q (w 0xfbc48f86a719e6 0x17945c846a78e56 0xc7c18c89e106f2 0x1b1435383d50856) (w 0x2b1420e84bd010e 0xfbc51989b312d6 0x40c25581030e56 0xf5624f8bd8810f)) (q (w 0x19021f7c3410219 0x144c02984c302de 0x8c426a84db0baa 0x14b427b8515046e) (w 0x2a0c2578ad305ba 0x26342da8ce305ae 0x1c6c36d86e913e2 0x284c13b85c30e32)))) (q (q (q (w 0x12ac1fd8421083e 0x33644dd81030bce 0x2a8c4e0859319ce 0x33e220ec08719f6) (w 0x33bc2c98cd90e72 0x24f45518ce3095e 0x26ec081841d0b6a 0x10760438cfb1382)) (q (w 0x2f8416183391509 0x336467389bb0206 0x108624d880e8673 0x107408183390955) (w 0x284a19cc08719ca 0x10760818277027e 0x40c68382c105ad 0x4412486128937))) (q (q (w 0xba410782130d32 0x14cc0cf81fb060e 0x144c28c8ceb098a 0xde4192833b011a) (w 0xb7438388f106e2 0x13dc0b3816f02e2 0x1ba446a84d715c6 0x285427887190db6)) (q (w 0x338c257849b19de 0x12ac1fd841d0b6a 0x2a8c67389bb176a 0x40c19c8cd906c6) (w 0xba604389c119f6 0xf9a19dc0091a09 0x40c255841b083e 0x339c19c833b05d2))))) (q (q (q (q (w 0x16cc043c0871376 0x9dc09f8c2485d3 0x50468543398206 0x282467943e78206) (w 0x106e4b3891f0dc2 0x19bc37487010a2d 0xf9c3918719135a 0x14bc3818a150406)) (q (w 0x1a2c19c832519ee 0x21c2d8841b19ea 0x4544e38cd712ce 0x40c25583fb05d2) (w 0x89429482968937 0x26bc0e18933101a 0x80c66b8967135a 0x264296806d0436))) (q (q (w 0x27842b183790f22 0x247c062831f0632 0x259c2d8841b064a 0x21c4b5897505d2) (w 0x14a6081849b0956 0x184e67b8d0b1311 0x2346798c650249 0x259c0438613135a)) (q (w 0xde40a0833900da 0x1f5c16d85290632 0x16c448f8cf5059a 0x25d44b584ab07f6) (w 0x259c081849b010e 0x106a24dc2e9138e 0xba624d82e918ee 0xba404385b31375)))) (q (q (q (w 0xba661489c4810f 0x7bc20dc14115bd 0x14b42bf89b88937 0x263426b85d302de) (w 0x170438c871b0db6 0x114c2f38acb09de 0x14a66748cdd010e 0x14a467087fd0095)) (q (w 0x164c2da8cdf095e 0x11c467484530bce 0x271408180871a06 0x126a294c2e91a02) (w 0x14b42e987310cba 0x179c2b485630406 0x126e04384530206 0x5bc24d84ef12d9))) (q (q (w 0x2444250449b8bce 0x19bc1338c23045a 0x28d427785c10e46 0x164c2f3849b1372) (w 0x21c081847119d2 0x5bc20d81f08937 0x308c250441b8206 0x67c20d89b90372)) (q (w 0x26342e9852d0a4a 0x1c8c38d865d0cde 0x126c67084f10b82 0x164c25d85b519be) (w 0x33a468084530bce 0x21c174852908e2 0x23a174c9c50206 0x23b220dc1411336))))))) (q (q (q (q (q (q (w 0x126e0818277027e 0x9dc250c13f0f01 0x126e24d80868a53 0x107c456884905b5) (w 0x106c5fe8cfe8c27 0x1a5c0668141011e 0x10fc1a083f90056 0xb6c177837106f2)) (q (w 0x184c2da8a01115a 0x21c236846f0936 0x33613682e90206 0x184e04384a90205) (w 0x106c4f682b51789 0x106e043810308e2 0x2e0428285b5027e 0xde40158471153a))) (q (q (w 0x184c177843f07f2 0x30c416d8a670682 0x40c043846d08de 0x12a320c2e91402) (w 0x22b44508cb91446 0x58445288b11152 0xada345c16302ba 0xc8a353c2130332)) (q (w 0x1a9e10986a70d62 0x33fa362cb49056d 0x40c0a0808f0d4e 0x114c238868b05b6) (w 0x40c236846f0bce 0x28041bc802b010e 0xc8a353c3710682 0x29ac06e81570a0e)))) (q (q (q (w 0xfe401586a707f2 0xdc421f834106f2 0x1a2c23682db05de 0x11c406684bb1636) (w 0x280432085e708a6 0x11bc30982e90b6a 0xae2d980870206 0x40c239849f0f39)) (q (w 0xce2066c02b010e 0x8b408f40dd8056 0x494277829f09da 0x145c0cf80dd0b82) (w 0x1cbc33786e911ca 0x14bc2e987310e52 0x2c9c192844319ee 0x2a741b884bd19ae))) (q (q (w 0x271c2db83d505e2 0x11c408a84530bce 0x11bc4d982db12ce 0x26fc081808708da) (w 0x7d404740dd8056 0x98c4ab8370823f 0x27c45608577064a 0x174c39486db0dd2)) (q (w 0x49629784af0bce 0x125214fc22d04cd 0x270c36d86ff07ce 0x33cc66689ad02de) (w 0xb6c4b382dd05e6 0x21c236846f1366 0x33dc67a89bf0206 0x272440642e98056))))) (q (q (q (q (w 0x114c2f382e908ee 0x40c238802b022a 0xbce06e80cd010e 0x4fc046828111c1) (w 0x163c14d8941047e 0x174c23b8591101a 0x33408a84530bce 0x2af406e85b10d52)) (q (w 0xd04221843f0a0a 0x11c4565831b06e2 0x11b423789b305b6 0x259c08189bf010e) (w 0xa7c2c743398056 0x19bc47285c10b22 0x3742f387310e5e 0xa7e01589c70936))) (q (q (w 0x8fc1eac2210df5 0xaa440682990536 0x11c401581151366 0x37406680870206) (w 0x23640d4880c87cf 0x86c00389ad047e 0x33d409f841b0442 0xd0455e806d19ae)) (q (w 0x175c2c8858f045a 0xce4296856707ce 0x45422985050886 0x10fc2f384ef053e) (w 0x11c4565831b06e2 0x11b423789b305b6 0xac4b38103137e 0x3742d886a9010e)))) (q (q (q (w 0x110c2dc880c8673 0xeec14f82f308ee 0x33422985e705d2 0x16c467a84f10d52) (w 0x33dc29789c701ba 0xac08a8cd70672 0xba6043810308e2 0x67c04688d91359)) (q (w 0x163c14d822d1282 0x174c23b8591101a 0x110c1a0806d053e 0xba41b88379087e) (w 0xce467b84f10a5e 0x114c2f38cd70d52 0x26fc0438471022a 0x271c066810312ce))) (q (q (w 0xac06e85b119ea 0x236c08f852a819b 0x247410d808e822b 0x26408a858708a2) (w 0xc6c5048bc10ad2 0x11b423782db153a 0x21c06e80cd067e 0xac4d98967137e)) (q (w 0x29d4476411f8206 0x33cc4e48097027e 0x114436d891d0e32 0x13c4256858709aa) (w 0xb7408f8cf71636 0x33419f8a9d1412 0x271c24d85b119ea 0x259c043847108de)))))) (q (q (q (q (q (w 0xae06e81030056 0xd7c48b835b0e81 0x339c66c89bb010e 0x23d461140cd8056) (w 0xb5c177896281bb 0x33640438103019a 0x26ec2da833b19ce 0x49454f40cd8056)) (q (w 0x114c2f385930096 0x13c40158cd9010e 0x258c2408b84823f 0x21c081811f19ca) (w 0xcec6738cd91376 0x334677802b19f6 0x16d46718aa31382 0x14aa066c02b1376))) (q (q (w 0x2a2c0cf842117fe 0x80c383816f03d6 0x17042778569146a 0x1cbc32e866f11ca) (w 0x14b42c985d30e62 0x258c591847f19ca 0x338c04384530bce 0x29b4542841d0b6a)) (q (w 0x26ec19d8ce70976 0x47e015810319b2 0x40c04381390919 0x26432741258056) (w 0x4945c48a4b03ea 0x47c16882ef06f2 0x33640818a6d150a 0x12ec551833b19ce)))) (q (q (q (w 0x1e7a08fc02b1376 0x8dc14982a901f6 0x184449c89c2853f 0x10840dc870702de) (w 0x14b4292819f053e 0x1b6c4c6867f0ba6 0x1c6438d865d0c1e 0x11fc20e85c10e46)) (q (w 0x339458c85931502 0x114c08185e712c6 0xcec6738cd9010e 0xa7e0158cef09e2) (w 0x9940cf8a0d0841 0xac0b786111516 0x2ffa174c66f0cba 0x308c21082f38372))) (q (q (w 0x1c8c33782e90e0e 0xac55185e70b82 0x21c081848509e2 0x7bc0a08cfc8673) (w 0x2a2c19dc66b0846 0xd7e015810302de 0x33fc362851f0bbd 0xce42c8813f16aa)) (q (w 0x2240468371024a 0xde4036835f0e0e 0x33bc3848cd905de 0x47c14f841f083a) (w 0x40c55184bb019a 0x26ec2da8ce31382 0x107421080fd0056 0x3f601589c11546))))) (q (q (q (q (w 0x135c2b8833b04c9 0x40c0b782e90dc6 0xbcc38342e98056 0x121419c80fd05d2) (w 0xde420e806d024a 0x40c14f82ef06e2 0x12ec5518cd9010e 0x33408f8cef09e2)) (q (w 0x27044dd85b519c6 0xac4dd85b30056 0x21e2978cc48057 0xfa066c29919a5) (w 0xfe2b48323032a 0x36406d80bf0e29 0x3f60db869c817f 0x2322081c02b11e5))) (q (q (w 0x220208fc5f10bd6 0x17b4463412594ee 0x1cc3ab41958bd6 0x33240158ae713be) (w 0x3ec21c429f8056 0x1cd455882e98056 0xce61c388c885e7 0x1b7a19dc02b0e39)) (q (w 0xd7e01580f10552 0x19621f3c3871021 0x9a220dc02b02de 0x233a20ec27502d6) (w 0x304c449411f823e 0x11be1968ac08843 0xac43c8b5311f5 0x11fe10e81fe88ef)))) (q (q (q (w 0x2df20d3c02b034d 0x256c149448d859e 0x21842f8885c8937 0x23042f888bc893f) (w 0x221c2f888828a0b 0x214c2f988608ae3 0x30f42f98bd68b0f 0x184611282210bcf)) (q (w 0x6a452285f31121 0x184e0158283008a 0x190644385f310f1 0xac17480fb170d) (w 0x22e42f888b48c9f 0x1a2e2f88bd28cb3 0x4a208fc195023d 0x1a9e01587af01d2))) (q (q (w 0x2a42362cb2f0f35 0x5bc3ae46db84da 0x8fc0d880d28dbf 0x212374c29b0532) (w 0xac648408582f2 0x1c0e10b8c548e03 0x2062285c1910a15 0x14521f3c80b07ce)) (q (w 0x1c1e431885b154e 0x1a22384c4211131 0x4cc14047158056 0x1c760db814e8e37) (w 0x22d2391c2031895 0x1a0c44c472b82de 0xac4b04683975a 0xac4b986888e5f))))))))) (q (q (q (q (q (q (q (q (w 0x1cc620689028d13 0x1ce6401805f1641 0x266c10d8b291325 0xf5611283d48f23) (w 0x21823cfc5430afd 0xac47547c196f2 0x4a601581288faf 0x129a096c02b0259)) (q (w 0xac09544a78056 0x10ee015843a8257 0x10da21cc02b0871 0xac1f544378056) (w 0xfb601583ec87d7 0xdb221ec02b0879 0xac4ef436d8056 0x203601589da8ffb))) (q (q (w 0x23ea44ec02b1575 0xac48548b18056 0x23ae0158ace91ab 0x2c2a476c02b1609) (w 0xac47c48f38056 0x17a601585e891eb 0x24c247cc02b15d1 0xac39d48fb8056)) (q (w 0x1ef601587bc8e77 0x2b52485c02b1611 0xac022490f8056 0x4660158118808b) (w 0x2d12483c02b120d 0xac23a49118056 0x247e0158aee88eb 0x2bb2498c02b1275)))) (q (q (q (w 0xac57c49338056 0x24f60158c489277 0x1762150c02b0541 0xac15145d98056) (w 0x255e0158a108547 0x31a4b0c02b130d 0xac1f440c78056 0x10b6015842c87d3)) (q (w 0x16824a2c02b1289 0xac65245a18056 0x3fe01580fe92cf 0x2e6a4b9c02b1945) (w 0xac65949858056 0x26260158b00930f 0x285a484c02b1211 0xac57549ad8056))) (q (q (w 0x18ae015862a9367 0x333a287c02b0a1d 0xac09349b98056 0x26ee0158ae6824f) (w 0x23ea015c02b1961 0x5bc40649bd9432 0x1eb24e0c071137f 0x2bec1f549c58272)) (q (w 0x25c64b88ba6938f 0xfb21afc46106bd 0xb841f649db92f2 0xbc013832293bf) (w 0x205c4f98794804f 0x5f2017c80f1016 0x2440ff402d805a 0x18c44cf843893e3))))) (q (q (q (q (w 0x7ec3c981fc93e7 0x21441d086c48f27 0x3102362c84f10c6 0x21b2508c1290e6a) (w 0x263c09649bf937e 0x2d0a509c1ed0cb6 0x1cc0964a1582be 0x17342e58c06942f)) (q (w 0x1736038812c8b97 0x225250cc1b103c1 0x105434a4a23870e 0x1c45094415881e) (w 0xdce1b9885e94d7 0x29b61e380a5144d 0x289a0f5c18103d5 0x22521e8c3d1013a))) (q (q (w 0x2740944a27872a 0x9f44a8409d81b2 0x24842f44a7584fe 0x9a2540c12b14ef) (w 0x1cdc0f74a9f8e6e 0x2a9e08187289547 0x4b255dc06d1501 0x242a560c6b71242)) (q (w 0x83446b4ac58352 0x2b3e2f988ca91af 0x2b56331808b02a1 0x2302573c42b0d95) (w 0x2ac421e4ae9895e 0xd1e1ad834695d7 0xc8a576cb9707d9 0x13ae0be802909d6)))) (q (q (q (w 0x36006800711f9 0xddc04d805903bd 0xd2c60081c280b3 0x2f4202ec1d700ba) (w 0x23f60e081c50116 0x2b1e5008ac711e1 0x1f7a577cb4b1685 0x1123efc0e915d6)) (q (w 0xc6c4784aeb8402 0x70c032810c95f3 0x5bc11b8478821b 0x2c062408b3a88f3) (w 0x20f24b8c23712e1 0x281c4b14b059226 0xaca584c4ab0bb6 0x4c00a42b388e2))) (q (q (w 0x4340e04015801e 0x706070890e821b 0x203a585c19f1495 0x2ca24b9c9731422) (w 0x65c2834a118422 0x2c9e2058ba68a0f 0x17a2596cafb07d9 0x2a9c2ea4b3b8cde)) (q (w 0x27964f288f8954f 0x1d125a2c07f0255 0xdac1f64b53942e 0x4a21b5c43d0256) (w 0x29fc43b443d81d2 0x2d562f885eb10e2 0x2d5e0dc821b163d 0x129a549ca930e75)))))) (q (q (q (q (q (w 0x31540224b5d88b2 0x6c41078b1e96f3 0x2e16377873a96fb 0x2a9e29785ed154d) (w 0x7b40e182031641 0xa64211819f00c2 0x4b41168635052e 0x21d43bc8277113a)) (q (w 0x7ea5c3c7f1012e 0x243a016c1fd005a 0x4dc3ce8b9181d2 0x2e6e071890e972f) (w 0x9ac1168a6912ad 0x1fcc0aa82071676 0x21a413782731736 0x1e740b788250f86))) (q (q (w 0x2cee09d8779026e 0x108c15b87230535 0x69c13480e10cd6 0x25c2fa81a11676) (w 0x1fc2391c7f102de 0x1c8e391886711ee 0x50443385f50ff9 0x1c8c4df48f78e46)) (q (w 0x1fc447b8755041a 0x67c509472389a2 0x83415b8bb11686 0x1fc42ab87550342) (w 0x1c8c43680970b62 0x1fc5e0884e8e47 0x67c12e8a1316da 0x1f140e0829b0532)))) (q (q (q (w 0x80c111821f0132 0x219c2fa8557056e 0x302408740998282 0x243c187840f00f6) (w 0x26443b89b30ffa 0x17d43ce8b9710ca 0x4ec43381370ef2 0x21a404b87230282)) (q (w 0x2663f888250f86 0x253a087c0b7048d 0x17d45c8440f85fa 0x50409b88670f3a) (w 0x16c40cf8aee8beb 0x25c04c89bf1426 0x1fc43aa820d0342 0x1de659c8aee8e47))) (q (q (w 0x219a2fac5f50e45 0x4ec3aa8395027e 0x219c4d584a68f87 0x178c0a08453174a) (w 0x4b40368bc10e3e 0x263c367829b12ca 0x69c427866d01c2 0x1f0c391868904d2)) (q (w 0x155c2d8886d02de 0x25c04c826d0fe2 0x103a391c5f510ca 0xcfc51785b716de) (w 0x1fc42783ef021a 0x1ff43f8809700da 0x219443a89ed0be2 0x2643918aef0bea))))) (q (q (q (q (w 0x1de44cb43ef812e 0x26439183ef04fa 0x17a21f7c0970b92 0x9f463e440f870a) (w 0x2e8c46b84b68beb 0x1f0c04c826d11aa 0x16c42f4865d10e6 0x21dc2f687f110da)) (q (w 0x2bbc0cf87cd07de 0x1fc40b7886d0b62 0x9b420780970132 0xfbc43b85ed0132) (w 0x4a4598826a8133 0x23ec4a9898f012e 0x17c443a43ef8e5e 0x7e21f7c3ef081f))) (q (q (w 0x1d5402d894f0cc6 0x7ec10c861b0fc6 0x25c04c81b9124a 0x243a0fcc3ef02ce) (w 0x23b21f7c0e1081e 0xadc43a826d0be2 0x8b443586e90426 0x25c04c83ef0532)) (q (w 0x200c12e80ac896f 0x2192391c1b10cc7 0x114c1cb8431089e 0xc9443a804b1472) (w 0x1c8c43b852f0a2e 0x1cbc39486ef13ea 0x21cc20781030e76 0xa6c116819f096e)))) (q (q (q (w 0x2642ab83ef0532 0x2660fc886f012e 0x7e63e28c711839 0x292a1f7cacd0bbd) (w 0x47459b440f8372 0x12bc5c285148863 0x113e437887310da 0x12de5d189e91211)) (q (w 0x12dc3e1c66712c5 0x21ac0fc825f0bc2 0x9b4413879114fe 0x14b4227821b056e) (w 0xadc58f819f0862 0x21c420788270436 0x31e2207c0970132 0x21ac41381f90f86))) (q (q (w 0x219c2db821b056e 0x26443885f316aa 0x62459241f9881e 0x7e60fc8874881f) (w 0x113e04c821b10e1 0x1c6225bc1031219 0x6e401647918206 0x21960ad815f178a)) (q (w 0x17ac2b484ef096d 0x31d247bc21b10ee 0x2b0c47b490d8436 0x7e404c88710436) (w 0x164c43a48f790ea 0x21cc0fc887711ee 0x209c2278b1e83f3 0x25c0fc84bd0372))))))) (q (q (q (q (q (q (w 0x23de26e856283f3 0x2644388aff0979 0x9dc47a49658d5a 0x26447b8870937f) (w 0x248407548f78d5a 0x21d45ec85770e22 0xadc070822d0452 0x1474577829b052e)) (q (w 0x1fc4439809910e2 0x259425e84ad03f2 0x21b2388c8f7012e 0x38407548f7945a) (w 0x7b403a84fe92cb 0x2e240cf84ff8406 0x1c4404c88711496 0x21d2516c1f90fe2))) (q (q (w 0x13bc15b826d18c6 0x13fc561c569145f 0x17a432e81030e32 0x28b404c8871033e) (w 0x7e43f885e90cba 0x15845174aff909e 0x7bc4b088f6945f 0x2faa47bc36d05ba)) (q (w 0x15a410188f70912 0x14ac2928325145e 0x19743518a2d15fe 0x40c2f488fb0e32) (w 0x213c388809910e2 0x3aa47bc1f90fe2 0x8e443a8a39014a 0x7bc0b4816d0356)))) (q (q (q (w 0x1d543e280750492 0x884114822509fe 0x21c441288690406 0x248432e88730132) (w 0x1fc439789f50bd2 0x21c443b8ac303f2 0x40c38c886f0132 0xa02075c84f11ee)) (q (w 0x264c577819b1706 0x21a653f8569056e 0x25960cf89650535 0x3ac434822909fe) (w 0x197404c8871012e 0x213c47b85e91242 0x31b2075c1f90fe2 0x298c27fc29b0fc6))) (q (q (w 0x25c5c083771412 0x158c0ee80eb03f2 0x143404c88710ad2 0x13b42f28378909f) (w 0x2e6402e84fe91ef 0x16dc47b82f105fa 0x1c4441382250f8a 0x153404b856903ba)) (q (w 0x213c04c88710ac6 0xdda02ec0eb0a1a 0x253c3f1851f022a 0x236c2db88f705fa) (w 0x25c02e886f0912 0x15a42b180eb0e22 0x12da02ec09910e2 0x9b443a84ef17b2))))) (q (q (q (q (w 0x21a202ec05d056e 0x25c2b3805d0a86 0x1760fc809910e2 0x4b2075c5a70bbd) (w 0x8a42f489210342 0x21c40fc87f100ba 0x150c396405d8132 0x45608e8b4b1442)) (q (w 0x6845c38b0b14d5 0xadc0a082030eaa 0x7e43f8813f022a 0x17cc4338a7f0e22) (w 0x25c62b887710ea 0xbf602e809910e2 0xadc005806116ed 0x2d0c2a182250386))) (q (q (w 0x29fc17e8b370f8a 0x7e402e8c5710ee 0x17604c8871012e 0x2644388b150f89) (w 0x2645f2887083f3 0x2e3c25c83bc85fb 0x178403085430386 0x169414b82990bbe)) (q (w 0x209c17e81f9047e 0x25c02e809910e2 0xbf61968a9283f3 0x9941168a690835) (w 0x7c21dec16f12a6 0xef432b863312ca 0x1c42d8886d02de 0x4ec50887550fe2)))) (q (q (q (w 0x315c02e88270bea 0x26443881f910ee 0x1fc21dec26d012e 0x219227fc56d0b32) (w 0x3840d384ff0b62 0x9b41de82811442 0x21c40fc805d056e 0xef635880970132)) (q (w 0x287427fc16f12ad 0x1f1411f8297033e 0x1742b685998442 0x21c40fc887718ae) (w 0x65c10180970132 0x86c02245f5877a 0x21c41de85f50e23 0x8942cc43bd8132))) (q (q (w 0x21dc62b805d0ada 0x25c04c887103f2 0x17622787f10406 0xef404c856910e1) (w 0x9f44cd405d80ba 0x1ab450f80cc812f 0xb3c57c4099935e 0x16d41f982d6819b)) (q (w 0xcce1a7833283f3 0xef61fe84010d29 0xff62d884bd09d9 0x16da227c453180d) (w 0x12a419145998b4a 0xb8437e432392c6 0x1cb635e8a708beb 0x1f4a3f8c593123d)))))) (q (q (q (q (q (w 0x47c205847113aa 0x4e41778871118e 0x213e16e813f0f0e 0x21044278963023d) (w 0x1c1416d484f914a 0x210407089d5066e 0xfcc4384337914a 0xfec18c83370fa6)) (q (w 0xde416e884f0956 0x1d84039885d06ee 0xcde03681410272 0x1c161a783310731) (w 0x11c444189d50875 0x146c2c7484f88a6 0x213c2c885dd0e26 0xdc426983250b8a))) (q (q (w 0x23944a9885d04d2 0xb74170822d133e 0x26d444e86310c66 0x102c13b8bb7072e) (w 0x16c443888b51566 0x231c3c388410b66 0x178c0ea844e8bbb 0x14541a7852d050a)) (q (w 0x6e445e84af0a32 0x3840b8816f0ffe 0xa64134841d033e 0x18b43048953052e) (w 0x8dc31886331032 0x2274096822d0462 0x228c3ec883f04ee 0x65446387870f56)))) (q (q (q (w 0x1d8408f85dd118a 0xcdc09c813f0282 0x147c6118c6e832b 0x3842a882771342) (w 0x178c225870f06ba 0x11c44a984470956 0x4b444183970c66 0x16d443881271566)) (q (w 0x17744628195116a 0x1e1c09c87ab066e 0x224c08f88c7027e 0x112c3638298832b) (w 0x69a0eac4710bc2 0x4f45b4433782de 0xf1c08d413d8a96 0x2ec415b40c18182))) (q (q (w 0xaac15685fe889f 0xdc0b880248a97 0x17764f180ac804b 0x2062363cb850a31) (w 0xb62387c88301f6 0x4cc3be42d9865e 0x225c14c822d11e6 0x10ea197c9a90382)) (q (w 0x2e8419787530676 0xd2c1ae85e31132 0xc940708063166a 0x24a428b432f90f2) (w 0x2e84210873b0dde 0xd742f18a831132 0x22341a582cf06b6 0xcbc44885b1064a))))) (q (q (q (q (w 0xcec032829a8677 0x160414c432f865e 0x2e843848a928677 0x75c0ed89470ace) (w 0x17a21a5c891033e 0x2e843fa816f0486 0xa6c22185e116fa 0x20bc11685810696)) (q (w 0xcbc2d8888f064a 0x1fd41368336865f 0xa5c07081b10c8a 0x16c4447832f0532) (w 0xffc2038c6a865f 0x177c2c884750b82 0x1bbc28b87090a62 0x2374081873b0e32))) (q (q (w 0x76c2b388931356 0x20b40e4819f03ae 0x219c44b888b0f96 0x22442d8888f0b66) (w 0xd2e073890e866f 0x4cc11087a11356 0x9b413b877d056e 0x24643844531912e)) (q (w 0x224c46e84950b82 0x1ffe2d8888f112e 0x1fe43fa81a909fd 0x14c410181dd0ffe) (w 0x223c08187190dfe 0x9a227fc8910b62 0x13fc01687f502de 0xcdc0ac85e90cde)))) (q (q (q (w 0x223c4088531064a 0x2f944d544ff8b62 0xcbc27f87f99742 0x7ec0b3826a865f) (w 0x17a4150866f008a 0x29fc4d544ff846e 0x13fc44847ff9742 0x57c5a188110ffe)) (q (w 0xada27fc32f112a 0x57c15487a10e36 0x14b459b484f82b2 0x7ec3fa81a90a2e) (w 0x19bc3778a8b02ce 0x226429885e90e76 0x2d0c40884ff109e 0x224444a832502be))) (q (q (w 0x238227fc32f0ffe 0x159427785c104da 0x1c6437785170842 0x225c44881030e76) (w 0x256447c4421833e 0x204411b884f051a 0x22642c984211432 0x76c0ec85ab128e)) (q (w 0x1ffc27f819f00ca 0x2254192815f112e 0x8dc4764065865e 0x7665a188110a62) (w 0x1940eb87ff112a 0x2852032c15f065e 0x884384428d8ada 0x23e42ef8609173e)))))))) (q (q (q (q (q (q (q (w 0x20440af87ff0b56 0x15b40ee81d7051a 0xdec429432f9122 0x1b426d865305ba) (w 0x1cec4b0816f120a 0x16cc3fc888f10ce 0x19419788950b62 0x15b40ec432f8406)) (q (w 0x88444941d982be 0x223c4938511092a 0x76444a85b1112e 0x80c39d860b0846) (w 0x22443fa832f03ae 0x308a0ecc20f0ff2 0x19bc197c2b704da 0x15b40ec87ff0bd2))) (q (q (w 0x144648a885289ff 0x159627f828d1021 0x40400b8add174d 0x117411682390532) (w 0xcc42878a390ea6 0x20b443c83a10656 0x22642c9888b0f96 0x70414c410192de)) (q (w 0x4045b7824708bb 0x22442da88670842 0x2cdc44c859311f2 0x23ec57d88970ada) (w 0x12bc38485148203 0x1824080888f0ace 0x76c0d88b3711f2 0x1ffc2b2819f0366)))) (q (q (q (w 0x57c2b684ff1022 0x4060ec80651122 0x28ec468813b0ef9 0x6ce3fa816f12ae) (w 0x1c5c3f7841d02a9 0xd3c2d089590cde 0xcdc29888f90bd2 0x67c0d981b11022)) (q (w 0x222c3e5882d0392 0x16cc43388970ff2 0x22542d888dd111e 0x14444e141b38202) (w 0x5bc39d8905151a 0x6cc01681c98fea 0x1fe40ec806502b2 0x223c2d98867112e))) (q (q (w 0x40444a85b111ba 0x204429884b68367 0xb44a381b10b22 0x23740d988990392) (w 0x1fe40ec806502b2 0x223c2d98867112e 0x19608088950b62 0xa5c11686db04c9)) (q (w 0x204429882688367 0x5bc2f4866f0366 0x159c0ed802d0fea 0x1fe444780651126) (w 0x56408088950b62 0xbdc276406583b2 0x1d0c13b87648203 0x23ac4ad8cbc8367))))) (q (q (q (q (w 0xf20ecc2370393 0xec45c7403d830e 0x4c08583bb0676 0x177c28e8296830f) (w 0x16c42be85890d52 0xafc289883a85ef 0x8344b043378576 0xf141d6434f80e2)) (q (w 0x232a210c3eb07da 0x1c44a244b78bd6 0x143e1f78b3689ff 0x2032288c0b3134d) (w 0x276c5db453180e2 0x15f610880d28acb 0x223a2c4c5431609 0x2ef45d345ab939e))) (q (q (w 0x194e39789771162 0x1d7236dcb3f0ead 0x17cc3eb471794d6 0x184c2f988108faf) (w 0x28044114613948a 0x63c51086fa8feb 0x13b428e83fc8fff 0x2afc0bb85030f66)) (q (w 0x213e27185688f67 0xa6c52e81211529 0xd7438f4865852e 0xa641bb8b350bc6) (w 0x200c0ff8adb04ba 0xdea434cb7d0372 0x1ff2436c2c10586 0x17c45eb48d180e2)))) (q (q (q (w 0x17ac3f348dd9552 0x327c0d0491997ae 0x12dc46641a180e2 0x1d642f98764896f) (w 0x13fe07384fe92cb 0x21824d0cc530bc1 0x85c60e49a78bd6 0x1c7c50a85509353)) (q (w 0x273e20184a68e3f 0x26224edc4cd15e1 0x17bc5ae49898bde 0x28466188aca9413) (w 0xc0a50ccc311505 0x59400643039402 0x5960a381ae801b 0x61a0d7c4c3081d))) (q (q (w 0x57c08a41878b66 0x103e2f68966822b 0x29b2261c5ef1365 0xaf45994967857a) (w 0x28b62678b089367 0x1c8a517c5f31939 0x17c42d047238372 0x1fc62f587f08b43)) (q (w 0x2d920c3c241030d 0x57c3bc42418a0a 0xe9e2f983a68ef3 0x1e13f827d000d) (w 0x159213fc33b0b1d 0x315219dc2e100e6 0xb1c2c74a39811a 0x13c451d4a63971e)))))) (q (q (q (q (q (w 0x178417b80b494d3 0x100c3eb40b58532 0x2a0e4f6864494db 0x2a2e28b86eb03e1) (w 0x20720cac68b0329 0x2bf42f887af01ce 0x1d942f887608d17 0x1ec409388769527)) (q (w 0x2222093c8cf0f1a 0x1d9243bc8870bd6 0x207a55fc7670bd6 0x4aa40fc81d0bd6) (w 0x265459e460d8c1a 0x1ebc2f887aa9587 0x20642f8881c9597 0x2b7652e80d295b7))) (q (q (w 0x10e621c8ab10255 0x2ac63be88f3112d 0x10606f813b0081 0x37e42880fb1015) (w 0x24c64988c9b0255 0x214c448870905f9 0x124a341c68310f2 0x9ac1348af18496)) (q (w 0x2bfe22c886295f3 0x1d62582c07f10b9 0x2bfc4284b09942e 0x15f610b857c90a3) (w 0x27f256acad50401 0x2abc2284aff811a 0xb744e34aaf889a 0xf6c22f49c78cda)))) (q (q (q (w 0x296e52d84a688bf 0x246e177891b14cd 0x17248ac91507d9 0x177a585c3a10b6a) (w 0xa5a592c5b30b5a 0x326a288c29b0a22 0x6545404b33985e 0x27ce4f98128966b)) (q (w 0xcba59dc195121d 0x26da197c63312a6 0xa6a4dbc96f14a6 0x8344634a53943e) (w 0x2d560a0822a967b 0x1eac3d784750f4d 0xbac31f861e96bb 0xf24127803b0186))) (q (q (w 0x29c31280d901b6 0x102c0968ab30c66 0x7431280da849f 0x2274096824f0c66) (w 0x1352127c2770816 0x5c426d463f93a2 0x1abc08c42e785ce 0x1da2357c3a1167e)) (q (w 0xb0c29549d184ee 0x23b2163c1b9058e 0x2d62598c90f1662 0x2e9a1f9ca8507e6) (w 0xcf64be8665067a 0x19960c5818109ad 0x20522f7c5ef123d 0x249a4bec817095e))))) (q (q (q (q (w 0xc1c5714b598352 0x2da618983d096cb 0xec25bbc4bb0a55 0x1bbc0674b839282) (w 0x127624e8376819f 0x1d5c3b284410ecd 0x233465688be8883 0x1d825c2c8b71196)) (q (w 0xfa43ac4b8780e2 0x2e3e3aa87570e86 0x21e444a8c9510cd 0x2cfc44348678eb2) (w 0x1fc243ac8751196 0x2bec5d34b9188b2 0x2e6e2f988c0972f 0x22e001808b01f9))) (q (q (w 0x1fc207ec0510925 0x4ec52445598ab2 0x3182524c9d10aae 0x1e3c3d18795054e) (w 0x129446a87ae854f 0x29263d087af1492 0x13ec27c824d0dad 0x164c2f885c11806)) (q (w 0xa0c157424d8a7a 0x1a141268253054e 0x14f429d86950d1a 0x1cbc49987f113ea) (w 0x17c43cb878f0f46 0x1c64126c593081e 0x17c420684130206 0xa9e52487a10f5e)))) (q (q (q (w 0xa9c081855907c1 0x1ebc2c985f11492 0xe6c2da879c854f 0x181436c84b11222) (w 0x1fc4129853d09f2 0x1e5c3c787a31266 0x62c2c9840f0be2 0x11d42f885c30b7e)) (q (w 0x155c5ae87910b26 0x62e3d785930be2 0x934208813f0ed1 0x62c0818719061e) (w 0x62e15387af0be2 0x62a126c13f054d 0x274446a83fb169a 0x62e15387af049a))) (q (q (w 0x17c42f4866f0839 0x249c3f98464849b 0x12ca153c1a9127e 0x55431e87f30836) (w 0xa9c103820b0bfe 0x3172153c1a918a2 0xe844b842af8e7e 0x107c2a68b22861f)) (q (w 0x86433443e1950a 0x2f3404b814c881f 0x6c42888638883b 0x266a232c42f0266) (w 0x15a4232841d0336 0xa645d081c088cb 0x66c2328281140a 0x11962e485691336))))))) (q (q (q (w 0x225a259c167034d 0x1e4a29dc77d1476 0x1bc29f453d9682 0x22c22acc12d0252) (w 0x9dc344463998be 0x2fc1e480d88d0b 0x6e460a8a9a8793 0x5e455d82008d13)) (q (w 0xdca0bcc8cd0bda 0x18c0dd86bb0c6e 0x3840bc815300b6 0x2a6c3f1829b0ca2) (w 0x6e446288cd0bda 0x1ff20bcc6890d5a 0x9b444e4373959e 0x225456788ec8d77))) (q (q (w 0x227403887630282 0x1cfe13b88ca8daf 0x1e4611688010dae 0xdca3cec4031311) (w 0x225409d876300e2 0x20043c88789027e 0x254c39f82668f23 0x2b5a4b8c1290c66)) (q (w 0x29aa4e8c12904ee 0x5043b18a49841a 0x2b3c44a8297033e 0x200446287910ffa) (w 0x1537 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026922431410020487),(6,8412526041763293757582),(8,1026919682631073939),(10,107212048482320),(18,127243242858984623757705223),(19,1044953874295808135),(21,1288155947734974523),(22,1035924683063902376),(23,579421832443623279609919258638),(24,96768768532615),(30,9740205157030922625030),(31,596757224602989713222991478918),(32,534850550051423518200377278598),(34,1425454),(37,114852565094406983399596124),(42,126033247002113479417102347),(44,71636492556932600411832456),(46,1753174),(47,1139544862251368625),(50,128657894252640),(52,16616688715103144019930474951534026758),(64,1582191371073917348503010435743750),(65,113812943519879),(66,1040428282691068039),(67,579393721486876025016562384936),(69,1035941726299480203),(75,132503299285145),(76,2821373700993063604632661888174607830938255504),(78,10552798666439797186579),(84,15532527832722422530067),(86,9335142504363957059756),(87,12550594707),(88,14020088509751603503133),(90,1139544862452310194),(95,3122240455364267479428002563906189049081307153),(96,85836869512945915763302412),(98,76473450457222096153542850),(99,576493741612023834),(102,1053970420540760265),(103,1052357241145241328294950420550),(104,14362542231),(105,1026919683100868776),(110,207265659838520),(111,981897980947316763),(117,139104060350645),(118,1012671526458540489583735668770),(119,9335137971074227364009),(126,282272998751415932072799461382),(127,25841342136334),(128,8560329705973458714759),(129,3383424),(130,1080977172749623354),(131,1414193508939948058),(134,73148646149317538956542123),(135,133055068405939),(137,119859250954395),(138,9335137971623983227054),(140,12765561280206010277917),(142,139104060121269),(143,16913399937),(145,8633913992795529773222),(146,940906974040123966614305194044),(147,623986463087249807528184995854),(148,2342938),(149,19193348110),(150,2342926),(151,1085489020795371696),(152,16443408563),(158,76473524266702093262626986),(166,8412526042313250930856),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(178,262473513392659557448776220682),(185,10847144907794660253702),(188,76171255940846429165445234),(189,95668787273862),(190,126455112851590),(195,1094495118525063315),(197,702630269064978460),(200,128104850071694),(201,1053944579802652841),(202,1080943084063948879),(208,7895891089861858680847),(211,3758407706),(213,2170465435547780508135207559380998),(214,163425616307353245215308726278),(215,277330306866150144393750085666),(217,83572547854352),(221,1058442130840731787),(223,8707921672960638042284),(224,1269888),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(228,68723436568605),(232,34714767393885933500583382057903757640672481845282),(234,1139534415481233562),(236,68727194738717),(239,130302598029450),(245,11142090152090762821673),(252,8892384605702140387535),(275,132506654679185),(285,11289920815357093109778),(288,113647882534899287434543160),(289,29058547750),(290,133053390684339),(291,133052988022930),(294,66528037625897),(295,2454424128106880927338348450816014),(298,1819518574713471015),(299,4237315833064303522959802078134545244209348674),(316,139104530170037),(319,8966135548799899549850),(322,307042983687456028022492430370),(326,102815948423283),(328,157233317101585),(335,8043708259924848934971),(336,4722848401019082522671),(337,4722884455657577725994),(338,109411771653779054783848495),(339,270908146740281344097336323645859752025176091763425298),(343,981900729794314396),(345,5132048865549338369752181948137666),(355,129205704024239),(356,14794739153262386675778),(358,1035948325181448397),(363,8892384612299277197510),(364,1139531116610805917),(367,16617114724944771795730637837180223498),(371,1612345298024849415),(372,1558296054712647739),(373,12027736546106405347334),(374,139104530301109),(377,50583642456123),(379,139104530227387),(382,4722852930459380867114),(383,963883583378350214),(384,1035941177416278150),(385,1035945575932575944),(391,4243161012903638163512),(398,7416487435122425118868),(401,626467785988668796628127727752),(403,995415927796752562),(407,157791730688059),(409,1486237360290619402),(410,262466865186225991416331452422),(411,199027308986435),(412,1135039055814991951),(413,463918595878543377),(414,15237537589268316872760),(419,995415378242396298),(420,8634062630277010899082),(421,8590417949),(423,576522881622990865),(428,517250467903347459517702984790224400875586),(431,4612095886679368613917),(432,157236672815133),(434,1139543212648243401),(437,856757880895007686586844962842),(438,1504245711217672206),(441,133048558166030),(442,113813011087375),(450,29058596902),(452,1089984369185931361),(453,8670987648569691291822),(457,14942371661443848749073),(460,2028466291749516060052333485178886),(462,130305953980587),(467,2454456318477612327340726353674269),(468,1103514964714029236),(469,891425031574052344718489354278),(470,12470512453668838203410),(471,8929215044004330766538),(472,1058448728716075162),(474,11585037213481465954351),(475,1094495120404332698),(478,123314123386405015691821122),(479,599233709255209296722970951818),(480,133055739748507),(484,3122240455364247197018398912235765101830021137),(486,1139543761732985012),(488,16617236399593237087901235419493253126),(490,1085492866602901675),(492,16443400372),(496,76473450448213247967027394),(499,1080987069697179706),(500,576514084724989977),(501,188022394642502),(502,188022327492678),(503,1139540460647653546),(505,71032804631086303169601730),(510,1053969871657287846),(519,1080987069697106095),(522,123314123386405014953541657),(525,576517380306714638),(526,8892123373281232617625),(528,103375628089504463476801554),(529,3481903),(530,355825057190330382),(531,13356375013869389955087),(532,121510599245976),(534,21270163250965454835942612282781663298),(536,139104463192249),(537,73148646005183659518574764),(539,1558296054712647754),(540,414381199000289294),(541,1558296054712582170),(542,19193880605),(544,916151799441246122774821748752),(546,517963990832963598),(548,1135026965348057115),(551,1080965077786804368),(558,12550815872),(559,72846340947973834647601346),(561,123315045737123898500644930),(562,72846045615396328741773403),(564,2028478672963555933725056765018140),(565,2515266406971510306941989988876316),(567,109412398870107956041179215),(570,544999334170386520),(571,8265123213312120291418),(572,287236849531992808751834193962),(575,1085463728604979342),(577,139104060448981),(579,9335079443521531822237),(580,16175136913),(582,1008927827197239452),(584,12765628834750780792858),(585,282270278373146871828672757766),(586,13577348635934797389872),(587,554663028300202893545627140121),(588,916151800327122249307646722098),(589,1292565532004139034),(590,76171219020333936545431694),(591,131955220815950),(592,15369773080),(595,1585337444088905816),(600,194620672491619),(601,11207639066),(602,194621209395299),(603,138554706501746),(604,1099011912291967123),(605,1859799),(606,16242262243),(609,68725987016733),(612,124806650757288),(625,15637995687),(628,8523418192982236782734),(629,8560325196876273221799),(635,1612355193965133865),(636,2535600816102142132265419658395682),(638,19194306657),(639,2176931999321182937105),(642,131957099864170),(643,131957033582769),(644,128108541313192),(645,1080992017096761486),(647,1139543762470920362),(648,981887534513750159),(656,8670992143371883397274),(659,20805189670),(660,125909181866041),(664,26391433494545),(668,139104597450987),(669,67705454285135574838468646),(670,8892380108696830992557),(671,14351864159359312551942),(672,13429788193594314162220),(675,1085496717980688557),(677,117270416639030957860732957),(680,1080994218401956012),(681,1135037413930541228),(682,9298240006267967209642),(684,14352854955127302537233),(690,47834259308558),(693,139104396050605),(695,132506990485703),(696,131956026122330),(702,8892357563211104788655),(703,16175169711),(705,15089733922307694616582),(706,122407096840666035289022479),(707,123159127793742),(708,1139543212648063082),(710,623995230898868868974619549850),(715,1135026960918650973),(716,1139545411335930037),(718,139104396075228),(719,1139531114798760093),(720,544997684231733304),(724,138554908754132),(725,8634112177563386011744),(726,134706416484532),(727,1135041812513849524),(732,133603213394067),(733,63145794043468081231188187460934246448),(734,14161502355),(741,25943092630849457471620001501736549265350976479238),(742,19193520145),(743,120409073991837),(748,2596457944502815885657300934148130),(750,9335142504363957100716),(754,11879637135),(755,1008905284121591937),(756,3539072),(759,563013732344275036),(762,576517383058546767),(763,14757976291497346990176),(764,14351864145614343323654),(765,120410415939723),(766,14499438098204019736582),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,932341891634348167),(772,3416427),(773,3481969),(774,216198623187386382),(775,3547451),(776,1085490667579646081),(777,8634085135078860529707),(779,14647165183078376472610),(780,15235178663),(781,129205167055002),(782,14794739135668052885538),(786,3449113),(787,3514649),(788,3547417),(789,22952984643),(790,3416349),(791,3383583),(795,70374045990929),(796,1010197762295292952618648404034),(797,932356186829086859),(798,3187043),(799,59485062437019639940397353020015870024),(800,123159933100122),(801,14647165200672710262850),(802,102816686686381),(804,3285287),(806,3318087),(807,414381199000559630),(808,1089968428347703312),(809,8080367529002653122647),(812,131956831428710),(814,3547439),(815,3186995),(817,9335142504363957051564),(818,1612345298024603689),(819,132506654941360),(820,131956429406352),(823,3547447),(826,20804149286),(827,19194306647),(828,702640709861343247),(829,576514084724998173),(831,14020088512500852293692),(833,623994323983093688972834766890),(834,544978988775555097),(835,1035908187906162790),(836,9298240006267967332527),(837,1080966175620341787),(838,14942313105852063088706),(839,1089951383434608754),(840,1080944184179867760),(841,702641815480746012),(842,15052993570294320398402),(843,80273610948728),(845,1053922586415644778),(846,1035924132972314758),(848,3481935),(849,3514703),(850,896312544523829383),(851,157240632737883),(852,15705358563),(854,16242229475),(855,34760011924706101771591709),(856,15637807273),(858,2515308503280075497729613917339700),(860,38689205310399632647012378),(861,12415549454),(862,71032804631087402815512770),(864,3514715),(866,856730677555863171585989828686),(867,576519582752784426),(869,130307229155533),(870,1103514963975757970),(871,3514721),(872,50583642390587),(874,68725987041368),(875,1089933785744949295),(877,103371201006048505968123920),(878,4722848418613416312911),(879,1035907082286850064),(880,120960977551507),(882,222108463186019),(884,8966144543353965183130),(885,2973999),(886,1693419988130209817),(887,3481963),(892,76473487400253688167121097),(893,1026919682631098536),(894,70374650470470),(896,3948017612972643008526),(897,1085463728806281351),(898,2170465443104858314958980488904710),(899,896344759624742151614636867626),(900,9298240005718076661856),(901,4722803382067185508381),(902,34760602292582298973306927),(903,1080983769819512859),(904,16174686254),(905,73753109108664451861070002),(906,19193782319),(907,8486150848331049721898),(909,101716906541213),(910,7158178969948368552070),(911,8929305125893824938171),(913,76473487395723697643184299),(914,47832514314254),(915,2454431560583041301546289728946210),(917,1080990361922691111),(918,76473229087284363586625730),(919,3440768),(920,39879294322437406574149104038595362856),(921,19193929742),(922,19193880635),(923,30225580726323877744304167),(924,1139544862251368600),(925,3473536),(926,133603213615274),(927,133048557838361),(928,8634116677871190270156),(932,47832514314266),(933,128106997825704),(937,1135030266030686301),(950,5608467799828595417175),(956,1139543759182569645),(968,133052920873074),(969,1049465168827113642),(974,12987070844371909402653),(975,139104396075183),(985,8892371083905390207145),(986,139104060383445),(988,837749804301860922),(990,4722911482202070597657),(992,1135040160829710414),(993,626470506182456906985476997296),(994,963869287847886934),(996,981864992377716826),(998,8053899350),(1001,48384350666778),(1003,4464634536726975152184),(1005,98412129615898),(1007,409875400350056477),(1009,12550750355),(1011,1135006073687965820),(1012,86447125308448151752818735),(1014,118211392708743),(1015,1414199006430928938),(1016,563016481593196636),(1017,14942159963120948363279),(1018,1597518),(1019,134706416214162),(1020,15033802881),(1021,873796744135131270),(1022,1048590),(1023,68915671633577930871070874),(1025,1139544862251368620),(1026,102816082509963),(1030,26391433494542),(1039,138550948405306),(1050,9335137995266369102024),(1063,132504507252903),(1064,9298140911124588765262),(1074,1139522318705795242),(1075,599230686903766737913861832751),(1076,42041703709566067864962077983834947726),(1078,13893132430),(1082,12618662937388286672984),(1083,138553095888986),(1102,3758505998),(1112,70375254491224),(1128,8590319633),(1129,131955220742241),(1130,563016481593032760),(1131,1360149213027319825),(1132,463898252564316174),(1133,129207784562827),(1134,1080962878159519873),(1135,1035951069798907993),(1136,1053943479552794762),(1137,783720353071489158),(1138,3449209),(1139,1008908577555570715),(1140,13872496542763753201720),(1141,19193618461),(1142,8590393394),(1143,1035947773545725979),(1144,1053962173465329862),(1145,70376864759833),(1146,576527280542253112),(1147,8560329705973861630129),(1148,3408000),(1149,3506304),(1150,1053956124741828779),(1151,1135039612953886924),(1152,1080990364070625377),(1153,594245071879327059109264850984),(1154,3481959),(1155,4722884455657577693222),(1156,576527279736946744),(1157,576493191252230170),(1158,132506587619498),(1159,1048602),(1160,576524531696156754),(1161,15839617219),(1162,1540344885570887762),(1163,127008023109834),(1164,1135006073687965825),(1165,118211393167499),(1166,13892804747),(1167,576529479565672540),(1168,3547423),(1169,8670987639222433071242),(1170,1058448728514674830),(1171,1360143715536330794),(1172,12550619179),(1173,131956428898424),(1174,247607957310045204831870730246),(1175,12550750235),(1176,1288149352678916110),(1177,563016481593065532),(1178,68916815340722098231640220),(1179,13892698183),(1180,13892116495),(1181,576493741612089370),(1182,563012083009732650),(1183,11142315338119512449038),(1184,8965991420966902775942),(1185,1139541005906608234),(1186,216198623455821838),(1187,139104596893867),(1188,139104396075240),(1189,1139543212648317130),(1190,1053945129088696492),(1191,963850593868234838),(1192,1089970077414260850),(1193,3449143),(1194,231455318130713),(1195,576487143736950822),(1196,3416379),(1197,2580767),(1198,1134987379708313724),(1199,1008886590141939808),(1200,576517380373864462),(1201,9335079445721964413122),(1202,123154967044112),(1203,2028471242300489109506482273075206),(1204,107214867234971),(1205,14765744323),(1206,4722911482203211235366),(1207,3416435),(1208,1089933785342099481),(1209,157244794028188),(1210,16980418780),(1211,3449175),(1212,2810143),(1213,8590581807),(1214,8634112156672665083962),(1215,1058470171944542378),(1216,2547999),(1217,117658147283078),(1218,1288149352678817839),(1219,1288155949748682854),(1220,1585335794821431325),(1221,9335079443522806939842),(1222,3416445),(1223,3514655),(1224,14315123807345938333762),(1225,1139513522478481561),(1226,2072805),(1227,842274846687830140),(1228,12550815883),(1229,16174743727),(1230,9298140877039728304144),(1231,3416411),(1232,9335043412526429175960),(1233,127008023109774),(1234,118211393167502),(1235,113258355728462),(1236,132506654728361),(1237,16107962497),(1238,927843788289736751),(1239,932353986194964614),(1240,1035945575462789254),(1241,2332724718724998253256490438705158),(1242,48384350666766),(1243,126039851738181534543962171),(1244,103372086837123639960862807),(1245,8590680123),(1246,70374851321870),(1247,576527280542253081),(1248,56628070440977),(1249,13208413754460270542886),(1250,133056007389212),(1251,170987413504087),(1252,1094495119531794579),(1253,1396143375430017039),(1254,1396218699157168166),(1255,12987084355170791555159),(1256,66523809136665),(1257,65977879126102),(1258,1080983767806246939),(1259,1008926173768187931),(1260,126458870636646),(1261,130304208887976),(1262,1035930179346415643),(1263,1540287703248683087),(1264,132505715417264),(1265,1139542662825058485),(1266,576524531696025650),(1267,127007485706375),(1268,16174678121),(1269,94909975052706117684494383),(1270,12416557208),(1271,1630414672786972770),(1272,62266173752288552179286150),(1273,50583642456090),(1274,3449203),(1275,1507377),(1276,132502963200105),(1277,132503567728809),(1278,118211392684167),(1279,981863891188064346),(1280,1695939),(1281,1035947767102824487),(1282,132503299317935),(1283,132506990731465),(1284,1585335794821455960),(1285,16175169585),(1286,12550750259),(1287,12549775403),(1288,1135039612953886941),(1289,26391433527310),(1290,133053457735850),(1291,19193782289),(1292,132506990723272),(1293,1135037413930401964),(1294,7651246166),(1295,119857237680263),(1296,102816753819802),(1297,1089994262777307215),(1298,129207784136843),(1299,1089994262777307153),(1300,8928926761944420720733),(1301,113643749955256794804297784),(1302,76473598080715931871019202),(1303,61149599567608196705159238151102537776),(1304,492747810991224017340240771176099479879714),(1305,8929237562002467578061),(1306,16175136943),(1307,113810661818503),(1308,932341891634372743),(1309,4722911475605000470553),(1310,8633913992245169733770),(1311,1090003058870198289),(1312,113811198918791),(1313,16174743721),(1314,1053944579064004651),(1315,16175136817),(1316,62125561430033),(1317,1139543212648317098),(1318,16979501149),(1319,1103507265045233832),(1320,96216797241383),(1321,981887534513750151),(1322,990912328639144083),(1323,9335137998015349260457),(1324,1666395090623021115),(1325,8276094666767776804783863443873858),(1326,139102986346675),(1327,76472970792326687528386754),(1328,986406529451647123),(1329,9003105611336935686322),(1330,14698438810),(1331,118211393175753),(1332,38690090848697359882567705),(1333,26391433527313),(1334,4464634536726975143992),(1335,9298086821201158496334),(1336,139103322202328),(1337,1058466323049865370),(1338,1089972826193207410),(1339,2351232),(1340,12507189738243388162054),(1341,3449191),(1342,8412728729038447247554),(1343,139104463233197),(1344,8590147598),(1345,102816283992216),(1346,8412728726839155589314),(1347,225206372802052134),(1348,76473450448188506404946088),(1349,32644945066118975328665614),(1350,13208337187767973437487),(1351,113643749955257344492765209),(1352,16174743725),(1353,131951060066320),(1354,995407130629849244),(1355,129757943210096),(1356,133603213615258),(1357,8929305098402006974478),(1358,129207314800838),(1359,767553049937662097064248860715),(1360,139104597319899),(1361,6125535308260114513239101252395022),(1362,96218677125262),(1363,563013732679901244),(1364,1080962878159519856),(1365,120410617782426),(1366,19193847834),(1367,8929210537655118545042),(1368,1008889888005423154),(1369,544983389170769934),(1370,113643749955257345633574951),(1371,16174424169),(1372,1035951066040360999),(1374,9298244509316563935374),(1375,138548129832976),(1376,2809870),(1377,1139513522142937256),(1378,4722848400468722704410),(1379,5132029055486136986701180584976588),(1380,12765628834750780792861),(1381,131951865372700),(1382,134702725243050),(1383,133049564938337),(1384,1049465171377447046),(1385,13651113095330943262770),(1386,62569069307998211073687698),(1388,8855446074956612452486),(1389,131953878638650),(1390,9335079442970366541992),(1391,113259361722383),(1392,73753441181594520896553131),(1393,13208413754460270772294),(1394,1008919575893254240),(1395,71637156810886830148354200),(1396,1053908291220725859),(1397,93469629595694),(1398,166581850751046),(1399,133053457834154),(1400,282270278373169389826809610246),(1401,20805214246),(1402,9335151504965538218178),(1403,927843788289327131),(1404,767557281178026234769517395974),(1405,3514711),(1406,1080966175620202523),(1407,118211392954503),(1408,139104395993293),(1409,170436853055526),(1410,1080977167783157775),(1411,16175161517),(1412,1288152648394735695),(1413,127001311273043),(1414,2535581007851665260734022372622370),(1415,1026919682966675591),(1416,129205167038618),(1417,16174678185),(1418,1974441),(1419,66195846802871445708161179),(1420,9298240006267967611082),(1421,76171182131347190535807180),(1422,466993),(1423,873801143859667114),(1424,11812577432),(1426,1139540462526955700),(1427,1540297598853333017),(1428,873801143859667117),(1429,139104463184045),(1430,235851083300934),(1431,1558314196654506013),(1432,12550406200),(1433,119859250954267),(1434,8855085726508786073614),(1435,139104463192244),(1436,1139543758712709291),(1437,1080943081849217050),(1438,1080929884555304977),(1439,1540294300586934359),(1441,133053457793194),(1442,157235464757274),(1443,1612416766616059942),(1444,101716571013289),(1445,102816753819818),(1446,15101263965),(1447,1135026963334570077),(1448,1080983771161567322),(1449,1288115264999251996),(1450,8855450562615200546984),(1451,1085496715833204911),(1452,11142315362309506465839),(1453,13892149319),(1455,990912328974688403),(1456,13893156879),(1457,13208386729564038815791),(1458,13208413754460270772297),(1459,126456253702278),(1460,16617236399591422518548664261655207942),(1461,120410416398475),(1462,1139544862251368629),(1463,120410080764051),(1464,792729753027223687),(1465,1080992563093913697),(1466,71637267540893617756922050),(1467,129207046324394),(1468,792726452680319022),(1469,9298248963432396005392),(1470,106665178685613),(1471,684626315781611544),(1472,1135039612953886923),(1473,601709890642776143012215996550),(1474,911200040169953704403478126640),(1475,1080943082922696719),(1476,139104396075184),(1477,76473561182699992212930731),(1478,1058470170803527855),(1479,67707889642689263953772560),(1480,4612231017211466883163),(1481,1080987063388069905),(1482,132506721837225),(1483,235851150450770),(1484,9335137989217176010933),(1485,128651518361697),(1486,131957033476281),(1488,16913268865),(1490,123159664853081),(1491,188022394642514),(1492,12349464749),(1493,96768768655499),(1495,9298167934925336166493),(1496,1080963428250927248),(1497,1053939631262097546),(1499,19193847822),(1500,132506721837201),(1501,1139534415481356435),(1503,13208386729564038815782),(1504,129207314800782),(1505,8744810635517526139046),(1506,76171219020333934464827560),(1507,927843781712404495),(1508,96768767614991),(1509,1090003616814358729),(1510,16175112368),(1511,8892384588107202551974),(1514,1135033558256984169),(1515,98967590600824),(1517,13355924648408021327914),(1518,1035945026109628550),(1519,129207314800775),(1521,1085469227102896280),(1522,16980517037),(1523,128103306305670),(1524,1008927822968979600),(1526,139104060448987),(1527,1139543212648308955),(1528,72846193301954303540723881),(1530,9298248983227028275317),(1531,1089984369185931377),(1532,1062978719843836079),(1533,9298249016208954138736),(1538,1058452577610760367),(1539,3166841946425577600608726120151796729356886022),(1540,15089733908563463725062),(1541,990912328102273181),(1542,1085463728873414798),(1543,12618117945200271351833),(1544,76473413581751094210814104),(1547,120410617364555),(1548,837755302261776400),(1549,16175169705),(1550,132506654736553),(1551,16175128745),(1552,8671005662968670707912),(1553,170432020308024),(1555,127003794259992),(1557,72542412068313880431288347),(1558,1035941169227751463),(1560,1974501),(1561,3039519),(1562,8486484121854260568154),(1563,19194306586),(1564,8929151952371149299727),(1565,8929233021562958790748),(1566,1008905284121591904),(1567,579425458483167335003517681831),(1569,1035926881885814886),(1570,1630433370859986986),(1571,126451890642983),(1574,1008919572671488015),(1575,139104597270685),(1577,1103501220080320664),(1580,139104396075177),(1581,157234122432526),(1582,981887535050621074),(1584,15089981642828732006434),(1586,1094495670428459155),(1587,1914089222441812010),(1588,1058466873409659027),(1593,1058474020235239625),(1596,139102986379445),(1597,1139543212648358057),(1599,927825092632322126),(1600,120409074057373),(1601,119859250659355),(1602,837748699420811279),(1603,1134990677303369817),(1604,9298086840441269624910),(1605,9298240005716868702286),(1606,139102986346672),(1607,61149599567608198992587028488545640496),(1609,9298140877040802078813),(1610,4243161012903638065169),(1611,76473450479738993033724076),(1612,8855504605810728960144),(1616,1035941171577012321),(1619,581900130890490747562029564038),(1620,8670978641366073737294),(1621,86447494243329625943932975),(1623,1008923976758140986),(1626,9298167937122211668057),(1627,8855473062466562695215),(1629,2329668603827925542803029412029136331589442111276283396130),(1630,1414199006430904349),(1631,8265105214309727010905),(1632,1080987070233444441),(1633,8633913992243559088167),(1635,76171182131347190535807123),(1637,1139531116342124698),(1640,203417369329699),(1642,109412029908202684592807978),(1654,6826088033725415800972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117255dc79108b9 0x1d8c0a08895159e 0x1e444008a9b00e2 0x2b5e0a088949537) (w 0x258c2b789af0565 0x150c09c8a1f0452 0x25345f78b890b3a 0x225425b829914fe)) (q (w 0x1e4454d8abb159e 0x1523c8c8451152 0x2e2449688bf0662 0x7b40348203040a) (w 0x108c0b681690e6e 0x18d411a822f034e 0x1eb436b80710c62 0x9dc3b187e901f6))) (q (q (w 0x4fc3c481410272 0x206c45388430fba 0x225446584b7110a 0x1b5e3c88801159e) (w 0x23143f4c5f11195 0x1e4440d89bb0dae 0x1fc1b946d7910a 0x2a8c27f43739002)) (q (w 0x26be62d86350846 0xca420583c9164d 0x24b403480551196 0x5b40f28263143a) (w 0x18c407387dd02de 0x316c31989770c4a 0x814104822f046a 0x79642188a7135e)))) (q (q (q (w 0x25c40f286851195 0x1d8c61c87ad01ce 0x4fc3c481410272 0x20041b18373112a) (w 0x25420f2c7911036 0x140c2808a7f1732 0x5bc2b484b7116e 0x235c0f88203118a)) (q (w 0x22fc2f481a9127e 0x1ab21b9c071108a 0x2f04471897f09ca 0xf2619f8bdf06e2) (w 0xe2c35684e51539 0x18d4490842306e6 0x206c4008071025a 0x1b5c0f2885f0f22))) (q (q (w 0xdce5678ad683cb 0x1cec3fe86ef084d 0x23ac09b87ac884f 0x7943b1837314ee) (w 0x243a0f2c7911036 0x2344f3437381ea 0x1a1616e86fc8a07 0x6e45c688651685)) (q (w 0x2fdc0a08a228daf 0xa1c133479190be 0x20062f4866f121e 0x119249fc21b03fd) (w 0x9dc13444658436 0x25fe0d887fe92e3 0x256e65e895b18b5 0x206c3d684b70695))))) (q (q (q (q (w 0x7fc42783788697 0x26be0dc8acc909f 0x1942511c1390695 0x28fe0f2821b147e) (w 0x29de2e484b7121d 0x254408e84b31785 0x266c5c4826d01de 0xa0c53f81e50436)) (q (w 0x31a259ca77119a 0x232c2f882771002 0x4fc3c484b3118a 0x194425988c5144e) (w 0x263c47544b383ca 0x20060d88a148ca3 0x22c21b5c3a306d5 0x59c57c4a2788a6))) (q (q (w 0x1b4024806f03fe 0x254c0f288430ffa 0x105c48448438e5e 0xadc04b826d0f12) (w 0x2b3c0f2854f12a2 0x15a427785671196 0x28a461d4a77947e 0x232c251813b026e)) (q (w 0x23141c48a77119a 0x6421c4c85f070e 0x23142b4838909fa 0x263c0f2885f070e) (w 0xe2651f8acf11f6 0xbe443984030df9 0x15a446289c3116e 0xde40b382dd09c6)))) (q (q (q (w 0x29ec0f2808903fe 0x232c51f8acf0e5e 0x138c1bc48cd8712 0x23142b484fd03fe) (w 0xe244668763072a 0x79447d898f147e 0x134450e4389959e 0x232c2f889ba89c7)) (q (w 0x288c44a44fd9036 0x13f446248cd8712 0x236c272863a89fb 0x140c19f8bbb0d1e) (w 0x233427e88850f22 0x23141c4889503ca 0x1e463f1868e89fb 0x6e45c684e50c76))) (q (q (w 0xd0c3c844e583ca 0x13f40dc850309ca 0x2a841a3434383ca 0x2d0c031825d14ba) (w 0x7940dc861b052e 0xd0c27e8389112a 0x2a842428a5280c7 0x16c12e8a5d0d1e)) (q (w 0x186c14b8b430fc6 0xe2444a81e50372 0x18c5c684e7124a 0x7940bc84fd03ca) (w 0x21145ab406389fa 0xd2a0bcc06303ca 0x86c0bc80631712 0x225409c806303ca)))))) (q (q (q (q (q (w 0x25fc40d40638712 0x3840f288a901ce 0x2edc03681fd138a 0x9a40d3866d131e) (w 0x7940b382b704da 0x5e62718389112a 0xe4330864902e5 0x36c3b1823b0046)) (q (w 0x102c0a080a707d6 0x232c3c48249164e 0x71453a89510506 0x225403184d103c6) (w 0x18945d581fb0712 0x254c133826912ee 0x7fc0368bb70c66 0x79415b84e302f2))) (q (q (w 0x8c09f89ec8047 0x8e1c48895056e 0x17c416e87b31189 0x1e2420587fd07d6) (w 0xe2444a813f1196 0x1b45db863312ee 0x138c0f2817903fe 0xadc13680228073)) (q (w 0x1cfc3c440238072 0xe61c48895027e 0x231403687e90ff9 0x18e01181e50436) (w 0x39c2598a51034d 0x1eb401c802303ca 0x18c1c488950272 0x206c3f48b3080c7)))) (q (q (q (w 0x8c10d88c500c6 0x210a011c03903ca 0x178201cc90f01ce 0xe425b80c507ba) (w 0x4e40a087ad0ec6 0x8c42288a9025e 0x79410d8389112a 0x12ac4b1855280c7)) (q (w 0x159c3c981db00c6 0x2114454821b0ad2 0x8c1c4889503ca 0x1bfc1018b8480c7) (w 0x8c25b81030072 0x2212053c063118a 0x39c074881b03aa 0xe2444a890f01c2))) (q (q (w 0x1eb405387e9018b 0x23140a081390ec6 0x18e1c4889500c6 0x23fc5f8853d1789) (w 0x29e16882cf0436 0x4e43b180390f59 0x80c1c488950282 0x231408186ff170a)) (q (w 0x18c0f28023014e 0x1eb201cc8a9108a 0x225401c8139018a 0x941cc40398712) (w 0xb74177806d10e6 0xcc4195837106ee 0x2b2421d885f064a 0x18c431989f3133e))))) (q (q (q (q (w 0x5043b1843d01d2 0xe2444a88a70fba 0x961828023116e 0xc6443988f11371) (w 0x12ac4bb83fb083e 0x9421e84530c66 0x1eb445f8023085e 0xb3c09f87890272)) (q (w 0x16da012c389112a 0x221423884ab083e 0x225425b8023004a 0x9603180390712) (w 0x22540f286891445 0xe601186ad0712 0xc6c25583790565 0x292c4a4836503ea))) (q (q (w 0x9dc2d040639712 0x1eb4475881a814f 0x79401c81390dae 0x8c3568389112a) (w 0x17a44908557004a 0x210c09440238be2 0x50446687630506 0x79410d8389112a)) (q (w 0x79201cc5e91242 0x12dc01c40c58f3e 0x9401188c5018a 0x15843c940239196) (w 0x8cc1cf857a804b 0x1bd437b85f90c86 0x6242ad8541050a 0xc2c026802103a6)))) (q (q (q (w 0x19745df81f112ae 0x25bc39d89050bd2 0x12bc363835311f2 0x28b41ef85a88073) (w 0x1dd41f940c58956 0x18fa0bcc7770f02 0x1cec2ca890516ca 0x1dfc2f884f108ea)) (q (w 0x2a141a683fb07c6 0x8c3c587810eea 0x94c0e687268313 0x1bbc2df85d50a2a) (w 0x1cec1e387190e52 0x23543f889110206 0x1e3429685930bd6 0x1dcc3b588351432))) (q (q (w 0x12bc3c5834d0f02 0x6243c341e58f06 0x16cc01184af03ca 0x2a1420f83fb0f06) (w 0x16d43c287810eea 0x7962d880228313 0x2a9a0bcc1790311 0x2bd43c641898b26)) (q (w 0xfec23a85910b26 0x1e1c3c08775083e 0x1e0c2d980230f16 0x69428a42338b6a) (w 0xf8411942858a66 0x2582159c7810eea 0x80c10d876f00ea 0x9b40a08743056e))))))) (q (q (q (q (q (q (w 0x1e0c0bc83fb11ea 0x1e342f582330b6a 0x8a03ac78b0566 0x8ce2c981798b66) (w 0x1e2c159878d00ea 0xace119878a80eb 0x246c53381c31529 0x12ac2a981391432)) (q (w 0x1d43b787150eee 0x1e342f585e91242 0x266c1368a910f16 0x2a0c4a6430b84da) (w 0x5bc132822d0657 0x17042778a350ede 0x40c33787190616 0x1e0c3c585eb0bd2))) (q (q (w 0x247a159c78d0566 0x2fe42c9852d169a 0x1d42d984bb0046 0x12aa185c78d0bd6) (w 0x282c493433180ea 0x174c2968525033e 0x1974394833108a6 0x17ac25d85e90206)) (q (w 0xc2c3b7878b0f1a 0x1e2c3c682330f16 0x1da2159c7830566 0x114c2eb82a90272) (w 0x1d408187290956 0x1dc43c5878d0bd6 0x1e2c3c682330566 0x285c3a142b38b6a)))) (q (q (q (w 0x2b2436189210282 0x114c3bb86f90f0a 0x16cc238877b12c6 0x1d425584850ed2) (w 0xc2e15987750f02 0x80c3b780e91289 0x2e24031806d033e 0xb5c1bc85430a4a)) (q (w 0x1dec3b4830b05de 0x12ac4b18471090a 0x1d43ba87810566 0x18e2da85b30d5a) (w 0x12a159c4af08dd 0x2ad42bb430b969a 0xc2c3c687390b22 0x1ca448289f5177e))) (q (q (w 0x40c39d872f0e32 0x17c403a8785095e 0x1e0c27885b30046 0x18c3c3878b0b6a) (w 0x26f4396877a8617 0x4e43b7876900e2 0x17c43ba87810dae 0x1e1c3c585b30976)) (q (w 0x1dba198c30b00c6 0xc2c1988689069e 0x17c42da84bb0f06 0x1d0c03187870f16) (w 0xaa449d430b8282 0x1b44d242a98bda 0x24843c68c5b12c6 0x1e0411b85e90552))))) (q (q (q (q (w 0x39c255878b0be2 0xc2c3b881390ed2 0x18c3c3877500ea 0x18dc3bb407582f2) (w 0x1da43a180e700ea 0x1e2c2f881390282 0x18c3c3830b0ee2 0xd943da842a80c7)) (q (w 0x14b415240758a86 0x124435f86ef0bbe 0xaa60d485d8854b 0x8dc1178235054d) (w 0x1cec154865d0dde 0x17cc3c542358bd2 0x38449481ec854f 0x1e2a198c29100e2))) (q (q (w 0x86c1a1c7870be2 0x97c4d48280868f 0x1e1c2db87c30bc2 0xd1c15b878b0be2) (w 0x1e04153877d00c6 0x26a405642a78eea 0x309a1a3c7790502 0xd1c51080e1155a)) (q (w 0x1bbc28a84af0f06 0x67c2f4873b1242 0x10c457787850a5a 0x8c3ba82b7180a) (w 0x1864100434b854e 0x1df455086d70a22 0xa5c2f0812116fe 0x86430d81b9135e)))) (q (q (q (w 0x83c1098ac30f0e 0xa9c487434d8436 0x17c12e829901c2 0x84c561821b069a) (w 0x2f8a153c34b041e 0xa5415b80b504be 0x2a3c495434b963e 0xd3631988e51356)) (q (w 0xd3e2a882cf15cd 0x196421d81710e09 0x22ac0d38b310ae2 0xfac1f6840b0fc2) (w 0xc8c4b182dd060a 0xd3c2f18bed08a6 0x9b41a685b10482 0x168c2c88b1f1822))) (q (q (w 0x200c12f82810332 0x2df402e8c050696 0x18c44cf82b7132a 0x4ac319897711ca) (w 0x2a020ccc06d01c2 0x1b40cc81411356 0x2a020ccc34b01c2 0x6643c3878b0be2)) (q (w 0x1b42d980e10696 0x17411687248333 0xa6415b826d0b66 0x2d20ccc06d0332) (w 0x63c14a8ac30b4a 0x7fa120c9950ffe 0x2df458f82410332 0x1cc4304199856e)))))) (q (q (q (q (q (w 0x265c0cc43058eca 0xd2e15b85c916fa 0x18cc26988e50b89 0x164409587d3034e) (w 0x16c405a806d1072 0x9b4120829503fe 0x24007876d1092 0xadc2e489970026)) (q (w 0xd2e070834b00ba 0xa5c5a4873d01a5 0x1b4116889c81a7 0x9041a581ff0532) (w 0xadc136899501a6 0xa5c07087da81a7 0x9b40ac81b10dd2 0x265402e82b701a6))) (q (q (w 0x1cf42d28b8a81a7 0x86c109820f1586 0x7dc27440d381a6 0x1ab416381b915aa) (w 0x16c30c81ba83ef 0x6ee0dc82970c36 0x54452984710cd1 0x1b5c28d81f70376)) (q (w 0x48414b87e3058e 0x1784401861b0372 0x86c10c80d30bbe 0x7de10d840e8377) (w 0x102c43083051669 0x1cc222424180ba 0x243c5498571093e 0xa9c5f682410046)))) (q (q (q (w 0x7dc251813f069e 0x86c10c805d01a6 0xa6407085a7135e 0x84c56181bb04ba) (w 0x2654436886883ef 0x7d40f981f70483 0x84c56181bb159a 0x4c62e41bb8436)) (q (w 0x17844ca87c31542 0x20bc2f988b083ef 0x25e443a43059092 0x125c5d285f3155a) (w 0x1743338b99121e 0x7dc5d283050046 0x3842f084530242 0xd1c5028a2104be))) (q (q (w 0x17742e48997054e 0x6ec15b8aef0372 0x200406985b701a6 0x57c59c40d381a6) (w 0x29243ab41bb942a 0x75c59041f79106 0x1cac2f88c4683af 0x108c03881ef0b62)) (q (w 0x4a448786351526 0x1ce42ed81e10406 0x34c07080450282 0x1f8c09c811100ae) (w 0x15e0dd81d70536 0x5642f18c991641 0x34c0a080570223 0x15c54a813c80af))))) (q (q (q (q (w 0x50408884710242 0x34c0eb829b052e 0x27b454840578376 0x19202bc13f00ae) (w 0x76c2f1845314da 0x1d241168297036a 0x486136805700ba 0x29b43ac80710e49)) (q (w 0x76c11685e308a6 0x484070829b0532 0x34c022805700ba 0x1d22090c26d0276) (w 0x251c116829b01c2 0x1740908591016a 0x311a090c26d0376 0x18cc4a982690b62))) (q (q (w 0x4843b28071025a 0x34c02281bb04da 0x16042ef41218276 0x48432282b703ba) (w 0x23cc3be41218376 0x22c444b413d9162 0x2e944d5813d827a 0x2a4410f811108a6)) (q (w 0x8b402b80d3056e 0x27b409081d7052e 0x29ac3ac40578242 0x2d0c577844e8223) (w 0x6ee507889c8243 0x29a43ae41d79426 0x1d0c3b28a930dbe 0x1e0a0eecb8700e2)))) (q (q (q (w 0x75c623816f04ee 0x9a20f0c1dd101a 0xadc0b7895304da 0x4b41018cb70c66) (w 0x17402281dd03c2 0x254c58141dd81a6 0x4b407f8633033e 0x271c13441e182de)) (q (w 0x2b7c03881b306f2 0x5bc0f0806d0342 0x14e42cc83d483df 0x8b44a682971712) (w 0x1e0c0388277113a 0x1740f788b90eba 0x1140ee8057132a 0x4f20eec14101a6))) (q (q (w 0x8fc05a413d88a6 0x13c429d41ef8b4a 0x225c55c888f1126 0x4f42f0423f9356) (w 0x8b45d285b70b02 0x16da09ec1dd1356 0x4f422e42a78b02 0x249a09ec1dd1356)) (q (w 0x17f40cf8615007a 0x38402480710536 0xc3400e81a703c2 0x36c1f58ba70142) (w 0x108c3138afb01b2 0x9dc134866b0cda 0x223c3e5882d0efa 0x2e9402288971572)))))))) (q (q (q (q (q (q (q (w 0x76069805d03ba 0x12240a182d9171d 0x742f98a3b09de 0x77409e804502de) (w 0x2b0a00ec0d300ba 0x122415b819b022a 0x743ae403d8452 0x15c069803d0eca)) (q (w 0x1c40f0401d827a 0x1c412789b48143 0x45c05088b9049f 0x11400e80950286) (w 0x34c02e81dd174a 0x1144ec897a803b 0x1adc49087148143 0x7405082e107d6))) (q (q (w 0x1740ee8ba5008a 0xf43a1401d81a6 0x743c181e100e2 0x34c09e804500ae) (w 0xf6331894c803b 0xff2050cc1f1585 0x19b457d83eb05ba 0x295c4a6822d04ce)) (q (w 0x200c2c085dc827b 0x1a1427641dd929a 0x16c457784310a3a 0x66c09e89ab03ba) (w 0x88c15b826d031e 0x77628f8864827b 0x275c14c8a2715b9 0xb664ca890f01c2)))) (q (q (q (w 0x7bc14c823d155d 0xb640e080571586 0x70602b89ab174a 0xd6c12e83270915) (w 0x7742f185df01d6 0x7bc01e81c101d7 0x745d2813d1586 0x4dc02b805d01a6)) (q (w 0x45415b41c18282 0x4f456181c10452 0x34c02e8141174a 0x1d5a09ec01d00ae) (w 0x221a0e0c3e9049e 0x7040eec765192a 0x1dec64a87428383 0x7064bd81c0849f))) (q (q (w 0x93c0e085f303b9 0x11408b859f10ce 0x1344069805d0286 0x8c5d2813d003a) (w 0x7402b80a103de 0x14e448980c48143 0x2842d880750a86 0x11c45634075803a)) (q (w 0x7064908bb6818b 0xe843bd840b110d 0xfa0eec3eb07da 0xa64b183230052) (w 0xff4014800902f5 0x70435b81dd05ba 0x177c2b080c515be 0x2b7412e842908e2))))) (q (q (q (q (w 0x1740ad8115056e 0x8c022813d132a 0x28400e85b11602 0x34c02b8075129a) (w 0x16c403a894d0866 0xa600e805701a6 0x34c01e85b10039 0x77201fc0570052)) (q (w 0x147427682dd1582 0x8ac0c68197166e 0xada03ac0231762 0x28609080750d76) (w 0x1d9408ac0e913a1 0x684038824f0e8a 0xa540ea80a103ee 0x16c40118121033e))) (q (q (w 0x15c02e822d007e 0x4e4014813d003a 0x1b6a01fc0d3008a 0x27ca050c1a100e2) (w 0x12ac1d081c188a6 0x59c2768b9d03ee 0x9b421882690a3a 0xb740508075056e)) (q (w 0x114014813d03ba 0x16c40118297033e 0x740698057129a 0x2ab4319897712a6) (w 0x17401f829901c2 0x169c28f83ae80eb 0x11c45508bed079a 0x253414b85b100ea)))) (q (q (q (w 0x7402b80d3007e 0x26ac4688b8e803b 0x740698029008a 0x740a1859f027a) (w 0x225a00ec0d3027a 0x1b2427784a70b8e 0x18bc0b384ed11ca 0x2ab40d382dd0c66)) (q (w 0x3ac29140298fa6 0x2b7c306403f8a86 0x2450f8b990106 0x634561822b02f6) (w 0x11409981670bca 0x264c09d82b70406 0x38400e80d300ae 0x287c0808b9880eb))) (q (q (w 0x102050c4ed0582 0x2844c1831d08be 0xfbc2b084ed0582 0x253414a8a5d04b6) (w 0x2b0c0f785b7007e 0xadc0998995044a 0x15c4c98075027e 0xbfa01fc01d01a6)) (q (w 0x13b428f88e306ee 0x2862db803d1686 0x289404783790cd1 0x2534153880281d7) (w 0x2842d889b101d6 0xc741bd86688143 0x55c3f180ab0a3e 0xb3c2a88a25011e)))))) (q (q (q (q (q (w 0x2ec44c180a10596 0x1782050c22b032e 0x4044c58a5f0d9a 0x2400289950b6e) (w 0xf642ed84468157 0xa5428f80ab016a 0x287c11581971762 0x4fc09d80750142)) (q (w 0x264c01f8133056e 0x1d600e80d300ae 0x14ac2c08a950bc1 0x4cc03a82971686) (w 0xadc069803f1762 0x7402b89930276 0x200c2c0803c80eb 0x34c02b8075129a))) (q (q (w 0x16043fb403f807e 0x123416d40758166 0x148c489844306b6 0x177c1ef8075129a) (w 0x4cc4ca803f0bc6 0x740698057027e 0x2cdc4a48bb0807f 0x15c4c9813b056e)) (q (w 0x482050c01d01a6 0x137405085430a3a 0xfc17b84bd0d5a 0xfe00e80d30276) (w 0x28639583950dbd 0x7da055c6df150d 0xf43b28a73074e 0x1d3c2d88023021e)))) (q (q (q (w 0x2b7c055875b0e8e 0x1141ca87451426 0xa64116829b033e 0xf45c38a12807b) (w 0x44414d819f008a 0x67c10180451762 0xf6c020403d8536 0xc245848d01aa)) (q (w 0x14e42a68bb3021a 0x97411e825b0bbe 0x8941ea8add03de 0xfc14d8299007a) (w 0x264c15b813f0276 0x34c02b801d0266 0x39c642401d932a 0x19e401ec90f0ffa))) (q (q (w 0x6a4535403f8ffa 0x1063ca87450f52 0x1143098a6b12c9 0x80c020803d00af) (w 0x4fc3c2403d808a 0x9dc54f89d08083 0x3ec4e840ab81ce 0x254c05540b5846e)) (q (w 0x4e43d488eb0c66 0x2e6c448883b113e 0x78c40b8a450082 0x1e12020cb9b1122) (w 0x8b4070813f13a2 0x224414b829b1182 0x17ac46040ab9736 0x2ac02040d59186))))) (q (q (q (q (w 0x78c3094041833e 0x21342f588488157 0x58c0ae891881d7 0x4364d388628203) (w 0x5b411c82310355 0x446134826702d2 0x1ce414b80750535 0x67c4d5813f023e)) (q (w 0x1d602081a915b6 0x5bc01185b11029 0x18cc4a982690222 0x29140388277025a) (w 0x4fc0a087710e9a 0x78c40988070156 0x2272055c0410352 0x6ec0554111941a))) (q (q (w 0x290c5eb412180e2 0x2ac548819f0e7a 0x12bc1d5413d80ea 0x1f320abcc471172) (w 0x2f407180a9074a 0x20340b682630356 0x55c26882b70406 0x4e43d7813d0046)) (q (w 0x18cc53d85571742 0x9b413b8071025a 0x9bc30286e700ea 0x48413980410346) (w 0x2fa456e40a9828e 0xadc2fb82250946 0x2a42e482970536 0x2542ab819f115a)))) (q (q (q (w 0x9b4548827701ae 0x9bc30e80750156 0x9cc0a380410346 0x16cc28740418242) (w 0x14b442385eb1096 0x18240cf83370c56 0x25631989770c62 0x10445582770221)) (q (w 0x1c40968095033e 0x17ac3c540418156 0x2e8409f80958f1a 0x2f609f830a8153) (w 0x78405e85b513b1 0x1c402080a9003a 0x17cc3ac40418156 0x8a40d98765027e))) (q (q (w 0x254c133826d056e 0x8b407081290c66 0x2ac02082970536 0x2242020c19f00ea) (w 0x78c02b40759736 0x2e841148203003a 0x2a1c0b789d90b6a 0x15e101822d0082)) (q (w 0x2b7a054c2031425 0x1d5a055c06d06f2 0x1d0c3a28765022a 0x4fc11480a900e2) (w 0x2a61168aa10272 0x2a206bc4cf149d 0x88406b80570082 0x29ac55f4057844a))))))) (q (q (q (q (q (q (w 0x10411480570153 0x5045d840578406 0x2b2c27f8a9281c7 0x2a4a088c1390282) (w 0x104101814114d6 0x15e02b89ab00ae 0x9644ca89fb1511 0x4564d58057056e)) (q (w 0x2a4c090c0711139 0x4fc5f1814104da 0x8b415b8259022a 0x48455f411580ae) (w 0x24dc26c41218282 0x4845d0413d89de 0x45402b82b704da 0x11c42254057845a))) (q (q (w 0x20442f9881c822b 0x5bc03880fe82af 0x17ac45c417b957e 0x5040bd818d9176) (w 0x65e5d08041183e 0x17ac4578a311185 0x10440f89eb046e 0x78c296894d0292)) (q (w 0x2564104820500ae 0x1c409686310c12 0xa0409082490ace 0x9b44f68abf02f6) (w 0x4fc09c81410152 0x65c5d08041056e 0x65e0f1894c82f7 0x68e01185b300b9)))) (q (q (q (w 0x6ee10182290151 0x2bb20bdc04102f6 0x1c5c3898927072e 0x1742ed85690406) (w 0xb74177856f0636 0x1044788141018a 0x12044b1847100ae 0x1f0c61640c582f6)) (q (w 0x2b7c50980ff0406 0x10406287f50282 0x316618817b0fea 0x314c18c80ab1425) (w 0x80c2a685e1150a 0x50425585690ac6 0x5ec4ba8041027e 0x7865238a1283ab))) (q (q (w 0x75606287f503a9 0x2684255897507c1 0x75409f84ab063e 0x3160bd87f5018a) (w 0x179c16d85a70bc1 0x7564ba854f0a9a 0x9e42b484bd11ed 0x7542f3850105e2)) (q (w 0x280460f85e30a9e 0x1454257802283df 0x178c2f3852d04f2 0x2a2a104c2250442) (w 0x13bc29684d916b6 0x29ec10485690ace 0x7c432a86570c12 0x1040f789d902de))))) (q (q (q (q (w 0x3142c3817b00ea 0x7be062896500e2 0x3232104c1d50bc5 0x8ae0f7817b0452) (w 0x4dc07f806d00b1 0x89c0ce89d902de 0x159c2a7822b0bce 0x1040f782290912)) (q (w 0x7be062858702f6 0x89e41785f31091 0x1b8c4b28ab716c5 0x5bc46c824300e2) (w 0x1b04174422b846e 0xed402e867d0742 0x15a2121c6410b6a 0x262c28082f111ee))) (q (q (w 0x114c11389950486 0x8ac4ec4243846e 0x2532115c5870486 0x8ac0ab824394fe) (w 0x1040f1856d097a 0x5ec0f7807500ae 0x16cc00e41ef818a 0xadc09d803c8457)) (q (w 0x1fe42f3827d0266 0x19d4493403d8456 0x2e9c35b865d0cde 0x16940b78713072e) (w 0x179c4ec805d174a 0x1fe42d885b3007a 0x89c02b804103c6 0x7bc01180c502f6)))) (q (q (q (w 0x27a4546403d962a 0x195c53d85b300ba 0xf4020807f03e2 0x2762062c16f044a) (w 0x2762062c0c5183e 0x1bac28a41ef983a 0x93e0b784af03e2 0x314011807f03de)) (q (w 0x1041128c1b0a5a 0xfb2062c075007a 0x179c2d2858f072e 0xb8454684ef0ad6) (w 0x25dc53d85b300ba 0x93c0f880230cae 0x10435489d902de 0x31403a803d00ae))) (q (q (w 0x14040f041ef82f6 0x10da0f0c1ef0082 0x75402e84530742 0x7b410185670b6a) (w 0x1bcc378865d0d82 0x756113832d0a2e 0x754320898b0411 0x89c03a803d0082)) (q (w 0x30c40f080c502f6 0x7560f781e503de 0x178c2298b0b086d 0x2e64320832d0046) (w 0x1d4503822705da 0x55a0f0c2210bce 0x177c2c8894d08f2 0x78c0f089d9095e)))))) (q (q (q (q (q (w 0x19544cf807500ae 0x8c020820303da 0x14b411085e705da 0x31401e807f03aa) (w 0x754296856702f6 0xa02062c03d00fe 0x284a0eac2b7027e 0xd8c101822915be)) (q (w 0x280a0f0c041007a 0x1fc07f802f0c9e 0x298c16283970f86 0x114c24285b3003a) (w 0x1042d282791542 0x31401e836300ae 0x7840ea817b132a 0x754062402f818a))) (q (q (w 0x7be646817a81ff 0xa5c40480f10549 0x20f441587990386 0x5ec02b81e3001e) (w 0x2d43c24209807a 0x155c07d82a51286 0x1c3205ac03d02f6 0x221c43f877b04ee)) (q (w 0x2d629680b51102 0x205c40a8bc7049d 0x1f0c09f80b5129a 0x11c424285db0412) (w 0x1040f181ef08a6 0x133401e836300ae 0x3140bd854f0a5a 0x784017802301fe)))) (q (q (q (w 0x196c4c78930816b 0xadc1018adf03da 0x4e423885ad023a 0x1042f184830bbe) (w 0x3140a0803d06c6 0x78c02b817b0486 0xbe58a802f016a 0x1caa01ec195093d)) (q (w 0x7c40f686df041a 0x97c5aa82b6816b 0x19f2062c9ab11ba 0x3fe07382930ca2) (w 0x316a08ec32f0e69 0x58446e417b8936 0x69a0cac16302ba 0xadc0a0826d1856))) (q (q (w 0x4420f0c9ab0406 0x78401789ab0082 0x16c409c865902de 0xbc1158adb1356) (w 0x16945b641118046 0x1a2c11b817a83c3 0x2a4a0bdcacb15b6 0x263c14881ef8282)) (q (w 0x10434582930cfa 0x44456d82371356 0x4fc09c832b005e 0xbc02b81e31356) (w 0x23aa017c02f023e 0x131c26085771866 0x96415b4041846e 0x303c59787ae80af))))) (q (q (q (q (w 0x47a088c3a1024e 0x14c455f41278376 0x6ee101811f0452 0x4b431989530a4d) (w 0x50455f80710376 0x14c413b8b3c8377 0x2e243458a93034e 0xa0c01781410272)) (q (w 0x90e5c48ada8413 0x288413680e1034d 0xbc1048243056e 0x2e242f887868413) (w 0x82601782090f16 0x16741768bcb12c5 0x743c38c970a86 0x1dd43c580630be2))) (q (q (w 0xbc0b1815f03c6 0x14042b7809880c7 0x258c06b89490df2 0xbb404cc471090a) (w 0x167429c82291226 0x58c0af81e30a86 0x38c0dd8209005e 0x38e0dd820903c6)) (q (w 0x3ac2f885891081 0x2620ddc50d1092 0x167429c82ed0282 0x57c0dd81e30a86) (w 0x207a04cc02f02c6 0x67c39b8209852e 0x4841168567024e 0x9dc2f588af1096)))) (q (q (q (w 0x5040544127812a 0x6ba0f4c1e903ce 0x15cc2e281d7040a 0xec11b8ab3103e) (w 0x2a1406d802300ba 0x189425583fb0b62 0x2afc096863311ca 0x9240dd81410242)) (q (w 0x5bc0c68557028a 0x49c2a2809504ee 0x49e0b181e9005e 0x301c30b86810561) (w 0xa640eb80e1040a 0x212c1248237103e 0x18c4316822d115e 0x2afc3d881e5025a))) (q (q (w 0x5140a081390242 0x5bc0c6816d02d2 0x8b411b8208835f 0x49c22981ae83af) (w 0x2542f5827703d2 0x1092093c09901c6 0x14ac276832505ba 0x4342e58577095a)) (q (w 0x38408888770792 0xa6c2da81d70f9a 0x18b44cf896f12ee 0x7643188633103e) (w 0x4e455f87af025a 0x5140b381e30282 0x5b40b48095005e 0x233c071816f031a))))))))) (q (q (q (q (q (q (q (q (w 0x49c45588470132 0x26407181e90ada 0x207c57782b6835f 0x158409c87af03b2) (w 0x26409388cf035e 0x102405f41af8ada 0x154194839b0d2a 0x1a43008575021a)) (q (w 0x21dc11c85cb0792 0x2884088812101c2 0x12c42da87cd04da 0x25bc3128977056e) (w 0x207c36c862d133e 0x18140aa86310c66 0x79c102812d03b2 0x2a455f87af0406))) (q (q (w 0x14340f181410272 0x2540a28249005e 0x5bc0c6816d02d2 0x15b44558847119e) (w 0x38c0d78055833e 0x6340f281270132 0x1a604c80e302de 0x16c401180550a49)) (q (w 0x1374017816f031a 0x1a42b1816f031a 0x1560718099024e 0x1a9a034c5b50039) (w 0x1abc361840b1242 0x12141d08acb0232 0x8c02e857108a6 0x16c42da8aa10bc2)))) (q (q (q (w 0x18c0af81e3018a 0x5bc32c806915b6 0x15602a811f01c6 0x87c0b785311525) (w 0x16c415b86590406 0x15414088dd1656 0x2b0c64b4063805e 0x26601781e30992)) (q (w 0x18c04c82211711 0x2462031c055005e 0x154031811f160e 0x307c08f4055805e) (w 0x5bc293406380aa 0x18cc4a98063031a 0x50455f8071025a 0x18e08f8055044a))) (q (q (w 0xe8421c8453136d 0x8c1e6857101f6 0x18c42da805d0b62 0x31ec56d815b025a) (w 0x154031807100d2 0x18c63d81ef005e 0x231a04cc02f00aa 0x4b4106863312aa)) (q (w 0x50454980710a62 0xd0c04c865902de 0xbc02a806318b2 0x5840804055827e) (w 0xe840e089b680c7 0x26639a863101f6 0xd6c4a484dd1295 0x265429c83df05b6))))) (q (q (q (q (w 0x26ac2a185e3044e 0x281c01780551742 0x26ac0178ba10a86 0x10ec32040a980aa) (w 0xa644cf80e10886 0x249c06b81bf0caa 0x114c1018221044a 0x78c2f18b890a72)) (q (w 0x67c05489d90a86 0x26ac4a583251496 0x2fe01780551742 0x1ab45c482ed0c21) (w 0x2e842a180a9017e 0xbe01780551356 0xbc022857f1355 0x55c187802280ab))) (q (q (w 0x17400e8ba514c6 0x1d0438085868153 0x11410d809b00da 0x3840358075005e) (w 0x55c02182991332 0x50c011811d010a 0xf5c32080a90b66 0x89c16d898b090e)) (q (w 0x86c1368bcd1712 0x266c12f8a050a9a 0x1142a785e7012e 0x15422989ab005e) (w 0xbc022821b0cce 0x266c12f85e11356 0x11402a854f0bce 0x2f0a021c9ab005e)))) (q (q (q (w 0x1ae0178045187e 0x5f4018803307f1 0xce01780450436 0x24840198c37127d) (w 0x4bc25785150de6 0x178401180e10782 0x1ac069822b0532 0x10c4ec802d033e)) (q (w 0x89c2f38a0504be 0x86c5c480751336 0x153c296802f008a 0x266c4fd89ab00aa) (w 0xbc02289ab0436 0x97c11583a88087 0x15615b80430bc2 0x53c3038b3b093d))) (q (q (w 0x44c06880cb0172 0x8b422385b30b46 0x3fc28f83d90046 0x178c2f0806d02f6) (w 0x6ec0ff8bab033e 0x2d2456d8acb0d16 0x7540778193031e 0x50409f82b70946)) (q (w 0x10c01780450272 0x15615b8c7900aa 0x18450f80cd13e1 0x28845a585090066) (w 0x66c06985b5055e 0xce12c802f008a 0xcc5e784e100d5 0x15a42b3819b029a)))))) (q (q (q (q (q (w 0x4e40a08bcd1712 0x12a415b813f13da 0x154238802f008a 0x2b8417640338086) (w 0x9c0a7406184be 0x754065819b0172 0x3440dd896300c2 0x2eac0fd85b3038a)) (q (w 0x11f425489ed03fe 0x114c4f98397032a 0x8b407481a702ce 0x2b6c11b80230226) (w 0x10f4319895304ce 0x2b2c02a84710ae2 0x4fc15b826d0272 0xcc021802f008a))) (q (q (w 0x278c2a88b24804f 0x9c06982970372 0x18cc4a98267045a 0xcc5658571087a) (w 0x15423e848108e2 0x9b409f813913da 0x10c0178045056e 0x7cc120803c804f)) (q (w 0x1b5c02f8acd03ea 0x86425185b30d5a 0x84c46e80d30b6a 0x9c10d8043041e) (w 0x15c2019c02f008a 0xf8c04c834f17da 0x18c44b7857713a6 0x8dc34588eb13a2)))) (q (q (q (w 0x2b2c2c885a70046 0x4e402f850503c2 0x84c46e813f0686 0x86c0198adb041e) (w 0x10c0178045004e 0x11c0608392807b 0x7340c0815502ca 0x41c2bc826b04ce)) (q (w 0x25644b789530526 0x211c3f088c70c5a 0x23ac4e886310c66 0x8dc56580410d16) (w 0x16442d280230272 0xd0c12482191526 0x83c10988dd027e 0x86c0198adb0086))) (q (q (w 0x14340178045004e 0x67c5bb4041807a 0x8dc04c829300ba 0x14c0b58164808f) (w 0xa3c13588ab039a 0x256401789d10526 0x23ac31989530c62 0x2441b1833480a7)) (q (w 0xb9c100835500ce 0x147408d80050016 0x163c05d80c9095a 0x14c0a4822d04c2) (w 0x196402e84eb0746 0x8c2d885b30a0e 0x18b44ac8a7b008e 0x18c43198397064a))))) (q (q (q (q (w 0x12a447582f30da2 0x177c2868249056a 0x6544b1847d08a6 0x4fc1a1803d0376) (w 0x2a4c107821311ba 0x121456580f10432 0x15c40198adb0bc2 0x86c02180411542)) (q (w 0x9e0178045004e 0x2c4a019c3a10fbd 0xbc022811f0436 0x7e4365403d804e) (w 0x1cc427810c8083 0x9c08f821b00da 0x245a021c02f008a 0xbac4da805d16ea))) (q (q (w 0x13440b9864b0c9a 0x14240c1803b006e 0x3ac1fd89e101b6 0x189404a803d00c6) (w 0x86c08685670ad2 0x9a40178045023e 0x10c096863312a6 0x9c5d08141157e)) (q (w 0x154c28f874a806f 0x59c0fd80370956 0x18cc4a9803d04d2 0x50455f8043025a) (w 0x86c5d085690ace 0x4340178045023e 0x9b44cd4037804e 0x47c0af80370077)))) (q (q (q (w 0x754013802f008a 0xbc022811f0436 0xde0138ba1007a 0x47c10d81d51741) (w 0xf40178045004e 0x63419d805c808f 0x163c2d883970b66 0x2f0c611851d0046)) (q (w 0x7ec12f8a05103e 0x9b41348167006e 0x18cc4a980471336 0x50455f8043025a) (w 0x9c08f821b1742 0x21da029c02f008a 0xcb42d885b5075e 0x286c2a9851705aa))) (q (q (w 0x14c0dc8bc501aa 0x59c0fd819f073a 0x57c4cd826d04d2 0x47c10d852d008e) (w 0x182401e802f008a 0x4b431989530c62 0x2e840a08abf0086 0x159c01b8363004e)) (q (w 0xbc022811f0436 0x9c5d0813f004e 0xbe4868044804f 0x1a5a01bc06d0d39) (w 0xf63f1891d1482 0xa6a021c2190ec9 0x9c3fe403d807a 0x14e13a8b0c808f))))))) (q (q (q (q (q (q (w 0x9c1d085931221 0x17e07a836a80ab 0x22c2030c07f1045 0x9c20b89bf149a) (w 0x1f0464487d680c7 0x31fc3bb827700c6 0x4ec626807f10c2 0x19e56f81370282)) (q (w 0x8a035c56d0b5d 0x15b425e40759282 0x2662b68246812b 0x170a04dc027094d) (w 0x9c2e340a9804e 0x2ee01385be8173 0x8a05fc0270b81 0xeec01140c18766))) (q (q (w 0x3262c58022818b 0x1752065c0270abd 0x15b42db40cd804e 0x3562b6824481a3) (w 0x1ab2071c3b70045 0x9c51540e98ada 0x3be01388b081d7 0x23ca078c02711d9)) (q (w 0x9c35c40f5804e 0x40601386fc81ff 0x17a2081c0270205 0x9c3974107804e) (w 0x44601388f8821b 0x1cea089c02711f5 0x9c36e4119804e 0x47601387bc8237)))) (q (q (q (w 0x243a08fc0271215 0x9c12b4121804e 0x5264e48022824f 0x241a0a6c56d0781) (w 0x16e40114157804e 0x59625c802282b7 0x2fea0b4c56d16f5 0x15b45fa416b8ada)) (q (w 0x5ee2b68b3682db 0xa82056c56d0159 0x15b45194183804e 0x6566328022831b) (w 0x255a0d7c0270545 0x9c38541bb804e 0x706013867a837f 0x25ea0e2c02706b1))) (q (q (w 0x9c06341cd804e 0x75e2b68b42818f 0x8a0ecc0270859 0x15b453f41e78b1a) (w 0x7be2b6849883d3 0x26b20fcc0271211 0x9c4dd4205804e 0x83e013841a8413)) (q (w 0xa7a10fc6e90045 0x15b41df4221804e 0x8ae2b68aee844f 0x18da120c56d0fed) (w 0x9c2fa4243804e 0x91e01389bc848b 0x1b1a127c02712d9 0x61c0114257804e))))) (q (q (q (q (w 0x96e01382fc830f 0x273a130c56d0e45 0x9c3294279804e 0xa3e2b6871e8503) (w 0x2792148c0271501 0x9fc0114293804e 0xa7e0138ac484ff 0x2ac2150c027137d)) (q (w 0x9c23b42a3804e 0xa9e0138a5a854b 0x8a157c027191d 0x1cf401142b19532) (w 0xb56013853a859f 0x43a16ccb830045 0x9c31c410f8ada 0xba6013842685cf))) (q (q (w 0xe2176c02706e5 0x9c2dd4039804e 0xaa601382a885e7 0x177211ac0270469) (w 0x66401142f78ada 0xa601380288333 0x8a013c027007d 0x15b4033402383c2)) (q (w 0x19e4a9810c807f 0xa6a0f0cc871131 0x3c217ec15b0e3a 0x12bc63342ff846e) (w 0x216442d83058232 0x96c61a85148617 0x221a12dc1190dde 0x2052186c8790806)))) (q (q (q (w 0x2efa187c81702ae 0x2d8c40a431989e2 0x8dc14f431d902e 0xfe40a68178853f) (w 0xc7e0cf8256829b 0x2cfc191c9770219 0xca60368046864f 0x15da195c9050231)) (q (w 0x6c4016426384c6 0x100c2d0432f82b2 0xcde0cf8304866b 0x4321a1c5930239) (w 0x165c44b434793ea 0xd3659681128697 0xd3e456840b0941 0x22b41a782a10941))) (q (q (w 0x58c0b0815d02da 0x310c29488e886a7 0x23941a9886b0b6a 0x5740b1816d021a) (w 0x32ea1a9c8ad02c2 0x23a41ff840704e2 0x20c43e784bf08ea 0x4444c688e509e2)) (q (w 0x43412681190c16 0xd3c29485a0849b 0x5e4621805d115a 0x5840ae835303ca) (w 0x13342658a9702c6 0xd3e26684cf0bbe 0x14a1a9c52f0609 0x23a433f85ef04a6)))))) (q (q (q (q (q (w 0x23944c684a5081a 0x5b4086811108ea 0x26543f388310f9e 0x22b40b1816102ba) (w 0x223461888a50722 0x72c1794053869e 0x182c2e88c610a2e 0x3bc1738609131a)) (q (w 0x44408c824d066a 0x21f461088a10a5e 0x32fc18186d5064a 0x310c02981790f8a) (w 0x20c43e784bf05a6 0x5840ae89950fce 0xe1c42b88ad02c6 0xd3c4468c31114a))) (q (q (w 0x1e94099878080a7 0x5b465f84c30542 0x223402981e50b6a 0x5744ca87e7069e) (w 0x14e456816302c2 0x25aa0aec20d1381 0xfb20b0c96908e6 0x58e0868977126e)) (q (w 0x11a0b6cb330241 0x17343af41cb96c2 0x93665a88ce841b 0x1caa169cafd0241) (w 0xbce36f8ab9072a 0xc0e089898f1309 0x2a1216dc05305b5 0x14c008434f80a6)))) (q (q (q (w 0xd560298b0e8023 0x1bea1acc0531269 0x14c35e435b80a6 0x87e029821e86cb) (w 0xf521b5c05314f9 0x14c006437380a6 0xe260298bf0801b 0x1a1c9c05310d1)) (q (w 0x14c2be400780a6 0xe6e10d884e80a7 0x21e21cfc5b511bd 0x39c07d87a1189e) (w 0x97c0918167034e 0x86c4088193187a 0x97e5f2899b04da 0x97c069c5b501a5))) (q (q (w 0x50c042871c8747 0x9645108c810216 0x2ca458f8c3d083a 0x2264417846510f2) (w 0x266c10d83a313f6 0x174119824e810b 0x13bc04b816705aa 0x225c2b48c3d0246)) (q (w 0xe8c4fd889904da 0x194042899b0436 0xb40ed8bc480cb 0x86c0c9825f0ace) (w 0x2f12016c0651336 0x14b419b408593f6 0x264c0cc8567163e 0x223c016832f010a))))) (q (q (q (q (w 0x20bc10d899b00ca 0xbdc0cc402d9122 0x3f409040659326 0x145c00b80070546) (w 0x59458f819f0e3a 0x23a42c8859b0b26 0x43408888e50c12 0x225c03288990e12)) (q (w 0xb4449882d105e 0x9b444782831122 0x1e15a832f056a 0x125444b4065856e) (w 0x40c37f888f0e12 0x98c47440979126 0x225c2c885ab0632 0x27d404b88030046))) (q (q (w 0x30f408688e514f6 0x2ea403282030426 0x22440168893000e 0x10d40904007911e) (w 0x8c40aa82ad08d2 0x1f2c1a8868d04ce 0x4344a9888b105a 0x145c0cf822a8047)) (q (w 0xc541e584fb0046 0x1fc40c488d5017e 0x182408688e50b26 0xadc13688930222) (w 0x1c2444c8891112e 0x8e00381e5005a 0x26cc1a682dd11ed 0x2ab45db804900de)))) (q (q (q (w 0x79404a85b500ba 0x19a42778311071e 0x80c10c80cb0eb2 0x40c4c786ff0046) (w 0x224c44587cb0226 0x34c0168709000e 0x23f41004007800e 0x9ac13681671752)) (q (w 0x4344a982371846 0x263c584885300da 0x39c3d081370226 0x1c4088121008e) (w 0x8c49b84208047 0x1bc42985830d56 0x1e8409b87591612 0x2bec07380f300da))) (q (q (w 0x4841048047131e 0x20b43e5805d0226 0xa12011c0071022 0x9bc0b985ff095e) (w 0x8dc611826b04e6 0x1bc2fe864702f2 0x4dc3be87590ab2 0x3dc07987a10266)) (q (w 0x1f2c090804711d6 0x263c408888b105a 0x182408689530226 0x78c44888930222) (w 0x1e011802d000e 0xf140528a790759 0x1f41708245069a 0x8e02381210092)))))))) (q (q (q (q (q (w 0xd5c06c8b6901b5 0xaf415f8a58805b 0xaf415c834c80cb 0x25c2da8824812f) (w 0x1961a38064812f 0x2f0440387351051 0xae42b2806d124a 0x19bc1348167057a)) (q (w 0x209431586b71242 0x13bc5dc874e814b 0x24141b684d500e6 0xae431586b30d42) (w 0x25c41b82bf0576 0x2960bc80a51042 0x9451a406580ca 0x19440381b917f2))) (q (q (w 0x9604b80a501d2 0x1fac0b7832b09b5 0xafc15c802500cb 0x1e4a012c097106e) (w 0x28d40dc80970436 0x20dc15f82b900ca 0x31cc41440a5812e 0x1e5c521835f0a12)) (q (w 0x1e4c4258133033e 0xaec10d8b890ad2 0x201c012826d012e 0x211a052c821014a) (w 0x94052877304ee 0x136c5e4836c804b 0x43408c8a7b0d42 0x86c15f82bb0572)))) (q (q (q (w 0x19404b8837004a 0x25c41b82bf0572 0x46453d80ce804b 0xafc15d82b9021a) (w 0x9441d8097106e 0x29ec5718846804b 0x20fc15f82b9021a 0x9604b8837004a)) (q (w 0x19603c80f90255 0x38a04bca5d0131 0x105c07740a5867e 0x9a40248af08197) (w 0x19bc5568bb704d6 0x1ad2067c0251242 0x34e012845708aa 0xb7417c810100b9))) (q (q (w 0x3f64d1805c81c7 0x9409685850251 0x135418480ba8247 0xe742f140bb89ea) (w 0x59601282de8257 0x56c3f184af063d 0x99c4c0812882b7 0x11c413c88928313)) (q (w 0x384090419388a6 0x21c4100c2810333 0x8ae0bc8cc11126 0x2322119c47305a5) (w 0x8cc115424f9996 0x8ae06281990896 0x1403a852104fd 0x314228822b0026))))) (q (q (q (w 0x1aa2119c00b0332 0x1d4119827f03ca 0x3141158013000a 0x402115c00b0332) (w 0x4545c9423386d2 0x1eac039895b1192 0x9663b0885d1032 0x1d8412c81351725)) (q (w 0x1eaa12cc85d0332 0x4ec12c425f8392 0x231a12cc0b7045a 0x9643c3822d01ea) (w 0x14b42ef81ee84b3 0x25bc22883250a26 0x46408884af0dde 0x8ac11685b5116a))) (w 0x66412c8a73117a 0x263816e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,128657894269024),(6,810744151738220686),(8,98967590600851),(10,107212048482320),(14,16980295867),(17,34458186293667916168052770),(18,67),(19,102265051545647),(20,571996610723209638123714052122),(21,1288155947734974523),(22,381132868187880381063252646382179784409094),(23,132506587578414),(24,96768768532615),(25,517963990765748253),(27,1035924132972249103),(28,1382802750310584181911351040286974821047517218),(29,16174669881),(30,932347938948333688),(31,113257415565327),(32,596758736424455115553405264077),(33,97318524092432),(34,1425454),(35,14),(37,114852565094406983399596124),(41,1085466478256726191),(42,4612231017210795745367),(43,12148170928),(44,71636492556932600411832456),(46,1753174),(47,104584702257691367991533587),(48,113262784274447),(49,139096341880857),(50,157236270325771),(51,311),(52,16980435131),(53,1135041810500321395),(58,7158178972145177116786),(64,1582191371073917348503010435743750),(65,113812943519879),(66,76171219020333935068840108),(67,579393721486876025016562384936),(69,1035941726299480203),(74,15705333875),(75,1139531664017473651),(76,98968060182643),(77,193520556802136),(78,10552798666439797186579),(80,8855473062466227134503),(82,8670956121173276180594),(83,544997684231733273),(84,1693419988130136120),(85,108861315211279),(86,9335133493862543491187),(87,12550594707),(88,14020088509751603503133),(90,91282754853966965561966606),(92,1693419987324829752),(93,113652235457531251960594505),(94,123709488062488),(95,1693419988130267192),(96,120410819158130),(98,120410684416114),(99,32989308600346),(100,14161436786),(101,66526963793945),(102,1711436585663037500),(103,15975393826022640369670),(104,15436791923),(105,2515308503280075556285756197109812),(106,102266662445171),(107,134702188298408),(110,207265659838520),(111,981897980947316763),(113,127007486173272),(116,15436898419),(117,13872496542212319518776),(118,1012671526458540489583735668770),(119,6510313560),(120,458802),(122,8120582169),(126,127007485706326),(127,3579082731499056414746),(128,5906292806),(129,413),(130,1080977172749623354),(131,432),(134,420),(135,116010557792371),(136,416),(137,428),(138,1139534415481421978),(140,424),(141,481935743771099215),(142,544999332425383961),(143,32438948806682),(144,26),(145,1824115085355114530),(146,940906974040123966614305194044),(147,517249969341432039186687935647780430217282),(148,2342938),(149,1139531665829879979),(150,2342926),(151,1085489020795371696),(152,16443408563),(158,13208918209298200059942),(164,986399381619105906),(166,8154433776309922652310),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,517972787932479526),(173,6899775918731273494602),(174,62129319567377),(176,1013430325769355419),(177,113808983646290),(178,2028456387322359838346022978994186),(180,9297807598024261525520),(181,9298239943588489093232),(182,14631256220),(185,10847144907794660253702),(188,1761394),(189,139104060080243),(190,126455112851590),(193,481918149437308975),(195,986391134476591218),(196,3758506010),(197,702630269064978460),(198,8302021239149329752179),(200,128104850071694),(201,871586261070430910127161606231),(202,990912327095312498),(203,1053945129088679983),(204,155),(208,7895891089861858680847),(209,933974),(211,3758407706),(213,2170465435547780508135207559380998),(214,163425616307353245215308726278),(215,517972787932512298),(217,83572547854352),(221,26391433527334),(223,436899197540294685),(224,53332421574685),(225,1053937981860438154),(226,63140865388219903370051416335550316610),(227,1053944579064422538),(228,68723436568605),(229,1695942),(230,647215),(232,34714767393885933500583382057903757640672481845282),(234,123707139162280),(235,102816418185331),(236,2515318406800869481699318296150082),(238,12618554814706702016582),(239,130302598029450),(240,1135030261601239129),(242,1892466),(243,623994324019964650324212531314),(244,139104395567219),(245,11142090152090762821673),(247,916151800253308249208303517746),(251,8855419019270228926506),(252,66527433523256),(256,120403033522263),(258,113262181187631),(260,745531),(262,1288158145952956463),(263,56628003291150),(271,842269348861263986),(272,981897980947857467),(275,579422134970316159343226077299),(277,1080984316958097520),(281,48384350740495),(282,309519165923802810023391125538),(285,11289920815357093109778),(287,72544035688041542733979695),(288,134702188085363),(289,5301813265),(290,56630755123279),(291,6107144206),(294,1135030265761988697),(295,72543629796624279012343920),(298,1819518574713471015),(299,58830449360938),(300,72543629778625825099374704),(301,69521277926230652866912298),(303,8855139785649447985202),(304,76473413370052224239362163),(305,604187282801084732372518330480),(316,1585333595798208599),(319,8338874180054748971122),(320,986372987299758167),(326,102815948423283),(327,8855504637148823773299),(328,213006),(329,63779392602162),(335,517972784979501082),(336,66528238829593),(337,123155503644722),(338,1008926173499719770),(339,1010265462141132823407404638274),(340,309517352276665844811470069794),(343,7464550728467797728579036809797680),(344,102816485163122),(345,896306371617738378730550288463),(355,129205704024239),(356,14794739153262386675778),(358,1035948325181448397),(359,102816485294194),(363,8892384612299277197510),(364,581890458266250536891381235826),(365,116561924391106),(371,123315045795672343192469570),(372,113806702108714),(373,12027736546106405347334),(374,745491),(377,8855473106449846362151),(379,9335133493862879035507),(382,7158178969947227603058),(383,7718002744),(384,1035941177416278150),(385,119859250855983),(386,517973337956999210),(389,70730646877534465519370282),(390,1008926169338945623),(391,70730646787462470421659686),(396,108203325485551235583762470),(398,886435798775119739300476305455),(401,343),(403,63228026224727),(404,143),(407,1035930730445004973),(408,11143121552821555945489),(409,1486237360290619402),(410,4464621029226963460152),(412,1135039055814991951),(413,463918595878543377),(414,15237537589268316872760),(417,4612231017210057474073),(420,8634062630277010899082),(421,1135030266030391389),(422,5839142982),(423,1013429227600052418),(425,4612203994514123972650),(426,98967926202503),(428,8043622688235273388188),(429,98967590625448),(432,157236672815133),(434,8670983144970735247554),(437,1013431426891710658),(438,1504245711217672206),(441,132503232192683),(442,113813011087375),(450,29058596902),(452,8892285518812213018793),(453,8670987648569691291822),(457,5132043903511798943817614314750094),(460,2028466291749516060052333485178886),(461,132505044115598),(462,130305953980587),(463,1008924524232360025),(467,2454456318477612327340726353674269),(472,1058448728716075162),(478,123314123386405015691821122),(488,16617236399593237087901235419493253126),(499,1080987069697179706),(501,188022394642502),(519,1080987069697106095),(522,123314123386405014953541657),(529,3481903),(544,916151799441246122774821748752),(548,1135026965348057115),(561,123315045737123898500644930),(565,2515266406971510306941989988876316),(570,544999334170386520),(575,1085463728604979342),(580,16175136913),(585,282270278373146871828672757766),(590,76171219020333936545431694),(600,194620672491619),(602,194621209395299),(609,68725987016733),(612,124806650757288),(635,1612355193965133865),(636,2535600816102142132265419658395682),(645,1080992017096761486),(670,8892380108696830992557),(671,14351864159359312551942),(675,1085496717980688557),(677,117270416639030957860732957),(680,1080994218401956012),(681,1135037413930541228),(682,9298240006267967209642),(705,15089733922307694616582),(720,544997684231733304),(734,14161502355),(743,120409073991837),(764,14351864145614343323654),(765,120410415939723),(766,14499438098204019736582),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(771,932341891634348167),(772,3416427),(775,3547451),(781,129205167055002),(786,3449113),(787,3514649),(788,3547417),(791,3383583),(798,3187043),(799,59485062437019639940397353020015870024),(814,3547439),(815,3186995),(818,1612345298024603689),(820,131956429406352),(823,3547447),(827,19194306647),(831,14020088512500852293692),(833,623994323983093688972834766890),(835,1035908187906162790),(836,9298240006267967332527),(840,1080944184179867760),(841,702641815480746012),(842,15052993570294320398402),(843,80273610948728),(845,1053922586415644778),(846,1035924132972314758),(849,3514703),(850,896312544523829383),(851,157240632737883),(852,15705358563),(856,15637807273),(864,3514715),(866,856730677555863171585989828686),(869,130307229155533),(871,3514721),(874,68725987041368),(880,120960977551507),(882,222108463186019),(886,1693419988130209817),(887,3481963),(897,1085463728806281351),(899,896344759624742151614636867626),(900,9298240005718076661856),(903,1080983769819512859),(904,16174686254),(906,19193782319),(909,101716906541213),(910,7158178969948368552070),(917,1080990361922691111),(920,39879294322437406574149104038595362856),(921,19193929742),(922,19193880635),(923,30225580726323877744304167),(937,1135030266030686301),(969,1049465168827113642),(974,12987070844371909402653),(988,837749804301860922),(996,981864992377716826),(1009,12550750355),(1014,118211392708743),(1015,1414199006430928938),(1016,563016481593196636),(1017,14942159963120948363279),(1018,1597518),(1021,873796744135131270),(1025,1139544862251368620),(1026,102816082509963),(1063,1085481321462358158),(1064,9298140911124588765262),(1102,3758505998),(1129,131955220742241),(1131,1360149213027319825),(1136,1053943479552794762),(1137,783720353071489158),(1138,3449209),(1139,1008908577555570715),(1140,13872496542763753201720),(1141,19193618461),(1143,1035947773545725979),(1150,1053956124741828779),(1151,1135039612953886924),(1152,1080990364070625377),(1153,594245071879327059109264850984),(1154,3481959),(1162,1540344885570887762),(1168,3547423),(1169,8670987639222433071242),(1171,1360143715536330794),(1172,12550619179),(1174,247607957310045204831870730246),(1175,12550750235),(1177,563016481593065532),(1179,13892698183),(1180,13892116495),(1182,563012083009732650),(1191,963850593868234838),(1193,3449143),(1198,1134987379708313724),(1199,1008886590141939808),(1203,2028471242300489109506482273075206),(1208,170432422789145),(1209,157244794028188),(1214,8634112156672665083962),(1218,1288149352678817839),(1219,1288155949748682854),(1220,1585335794821431325),(1223,3514655),(1224,14315123807345938333762),(1225,1139513522478481561),(1229,16174743727),(1230,9298140877039728304144),(1233,127008023109774),(1249,13208413754460270542886),(1253,1396143375430017039),(1254,1396218699157168166),(1256,66523809136665),(1258,1080983767806246939),(1261,130304208887976),(1262,1035930179346415643),(1263,1540287703248683087),(1264,132505715417264),(1267,127007485706375),(1268,16174678121),(1271,1630414672786972770),(1274,3449203),(1275,1507377),(1276,132502963200105),(1278,118211392684167),(1279,981863891188064346),(1281,1035947767102824487),(1282,132503299317935),(1284,1585335794821455960),(1286,12550750259),(1288,1135039612953886941),(1291,19193782289),(1293,1135037413930401964),(1296,102816753819802),(1303,61149599567608196705159238151102537776),(1306,16175136943),(1307,113810661818503),(1308,932341891634372743),(1310,8633913992245169733770),(1322,990912328639144083),(1328,986406529451647123),(1330,14698438810),(1334,4464634536726975143992),(1335,9298086821201158496334),(1336,139103322202328),(1337,1058466323049865370),(1341,3449191),(1358,129207314800838),(1362,96218677125262),(1363,563013732679901244),(1364,1080962878159519856),(1365,120410617782426),(1366,19193847834),(1369,544983389170769934),(1371,16174424169),(1372,1035951066040360999),(1374,9298244509316563935374),(1384,1049465171377447046),(1385,13651113095330943262770),(1388,8855446074956612452486),(1391,113259361722383),(1393,13208413754460270772294),(1394,1008919575893254240),(1396,1053908291220725859),(1397,93469629595694),(1401,20805214246),(1403,927843788289327131),(1405,3514711),(1406,1080966175620202523),(1407,118211392954503),(1408,139104395993293),(1410,1080977167783157775),(1414,2535581007851665260734022372622370),(1416,129205167038618),(1419,66195846802871445708161179),(1420,9298240006267967611082),(1421,76171182131347190535807180),(1422,466993),(1423,873801143859667114),(1433,119859250954267),(1442,157235464757274),(1443,1612416766616059942),(1447,1135026963334570077),(1448,1080983771161567322),(1449,1288115264999251996),(1452,11142315362309506465839),(1455,990912328974688403),(1457,13208386729564038815791),(1459,126456253702278),(1461,120410416398475),(1462,1139544862251368629),(1463,120410080764051),(1464,792729753027223687),(1465,1080992563093913697),(1468,792726452680319022),(1470,106665178685613),(1472,1135039612953886923),(1475,1080943082922696719),(1476,139104396075184),(1478,1058470170803527855),(1480,4612231017211466883163),(1482,132506721837225),(1483,235851150450770),(1484,9335137989217176010933),(1490,123159664853081),(1491,188022394642514),(1492,12349464749),(1495,9298167934925336166493),(1496,1080963428250927248),(1497,1053939631262097546),(1499,19193847822),(1503,13208386729564038815782),(1504,129207314800782),(1506,76171219020333934464827560),(1507,927843781712404495),(1508,96768767614991),(1514,1135033558256984169),(1517,13355924648408021327914),(1518,1035945026109628550),(1519,129207314800775),(1523,128103306305670),(1540,15089733908563463725062),(1541,990912328102273181),(1542,1085463728873414798),(1547,120410617364555),(1548,837755302261776400),(1551,16175128745),(1553,170432020308024),(1558,1035941169227751463),(1563,19194306586),(1569,1035926881885814886),(1570,1630433370859986986),(1571,126451890642983),(1581,157234122432526),(1588,1058466873409659027),(1596,139102986379445),(1600,120409074057373),(1601,119859250659355),(1605,9298240005716868702286),(1609,9298140877040802078813),(1616,1035941171577012321),(1619,581900130890490747562029564038),(1620,8670978641366073737294),(1621,86447494243329625943932975),(1623,1008923976758140986),(1632,1080987070233444441),(1633,8633913992243559088167),(1635,76171182131347190535807123),(1637,1139531116342124698),(1640,203417369329699),(1642,109412029908202684592807978),(1654,6826088033725415800972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac12a81710c01 0xa02137c02504ce 0x21c423988931982 0x97e225881904be) (w 0x35412f8b6d1191 0x66412c8a73045a 0x356131822b016e 0x9b409f8cc10151)) (q (w 0x5ac07a88e10f0e 0x1c64115800b118e 0x56c45a85b50206 0x66453988bd0536) (w 0xdbc35884ec81eb 0x966109817703fe 0xc9412c815b1169 0x2df4554815b917a))) (q (q (w 0x8b414785df01ea 0x11441928aab0026 0x29cc04a80d5047a 0x3d611580b70332) (w 0x96614d839d0bbd 0x1140cf8b05041d 0x2c4412c86890aaa 0x8ac2da88b501d2)) (q (w 0x2c07a834908a2 0x96606a8199016e 0x44c4c78b05176d 0x2c1a481b9008a) (w 0x66414d8199016e 0x96443880d501ea 0x11441cb891481ab 0x330212ccafb0332)))) (q (q (q (w 0x10fc5d383fb0956 0xde212fc871072e 0x3302131c98f0cee 0xb7417883eb06d6) (w 0x96412f8a5504c6 0x96657d88710026 0xee4438839702c5 0x93a0b1c04700da)) (q (w 0x228c3ec8afd0552 0x8dc14f80251032 0x29cc45e822b008a 0x93e40c819902c6) (w 0x4cc3c38277118d 0x97e40c822b05fe 0x263c0cf803718b5 0x231a01bc113023e))) (q (q (w 0x2324364844b0326 0x21c455681c90c5e 0x206411b80370b6a 0x1412f8afd0f56) (w 0x93c115819902c6 0x3d40ad80d6806f 0x11441158a73012a 0x4c5be819902c6)) (q (w 0xdc0cc8299006e 0x1cac4e681ae81af 0xc9445e8259116a 0x44c022803708a2) (w 0x29cc06b810d12a6 0x35e115819902c6 0x22d4257892904ad 0x114419280d70b6a))))) (q (q (q (q (w 0x58c53988bd006e 0x1aa01bc22b0332 0x8ac52a83df003a 0x1ae11e80d5016e) (w 0x1ac5af83df0261 0x1ae0cc829901aa 0x1d8206ac4af1179 0x23ac50b87ab026e)) (q (w 0xdc42e8113131e 0x48201bc06b1032 0x1ae01b813913aa 0x2824128831101a5) (w 0x1b2405480b90136 0x624319862f11ca 0x940d540a98252 0x35e012860081a7))) (q (q (w 0x11aa07ac0250c05 0x94164411f804a 0x56e01289908263 0x17e20b1c0250d29) (w 0x942fe4193804a 0x49e01281268357 0x13e20d7c0251619 0x942c141c9804a)) (q (w 0x6b601281ac8457 0x30220e8c02503a1 0x94231424f804a 0x97e01287f284b3) (w 0x14fa131c0251259 0x9439b4273804a 0x60128000850b 0xe9a0e2c0250389)))) (q (q (q (w 0x94249428f804a 0x76601281d8855b 0xf4215ac0250829 0x941de42b9804a) (w 0x20601280808577 0xb9a153c025054d 0x9411a42bd804a 0xe60128038846b)) (q (w 0x8a154c0250551 0x940164023804a 0x1cac1c28106804b 0x155c517402d808a) (w 0x8861418220857f 0x2daa02dc05b0bf5 0xb261a0845107ea 0xdc416e834d00b9))) (q (q (w 0xd0422883970592 0x31a4653405b80b6 0x1b8402d815300b6 0x8e40c9815a8593) (w 0x6b2075c26701d6 0xcb45ed8513039e 0x44c2b98b9682b7 0x6b613b82a101e2)) (q (w 0x73e183835712cd 0x2ab407780490042 0x2bec5d3898f0e66 0x8cc02342a18226) (w 0xb4e1918ba68467 0xae216ac209110d 0x26c189801908ae 0x189c36780db01b2)))))) (q (q (q (q (q (w 0x99c0c480490cda 0x3e401242b9913a 0x4a4399809b0032 0x189c4c786cf01b6) (w 0x115c2b980fe8033 0x64c098823b01f2 0x30c30f86210cbe 0xc5c00d809f07a6)) (q (w 0x27e12880db01b2 0x115c18880eb0559 0x1ccc04d80f9003e 0x18a431786d30252) (w 0x9a4128809f0c46 0x1c8433686ed0172 0x6620b82b90032 0x27e43082770eed))) (q (q (w 0xb22061c1930bfd 0x13b206ccbdf067e 0x19c13540eb8a16 0x4c611b816701ff) (w 0x28f40ff85610a45 0xb0416580eb09da 0x53c0a981310586 0x242075c7b903ca)) (q (w 0x212413b87750276 0xb041b880671846 0x53c07587b90586 0x19c49181c680cf) (w 0x7940a782c302a6 0x664532406780d2 0x4cc34940eb829e 0x100c1a181c10eea)))) (q (q (q (w 0x7944a788490742 0x1f240a7895f0b6a 0x4c6033895d01d6 0xe841a1813f0ee9) (w 0x16d44a788490f92 0x3ac0a7806712ba 0xc12033c1e50262 0x18402240398072)) (q (w 0x83a098c045041e 0xb040cf813106ea 0xb0c02280670d0e 0x1fd40a74131829e) (w 0x5f40c782b68327 0x1d44036821903fe 0x19c098819300e6 0x5845324067829e))) (q (q (w 0x19e03380468263 0xdb20a7c23713a1 0x5520b0c07d05ca 0x2ae407f417d84be) (w 0x63e0d5869881ff 0x62e3d8818b0f55 0x1fc20c9c2ab1265 0x27a40fc41c788ce)) (q (w 0x94604480448477 0xde210ec21d0089 0x9d405f42c981c6 0x10340e280870392) (w 0x130c05884670826 0x1c6444f87d50b26 0x119c0c981030e52 0x64e09987a8810f))))) (q (q (q (q (w 0x21e46088c3010e 0x264c0568373056d 0x7260bd81d703b6 0xe54022821b1179) (w 0x4ec101875f0662 0x205c0e4827d056e 0x197409987a906c2 0x5e404381071242)) (q (w 0x22040e08192810f 0x70620188c08327 0x804043886f0326 0x21c0e0886e8327) (w 0x21c0c9886e8383 0x105c46040878382 0x8aa0c9c0870f0a 0x330c13541c180fa))) (q (q (w 0x41c023866f00da 0x22f42778a348393 0x230413b838703f2 0x216c0c980870f0a) (w 0x8645b941d780b6 0xa8408041f98436 0x168411d88bc8203 0x230413b88b303f2)) (q (w 0x16d40c980870f0a 0x3840a7881684fb 0x16442f088c2829f 0x21c3c2811d0686) (w 0xa423387a8823b 0x53c00e81091186 0x4741cb844b01c2 0x9f443782770946)))) (q (q (q (w 0x64c46081e5012a 0x1b22014c0870f0a 0x114c04d8a6d067a 0x9dc0c981e50052) (w 0x1e1413e886f1182 0x14f447e4029810e 0x2f1204ac5690f26 0x61c5be869b1472)) (q (w 0x216c0688095003a 0x7e419a8245117a 0x9f443780291166 0x9dc0eb8193107a) (w 0xa604387851182 0x1e1446082770475 0x22f410d88bd010e 0x1ea409b875f072a))) (q (q (w 0xa444080ef08b6 0x8dc05440298326 0x1f5400c82b901f6 0x230420b8277113e) (w 0x47a054c0870f0a 0xf3c18883570ba2 0x1b2437680b90136 0x18cc31780c711ca)) (q (w 0x6240d38129050a 0x9205cc41704ee 0x36c134809b0036 0x18bc31289530d92) (w 0x6e20b82770c66 0x3dc00d81370419 0x11444f87d50172 0x2a43d488c10052))))))) (q (q (q (q (q (q (w 0x200dc0870f0a 0x1ec313898f013a 0x99c44e866d0092 0x205c640822d13a2) (w 0xa402287d50036 0x1e14460841704ee 0x2a444087a9010e 0x130c03188c28003)) (q (w 0x1e1400088c1082e 0x840ab4001810e 0x14412b401b803e 0x6140f54025809e) (w 0x13e5be80448053 0x1b12028c1b10089 0x102c16a406380e6 0x26e23d87a0810f))) (q (q (w 0x21e204ec61b0089 0xc9c3e3887b0202 0x21543df81ce8153 0x124010823301de) (w 0x2bec5d38121008e 0x2bec42983eb0226 0x216205cc113048a 0x11205cc0b90466)) (q (w 0x35c32540c7971a 0x239c43c40db82e6 0x1e407b82908203 0x9d40b986470356) (w 0x19bc11b8c2304d6 0xe54040411d820e 0x53e108832e823f 0x55e0a3814503e1)))) (q (q (q (w 0x21820b9c40303b1 0x21820c3c38704f2 0x1f840c4c8b90046 0x1b6205cc0b90806) (w 0x11207ac4b501ea 0x3e41cc419383fa 0x6ae20181be834f 0x231a0d8c5b5195d)) (q (w 0xa9a0c3c279030e 0xdf41c08163081a 0x11c0e08120837f 0x73e20182008383) (w 0x96c18541d780ba 0x103420981c483b3 0x40c39484590daa 0x69429b8514838b))) (q (q (w 0x7e60ff804483d7 0x45608a8ccb0f41 0x11204dc4710135 0x2af424e420d95fe) (w 0x131c26280cc8423 0x3140468696819b 0x8ce02d8a731782 0xe6211dc07d0259)) (q (w 0x113212dc38306fe 0x24f43f242759632 0x9e60a3814b0faa 0x9f602480f3023d) (w 0x36a110c1410441 0x81206dc181028a 0x28245a841818272 0x25cc09b8756840b))))) (q (q (q (q (w 0x1c02242858e6a 0x22240e081be8543 0x82444387c710f6 0x10a0dfc1030d92) (w 0x59c0a281ff023a 0x1f4079804504d6 0x7344a9806d00e6 0x8dc08680470242)) (q (w 0x4ec3b8404389a2 0x7fc0b3826904ee 0x1cc022874d0432 0x11c0e6895300da) (w 0x10e021881d021a 0x3c457b8133013d 0x10c40582370242 0x36c135404383ca))) (q (q (w 0x36e11b8c2301e6 0x48408084030151 0x24dc0ee411d80ba 0x268c02e811d026a) (w 0x2bec0368b331906 0x10c08980470242 0x10c17c81ca823b 0x25c409f8770826b)) (q (w 0x28f411b8167103a 0x1b45e080070392 0x16c086804712a6 0x38e07181ca8383) (w 0x2f040e482370362 0x128c02d804700da 0x6c608e80430382 0x39c15181330f41)))) (q (q (q (w 0x6820e0c811046e 0x7041648141027e 0x10c023812100da 0x6860d88045026a) (w 0x97c129867304f5 0x6a43f081830052 0x101411b8c2301e6 0x128c02e8caf0806)) (q (w 0x1b45e0800101c6 0x11c09089530cba 0x4d4021810d020e 0x6840d88045023a) (w 0x73c40e404383ca 0x9dc06e86ec823b 0x221c3bd88890b26 0x4d609c8b3281bb))) (q (q (w 0x60e1a683a10619 0x99a0d0c5910525 0x444841b184da 0x70623d85e28003) (w 0x1e9c46b81370eb9 0x9ac073872b02de 0x40d48237053e 0x41c32e810d12a6)) (q (w 0x280c13542538086 0x226c11a88ba84cf 0x98c06688ae846b 0x82c103826b050e) (w 0x9e411a8b5902de 0x101413d40cd81ee 0xa43f78673046b 0x232412f8281039e)))))) (q (q (q (q (q (w 0x3343ec8893005a 0x40c39480010352 0x183c32e810d12a6 0x2ab407980e1020e) (w 0x44c4c78bb700f6 0x31142264029808a 0x98a016c47b0382 0x2bf4066c20b040e)) (q (w 0x1e8c5ac816f04d6 0x1ec014802d0f4e 0x2edc47580e101ee 0x17400081a9155a) (w 0x263c022825302f2 0x197408689530226 0x10c0888609020e 0x82e55681a28053))) (q (q (w 0x21ec135807b0199 0x1c3c5ac816f041e 0x6a447780fb01ee 0x41c32e810d12a6) (w 0x10c089898f0416 0xa402282530002 0xdec352869c8053 0x14cc0d2830484a7)) (q (w 0x36c257857704aa 0x308c135801f01ae 0x254c0f18279008e 0x3cc07b810d13ea) (w 0x9bc2bb401f846e 0x1f6446484af03d6 0x254c11b801f116a 0x444304810d13ea)))) (q (q (q (w 0x7e07980f70086 0x49a06dc0431171 0xc942268453071a 0x1ca449e85170982) (w 0x14bc08886090206 0x6941378aa683d7 0x254c0f5828b0512 0x73c07980f7021a)) (q (w 0x93407082810802 0x1c140800104f2 0xa0406d8cc101c2 0x7c0bc805d039e) (w 0x38401480070002 0xa241998516803f 0x1a7c12c8125070e 0x44430481030e52))) (q (q (w 0xa1206dc52f10f6 0x36c115804700de 0x1c3c22487c70722 0x407d80f7003e) (w 0x44c4c78029000e 0x4dc480401f8242 0x9ba06dc04313ba 0x1e3c1928519034a)) (q (w 0x15dc1cb8ccb08a2 0x254c11b84af0af6 0x444304810d13ea 0x3ec011827c824b) (w 0xa2c01687ae834b 0x4344a9817104d6 0x7ae07081110c12 0x51e0a3802d0f1d))))) (q (q (q (q (w 0x2edc0e781eb0349 0x263c092817900ba 0x51c07980f70226 0x44430480e101ce) (w 0x56438d8ba8824b 0x11341ae855102be 0x49457e847b0382 0x36e07081e301b6)) (q (w 0x1c3c599813713fd 0x48407d80db024b 0xa40038001003e 0x9d419f8ca0803f) (w 0xa645a80e101d2 0x22e40eb80a51941 0xe5c0d040a58086 0x11ec66580db8bc2))) (q (q (w 0x38405282370052 0x10c47789dd116a 0xa600f8043111e 0x39c0c581370cd1) (w 0x3a40708275067e 0x372052c01f0086 0x3ec0528b330266 0x73c11980b8814b)) (q (w 0x376021817900ba 0x12d4209840d0c7d 0x6fc11586d9057a 0x21ec3e3810d14f6) (w 0x51e278838d01f6 0x5c402380211385 0xaf2010c10d14f6 0x8411581470576)))) (q (q (q (w 0x1f1c43d8c83071a 0x143406e870f0892 0x29401480fb01c2 0x103c0ff40a5803e) (w 0x9ac03681671782 0x8dc0868953008e 0x49607d8125003e 0x1c3c43d81731905)) (q (w 0x4940bc805d01ba 0x38400f80a50b92 0x2b92052c02901f6 0x38413a833f026e) (w 0x37607387a11126 0x37404d80db0229 0x39c07080e9046e 0x8c0368ca88137))) (q (q (w 0x26c0bc805d176e 0x1f2c0808113131e 0x3ec00f8043014a 0x9aa014c1210052) (w 0xe2c04dc1cd185a 0x4344a98045003e 0x8dc02180e90052 0x11407d8266814b)) (q (w 0x8dc021810d12a6 0x29601480a50242 0x33614580cd124d 0x26c42c885510ba) (w 0x734036807b1782 0x4344a980f7008e 0x263c10581070cba 0x1ec06640db8226)))))))) (q (q (q (q (q (q (q (w 0x280c43d804704d6 0x3ec07b88ef0e1e 0x41c32e810d12a6 0x52c07a40cd8086) (w 0x36c066820a81bb 0x263c022801f014a 0x7e02180290226 0xa60b3803b04d1)) (q (w 0x254c023806d03fe 0xee00f821b021a 0x256021821b0129 0x11fa052c9f90609) (w 0x11c4a9806d0052 0x2244274029821a 0xaa401688ba8113 0x280c0b7889b13ba))) (q (q (w 0x38407d826b028a 0x254c0d4829f046e 0x10c0888609021a 0x1740e78764805b) (w 0x11c4c2807102f2 0x1140168113131e 0x73c3388234819b 0x9cc0c2805d0402)) (q (w 0x2d640bc822f04d2 0x37c04d8c2d0f7e 0x1974086895310b2 0x44c4c78715020e) (w 0x10c016804700f6 0x159c29682e881b7 0x82c11481a901b6 0x44c4c7802d019a)))) (q (q (q (w 0x7c000803b008a 0x11c5e4826a805b 0x8dc01dc10d12a6 0x2e2066c01f0436) (w 0x11c02e806d109e 0x7c10d80cd02f2 0x33609080fb0086 0x26c135838b1405)) (q (w 0x3ec0868953008a 0xb4090823701d2 0x135a04dc043019a 0x23bc5018757156e) (w 0x10c5e080b881b7 0x36c023806d00ba 0x29ec03d807101ba 0x1434021810d008e))) (q (q (w 0x3ec07b80f302f2 0xb4066809b008a 0xea016c121003e 0x3fc022409b8436) (w 0xb411b80430136 0x4dc3ac401f803e 0x1c023804500e2 0x1e01680e70f42)) (q (w 0x29cc03683971565 0x17412288531782 0x5e43be8897174a 0x1c021888f0266) (w 0x38407381010f42 0x1e090801f005a 0x8e408f401f87ce 0x78c3db805b0392))))) (q (q (q (q (w 0x11c00d897d004a 0xb61b18815102e 0xb440782ed023d 0x11c00d801f06c6) (w 0x20543db897d004a 0x206402188171022 0x17200fc1e3000e 0x1c4088179023a)) (q (w 0xe340108126804b 0x1b5422c83910102 0x40c394852f072a 0x1740b9881c8043) (w 0x203c176802102f2 0x1240828363004a 0x1edc409801f008e 0x205c0218811102a))) (q (q (w 0x4840f180071032 0x861a98038803f 0x1ec11c823101a5 0x4344a9804704d6) (w 0xc7418784f30042 0x29ec40b87b71026 0x10c40a816f021a 0x9612582ac8043)) (q (w 0x9ac134807b00ee 0x84016c121008e 0x205400f804502de 0x2064021810d12a6) (w 0x5bc016401f800e 0x1c0868953102a 0x9413440218086 0x1d340b3806f004b)))) (q (q (q (w 0x1b4024802903fe 0x86c09080470076 0x4344a98021008a 0x1d32010c01f000e) (w 0xc7403884ef0912 0x2945df40298086 0x7fc0fe8167033e 0x1b401480450436)) (q (w 0x205c40a8021008e 0x10c003810d14f6 0x94135401f803e 0x86024816f00f6) (w 0x20543db8171023d 0x78c00388110086 0xe5409d874c804b 0xa600388191022))) (q (q (w 0xb63b882771039 0x206401282690052 0xd8c024810d12a6 0x7c5e0880f05da) (w 0x1c023806d0242 0xa609d802c804b 0x1140b7830304d2 0x7c40a8bc1004a)) (q (w 0x11c036810d12a6 0x1c1f38043000e 0x11c036839a803f 0xa43a64025803e) (w 0x9a4012880b142e 0x7c10d81ff02ce 0x4344a98113131e 0x96003804700da)))))) (q (q (q (q (q (w 0x1c43a6813d0911 0x94022816f178e 0x43453d804700da 0x7c0038043102a) (w 0x4a4010812c800f 0x25ca00fc9210cde 0x11c0368bc10272 0x86089898f000e)) (q (w 0x285c012c1410e99 0x263c01080299016 0x2c6a010c0070226 0xcfc2918a710d96) (w 0xb41b280d0805b 0x10c07480070262 0x48409a8006805b 0x2f02016c02d0073))) (q (q (w 0x4fc00340498652 0x1dec04380a68103 0x82438788ef1906 0x124040805d0242) (w 0xb4010804302f2 0x4e45a9879a805b 0x263c11b803b0432 0xee09080e70226)) (q (w 0x1260038181008a 0x261c3cd878f0045 0x39c0bc805d0272 0x10c0898121131e) (w 0x1260248007085e 0xb40248221000d 0x4e400340218042 0xc6c51a808e805b)))) (q (q (q (w 0x2a7406c836b0282 0x20602d8bdf1782 0x202c02380730049 0x8400381310102) (w 0x8409880810092 0x8c0d14021800e 0x964cd80448047 0x27ba010c0210071)) (q (w 0xb740aa837b0a66 0xab44be830f0cca 0x5043a6806f01ae 0x28f40b382690496) (w 0x11c05180e500da 0x19bc02d81c90242 0x18240868a7b020e 0x1edc40980070222))) (q (q (w 0x8440b8043102a 0x206401687950052 0xa60038113131e 0x28f43d7816712e1) (w 0x11c475806d0ed2 0x41c3378113131e 0x1c09f805b0042 0x8a01cc02d0052)) (q (w 0xec0158af70f1e 0x263c217812111d6 0xa400380430226 0x9a011c039005a) (w 0x114003802d0282 0x252011c023004f 0x8601180270042 0x48457b8a171831))))) (q (q (q (q (w 0x840a08113131e 0x9a2003c02d000e 0x1c0b640218366 0x2a943a84007805a) (w 0x19c5a28073008a 0x1b400780090026 0x9e060844a8047 0xd2c20182050671)) (q (w 0x2b4a014c18710a2 0xae42c886114de 0x15ec1cb8c1704ad 0x2e92016c10d13ea) (w 0x102c0d64039873e 0x10e10c80448077 0x112024c1b90089 0x5d4022406f811a))) (q (q (w 0x21e0f188e28103 0x112046c1fb0089 0x78c0e1408f842e 0x26e0db8044812b) (w 0x24a051c2130089 0x7d4022409383c6 0x29e0bb8044814b 0x11205cc2150089)) (q (w 0x201402240cd83e6 0x3661aa804481af 0x11206dcb1f0089 0xc402240dd981a) (w 0x37e0c880448063 0x112072cb170089 0x78c5d840e7940a 0x3d610f804481e7)))) (q (q (q (w 0x112006c00d0089 0x98402240f78762 0x3fe0f18bb281f7 0x112080c7030089) (w 0x28e402241058726 0x14e0298044822b 0x11208ecb710089 0x22c022411f85b2)) (q (w 0x48634480448117 0x112092c6070089 0xf40224127858e 0x4c64278044807b) (w 0x11209ac71d0089 0xbf4022413d829e 0x53e5ca8044828f 0x112044c0890089))) (q (q (w 0x13042bb404584a6 0x8740444155898e 0x35606a88b48113 0xddc16e8b471701) (w 0x14dc481416d86f2 0x5ce50b875e82e3 0x214c3cd84c310c5 0x5de141800682eb)) (q (w 0xa5c0598443012d 0x48429580070536 0x25e003804901d2 0x2ce00381790039) (w 0x47c07b834503cd 0x28c04680e50102 0x12402782cf0992 0x25c05980070242))))))) (q (q (q (q (q (q (w 0x31c0378152809f 0x22c19f80450292 0x31c07480070092 0x19a2022c007067e) (w 0x29402180cd020a 0x1c02882f7056e 0x22e12088028103 0x20414682970fc6)) (q (w 0x25e0278081800e 0x145c22983251815 0x22e445d852f0fe2 0x8b40f7802d095e) (w 0x46437781091902 0x31e003810d13ea 0xdec530806f01d5 0x95c571832505ba))) (q (q (w 0x67c08c8905095e 0x71a07bc0070136 0x3de07b88bb0a5e 0x41645c8353119d) (w 0x67c08280f703ad 0x14dc05d873081ef 0x262427b82310a6a 0x3540f7830502d6)) (q (w 0x3dc45a88c71192 0x415080c70316 0x241408187190d92 0x67c08689f50232) (w 0x12bc1c387068177 0x3de65081190dde 0x35412b83670259 0x41c49080f710ba)))) (q (q (q (w 0x42608288c681ef 0x67c00080f70541 0x1c2418240bb8176 0x80c15f40f7911e) (w 0x59c575808d04a2 0x173c0c5411f8632 0x22ec29785930162 0xf6003803d023e)) (q (w 0x1bfc01e8a0d03dd 0x46448281030e52 0xf6003810d13ea 0x23208fc5cf000d) (w 0xc6415781670406 0x241408186ff09e2 0x5c2046cca10232 0x13dc11880b1081a))) (q (q (w 0x5ac1be83811312 0x22d446480d503de 0x1ca4364808d10ba 0x27d408c89050206) (w 0x47c0c588d3021a 0x2ec00082a1007a 0x2ab201ec04f012e 0x1a046c007125e)) (q (w 0x3dc44840978536 0x2ee11e80068163 0x1a07bc1b5000d 0x124003411f837a) (w 0x1d603a80068093 0x1a085c10b000d 0xa74003412d852a 0x54e14c80068293))))) (q (q (q (q (w 0x1a028c051000d 0x264c003409b8136 0x5ae510800682cf 0x1a0b8c5bd000d) (w 0x35c003418194aa 0x36e06d800681af 0x1a057c0af000d 0x394003418596de)) (q (w 0x6460ca800681cb 0x1a07ac0f5000d 0x274003419586b2 0x3ee07d8006813b) (w 0x1a0d0cb5f000d 0x9fc00341a58a8e 0x6b615880068353 0x1a090c121000d))) (q (q (w 0x2f4003401d803a 0x49e0938006817b 0x1a0cbc197000d 0x4f40034135826a) (w 0x51e0a38006827b 0x33a003c069000d 0x5dc0ad406982ee 0x660bb8018819f)) (q (w 0x6a200fc177003d 0x56e09a8075018a 0x6b41ad80a3022a 0x1720bbc09b00a2) (w 0x38410541b5955a 0x1aa4083892102ee 0x4720bbc03d009e 0x5140c440b98172)))) (q (q (q (w 0x41c2178069039e 0x114c0c880eb002e 0xa8408186c9030e 0x5dc04d817900ba) (w 0x172027c04f007a 0x41c4908179011a 0x5d201ec04f007a 0x23c08a404f870e)) (q (w 0x1bc4fe80d080d3 0x22e44ef8860811b 0x23e02e8ba70806 0x31e208ac7111789) (w 0x9401889e1029a 0x3ac5cc82f50e22 0xf4068809b0216 0x40661b81008063))) (q (q (w 0xf409e803106b6 0x42c07581071242 0x402018c0e10136 0xc408a81071242) (w 0x42c075803d027a 0x54c02480e10136 0x20c16682da8063 0xc8c047408380de)) (q (w 0x30415080eb0106 0x26c0d48397018a 0x124354803102f2 0xdbc09840318332) (w 0x14c068812f07f2 0x2ec0c281810692 0xf409a87fb016e 0x124018812d0136)))))) (q (q (q (q (q (w 0x31657488b88183 0x14075c0e70131 0x306018803d0182 0x223c429833b0eb1) (w 0xe5c02e8323011e 0x2e4034834902f2 0x4b4060807501ea 0xf4024809b0062)) (q (w 0x25c38880e48063 0x2b2018c031007a 0x28dc092403d8176 0x274040406980de) (w 0xe41a981e080eb 0x3bc09b8c928103 0x1d9a047c1330102 0x12c1ca80810276))) (q (q (w 0x1ca40478b4f01de 0x408480b10206 0x54c11681ef033e 0x3a4090810d13ea) (w 0x12c3b340818062 0x1d4040408f933a 0x2060598075812e 0xd6c0518069028d)) (q (w 0x25c03a8051035a 0x1d401481a280d3 0xc404081030d92 0x124341407580d2) (w 0x1a403a8097033e 0x4d2034c0310102 0x6640344075841a 0x220c66a885c80d3)))) (q (q (q (w 0x24840da4081916a 0xbb406740ad820e 0x306645830a8173 0xbe0348049005d) (w 0x226c43f80190f05 0xc1408b88b90fa2 0x59c296819f0286 0xadc2b380db04da)) (q (w 0x1c4415080b30002 0x1a4017813d0062 0x9200cc0690112 0x4f4042c711010a) (w 0xbc00c808980d2 0x14b40cf81d88033 0x1a4000856701b6 0x1c4401780190062))) (q (q (w 0xbc04480b300d2 0x230c25780b88033 0x19408c86ef1176 0x33a017c1071242) (w 0xc619684af02c2 0x6841b582ef0395 0x25c09a80d10032 0xee41a44065811a)) (q (w 0x35c04b8049026a 0x1132034c06501a2 0x2de2044c4710256 0x3c2006c00d01b2) (w 0x54c1168a170366 0x504089898f027e 0x2240cf80c10032 0x19404b80490032))))) (q (q (q (q (w 0x2940668034811b 0x154c50885670642 0xfd404684ab06d6 0x22402883f707e2) (w 0x35c02482270692 0x1940348005012e 0x11b401340358032 0x5e4041815a804f)) (q (w 0x16c02280970d52 0x56a013c019004e 0x3240a440458136 0x1aa4022809680b7) (w 0x32022c035013a 0x114028800d835a 0xd2402d8329006a 0x9c04e80450006))) (q (q (w 0x66c0a74003806a 0x2ec07d835b004a 0x34403a805102a6 0x9e01e8152804b) (w 0x14c1fc8bdd0711 0x2ec05b87fb06b6 0x2c04068834f02a6 0x6404e8135004e)) (q (w 0x54a013c09b00a2 0x3ac0a940358116 0x940138005006a 0x7e2012c051013a) (w 0x2202013c2b716ce 0xd643f888906a6 0x62c013806d048d 0xd6c00c81390146)))) (q (q (q (w 0x1ac01a81530176 0x94028819f026a 0x9e0018019013a 0xbec09f81dd00b9) (w 0x9c037837905ba 0x64001811315f6 0x2b440208a1a807b 0x1bc05285690ace)) (q (w 0x27401e821105ae 0x9402880190006 0xbc159875c807b 0x263c11d8173142e) (w 0xbe08c86ef0226 0x5042b4809101bd 0x1440138711022a 0x27401e80250136))) (q (q (w 0x5ac15b40198032 0xd601a8882804f 0x54c020c0570131 0xbc0404045800a) (w 0x263c022804302e6 0x30408c86ef0226 0x21404e819f006a 0x144012803d0032)) (q (w 0xe04b8003013a 0xca40064019828e 0xe02880030032 0x44c4c78bb700b9) (w 0x6640018096801b 0x660cf80968007 0x2302012c4410ea9 0x60c1f5402f820a))))))))) (q (q (q (q (q (q (q (w 0xf60898afb00ba 0x11605181b1056d 0xadc09a80a513cd 0x1141ad816b0176) (w 0xc0a98051045a 0xa82022c1070cde 0xa608986cf0052 0xa4006813900c5)) (q (w 0x89c0208043004a 0x26c11685b500ba 0x1b04001800702a6 0x11408689f50226) (w 0xca40fc40258092 0x2ec1ad80a70146 0xc0a98051004a 0x9604b800303ca))) (q (q (w 0x307c1ad80e702a5 0x9602880250006 0x25a014c4df06f1 0x16d40564025804a) (w 0xe01280e10006 0x15740b180ed017d 0xf0c1c68391040e 0x7c416d872b188e)) (q (w 0x1b4177815703da 0xadc136837706e2 0x7409d82230546 0x108c081871902fe) (w 0x4344fa81550232 0x21c1bb40258006 0x67c00180250083 0x940a08040804b)))) (q (q (q (w 0xada012c003000a 0x4dc11181df19da 0x108c56f80b48083 0x24c02080458232) (w 0x25428f8549004a 0xc0bd89db03b6 0x2640058005033e 0x221a012c153045a)) (q (w 0x11840fb40418d4e 0x54a024c0410cfe 0x23c5c340518132 0x28408481f100e2) (w 0x40c39480b10002 0xa3a029c1190846 0x1d4c06582a50ed6 0xa8c09b818b0082))) (q (q (w 0x55409d8113131e 0x4344fa8153045a 0x3a4663814100af 0x6ec58e826480b7) (w 0x8b4086895305e6 0x6bc0e8406382a6 0x23a427884110832 0x152c31e84b108ea)) (q (w 0x164c15585770296 0x62c65580410092 0x1ac0688139017a 0x54c116815500c6) (w 0x1c6439489f500b6 0x40c086898f0dfe 0x331c008817f0226 0x67c074850d01ee))))) (q (q (q (q (w 0x12bc02588ba8023 0x1ca4063802d175e 0x27d40f7802f0206 0x1f92016c001021a) (w 0xd43a9828f0096 0x1ca40588001005a 0x7bc01781550206 0x5040c5810d13ea)) (q (w 0x54c116810f026e 0x8b4016402f833e 0x754029815302e2 0x3fc04a8159005e) (w 0xc028800b0022 0x112008c025033e 0x8fa016c19f026e 0xfe402e8ba5009e))) (q (q (w 0x123c1ed82d10602 0x15c01b81811556 0x11409d802d000a 0x54c08780af033e) (w 0x9400880450282 0x25c0288003033e 0x230c5ea8b62800b 0x2c04a40119176)) (q (w 0x7a41b980991712 0x14001809702a6 0x4dc5f380588017 0x4ec2b384890fda) (w 0x162012c8630ece 0x15a42b38195033a 0x4fc010402d826e 0xb43ab81c50eb2)))) (q (q (q (w 0x254c28685571782 0x27c1344021821a 0xbe03f8adf0276 0x1d943ad81690041) (w 0x940178bc1005a 0x1b403f80710406 0x464211820f124e 0xc0b7810d12a6)) (q (w 0xb2010c1a50032 0x1c442c875d1782 0x894001806d00fe 0x69401080471886) (w 0x14068800b01d2 0x8c413882648043 0x464482816c804b 0x74c3df817c805b))) (q (q (w 0x13dc06983050376 0xac42a84af0472 0x1ec03f802d10b6 0x2414012804700da) (w 0x4344fa89530232 0x1d92012c00302de 0x13bc02380710912 0x5bc01280c509ae)) (q (w 0x960018119120a 0x1b403f821110b1 0x960018025008e 0x6c29b804d0185) (w 0x6e107830504ae 0x2c00280210049 0x2e069801a800b 0x3cc0f687ed007d)))))) (q (q (q (q (q (w 0x67c00e82b70406 0x108c4fb89268037 0x93c15a401d8232 0x1e9c09484c3071a) (w 0x50409b8783111e 0x22ec46b875d0276 0x263c00e87d1116a 0x55408c84230226)) (q (w 0x6c00b810d13ea 0x47c11680bb02a2 0x25c0b58153033e 0xc08c8423000a) (w 0x65c12e8b6c802f 0x504000401b82be 0x761a980018ebe 0x740cf8af30291))) (q (q (w 0x464482801102ba 0x5bc00d810d12a6 0x8e403d800a8023 0x22f40f7804709ee) (w 0x228c46388c901aa 0x241412480110fb2 0x6c08689f50232 0x2e440a080b08017)) (q (w 0x1d74192844d006a 0x1bbc21188d70a2e 0x12c229852f0232 0x1ca445a88bb1166) (w 0x2c45c80190206 0x1400180170036 0x460b781ba8017 0x9a00bc203004d)))) (q (q (q (w 0x11c038875d0452 0x2e001800b000a 0x2c00b80190021 0x160cc8003000a) (w 0x41c4908aad01f9 0x1e00380048017 0xec429813f0eed 0x16d43cd805d0f3a)) (q (w 0x1408981370d9e 0x2184003886315be 0x46023800300fe 0x233c01d813b0f19) (w 0x1745db80710ece 0xc089898f0b6a 0xbac668818e802f 0xc3418483e505da))) (q (q (w 0x4344fa80a9007a 0x48c372401980ba 0x1d943a3875700aa 0x16d402e80190282) (w 0x1344089898f1782 0x1dc036801706c6 0x44023807100f6 0x142868003000e)) (q (w 0x8b44e585168033 0xc1bb8153064a 0x1824083866f00da 0x4070852f0222) (w 0x64036800b00e2 0x1c0088017008e 0x38a000c003000a 0x45c381411982))))) (q (q (q (q (w 0x4400180470b6a 0xa42444001800a 0x1d940e787588017 0x11c03680710016) (w 0x137c05580468017 0x2c0c688ff0282 0x642da805d000e 0x400180050022)) (q (w 0x11c49c803c8003 0xcc3ab40078b6a 0xddc0a08745064a 0x4e4023806d00e2) (w 0x16d402e8001000e 0x600280110006 0x40f2400582f2 0x2e00f8106800f))) (q (q (w 0x21fa008c0010165 0x22ec01c888f0daa 0x7c100888e802f 0x40bc805d174a) (w 0x660038003020e 0x41c00c801f002d 0x1c00880010006 0x400580028023)) (q (w 0x1c40a0875c8017 0xc008800b008e 0x2c4474003800e 0x73c00588b88023) (w 0x1c002805d0022 0x1e0998002800b 0x22e443f81ab0f4d 0x5e402e80110016)))) (q (q (q (w 0x1c002800103ca 0x24000c003027e 0x1616280008007 0x2003c2c10001) (w 0x4c0004009801e 0x3e16180008017 0x2008c7bb0001 0x2c03340139066)) (q (w 0x8a00bc0090006 0x3840898291131e 0x3c000882308a2 0x2c56c4019800a) (w 0x3200dc0030012 0x3600080610b6a 0x69c08d83cb05a5 0xe0c1bf82e302ca))) (q (q (w 0xcb4148836d01f2 0x2bec4c7805f0d46 0x4c00881130d82 0x64c0218014803b) (w 0x209c00e806d00e6 0x3409385b5107a 0x1a4441180191056 0x2400b80030002)) (q (w 0x50400a400d8016 0xc000815d0033 0x3441c86910036 0x2c00180090002) (w 0x3841218018803b 0x14001800108a2 0xc40bc4005801e 0x44c351882705da))))))) (q (q (w 0x49c41e81110c12 0x96c1a640198002 0x1e403e801905c2 0x4c002882b008e) (w 0x7400d80010022 0x3441c86911046 0xc004800b0002 0x1cc06e8014800b)) (q (w 0x4002882300da 0x25a001c0170006 0x44c4c78b4501c2 0x600080171046) (w 0xdc40008003008d 0x7001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h11 h15 h27 h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h123 h124 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4031,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2228,Z3325⟩,⟨⟨Z323,Z4128,Z323,Z323⟩,(R (R Z1444 u91 91) u124 124),Z2369,Z3601⟩,⟨Z650,Z1795,Z2679,Z3827⟩,⟨(R u18 Z972 18),(R u40 Z2016 40),(R u123 Z2942 123),Z3933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1223 96),Z2256,Z3417⟩,⟨⟨(R u1 Z415 1),Z4144,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1506,(R u63 (R u15 Z2402 15) 63),Z3684⟩,⟨(R u80 Z701 80),(R u98 Z1841 98),Z2745,Z3863⟩,⟨Z1025,Z2076,Z2991,Z3952⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4096,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1280,Z2309,Z3493⟩,⟨⟨Z472,(R Z4160 u124 124),Z472,Z472⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u96 (R u80 Z823 80) 96),Z1893,Z2779,Z3890⟩,⟨Z1071,Z2115,(R Z3093 u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4112 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1337 u94 94),Z2339,Z3559⟩,⟨Z618,Z1763,(R u123 Z2629 123),Z3791⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z2898,Z3914⟩,⟨(R Z1126 u94 94),Z2166,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1188,Z2232,Z3333⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,Z1455,Z2375,Z3620⟩,⟨Z654,(R u34 Z1801 34),(R Z2697 u124 124),Z3832⟩,⟨(R u18 Z983 18),(R u40 Z2020 40),(R u123 Z2953 123),Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1228 96),(R Z2272 u124 124),Z3439⟩,⟨⟨(R Z429 u11 11),Z4148,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1510,(R u80 Z2474 80),Z3704⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31),Z1856,(R Z2751 u125 125),Z3873⟩,⟨Z1038,Z2086,(R Z3012 u124 124),Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4100 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1288,(R Z2324 u111 111),Z3503⟩,⟨⟨(R Z507 u66 66),Z4164,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,Z2787,Z3899⟩,⟨Z1076,(R u34 Z2126 34),Z3177,Z3998⟩⟩,⟨⟨⟨Z261,Z4116,Z261,Z261⟩,(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),Z2351,Z3575⟩,⟨(R u15 Z622 15),Z1768,Z2636,Z3801⟩,⟨(R u27 Z922 27),(R u40 Z1965 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3918⟩,⟨Z1141,(R (R Z2193 u11 11) u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2239,Z3341⟩,⟨⟨(R Z348 u79 79),Z4136,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3637⟩,⟨(R Z666 u79 79),(R u40 (R u34 Z1811 34) 40),Z2707,Z3841⟩,⟨(R u82 Z1000 82),(R u40 Z2028 40),Z2965,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u27 Z1239 27),Z2281,Z3462⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1522 u32 32),Z2511,Z3719⟩,⟨(R u80 Z814 80),Z1872,Z2756,Z3879⟩,⟨Z1051,Z2094,(R u127 (R u123 Z3055 123) 127),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3524⟩,⟨(R (R Z561 u79 79) u91 91),(R u98 Z1736 98),Z2594,Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z2802,Z3905⟩,⟨(R u18 Z1087 18),(R u34 Z2135 34),Z3196,Z4005⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4120,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u27 Z1398 27),Z2358,Z3581⟩,⟨Z628,Z1778,Z2652,Z3808⟩,⟨(R u27 Z937 27),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2921,Z3924⟩,⟨(R (R Z1155 u31 31) u55 55),(R u123 Z2199 123),(R u63 Z3269 63),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4061,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1216 96),Z2243,Z3385⟩,⟨⟨(R u80 Z387 80),Z4140,(R u80 Z387 80),(R u80 Z387 80)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3644⟩,⟨Z677,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1010 82),Z2065,Z2977,Z3948⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R u27 Z1251 27),(R Z2299 u61 61),Z3467⟩,⟨⟨Z455,(R Z4156 u124 124),Z455,Z455⟩,(R u34 (R u1 Z1663 1) 34),Z2537,Z3733⟩,⟨(R u96 (R u80 Z819 80) 96),Z1881,Z2763,Z3883⟩,⟨Z1064,Z2103,Z3085,Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1316 82),Z2332,Z3540⟩,⟨(R (R Z588 u11 11) u16 16),(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1917 34) 40),(R u40 Z2871 40),Z3909⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),(R Z3201 u61 61),Z4009⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4124,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1414,Z2363,Z3593⟩,⟨(R u15 Z633 15),Z1789,Z2664,Z3816⟩,⟨Z962,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3929⟩,⟨(R Z1176 u95 95),(R Z2218 u111 111),Z3317,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4032 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2229,Z3327⟩,⟨⟨Z330,Z4129,Z330,Z330⟩,Z1447,Z2370,Z3602⟩,⟨Z651,Z1796,Z2680,Z3828⟩,⟨(R u18 Z973 18),(R u40 Z2017 40),Z2947,Z3934⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1225 96),Z2258,Z3432⟩,⟨⟨(R u1 Z423 1),Z4145,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1507,Z2435,Z3686⟩,⟨(R u15 Z739 15),(R Z1850 u104 104),(R (R Z2747 u119 119) u125 125),Z3864⟩,⟨Z1027,Z2077,Z2997,Z3953⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4097,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1282 u91 91),Z2311,Z3495⟩,⟨⟨(R Z484 u2 2),Z4161,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R u80 (R Z825 u79 79) 80),Z1894,Z2781,Z3895⟩,⟨Z1072,Z2117,(R Z3094 u59 59),Z3995⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4113,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u27 Z1343 27),Z2341,Z3560⟩,⟨(R u15 Z619 15),Z1764,Z2630,Z3792⟩,⟨(R u82 Z914 82),Z1958,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3915⟩,⟨Z1129,Z2170,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1189,Z2233,Z3335⟩,⟨⟨Z342,Z4133,Z342,Z342⟩,Z1464,Z2377,Z3632⟩,⟨Z663,(R u34 Z1802 34),(R Z2699 u124 124),Z3833⟩,⟨(R u18 Z985 18),(R u40 Z2021 40),(R u123 Z2954 123),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1231,(R Z2273 u124 124),Z3445⟩,⟨⟨(R u65 Z437 65),(R Z4149 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1519,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3706⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1860,(R (R Z2752 u119 119) u125 125),Z3874⟩,⟨Z1039,Z2088,(R Z3013 u124 124),Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨⟨(R Z511 u66 66),(R Z4165 u124 124),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u98 Z1730 98),(R u98 (R u82 Z2583 82) 98),Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),Z1903,Z2788,Z3900⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3189,Z3999⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2354,Z3577⟩,⟨Z624,Z1769,(R u123 Z2640 123),Z3803⟩,⟨(R u27 Z926 27),Z1971,(R (R Z2911 u104 104) u128 128),Z3920⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2195 u11 11) u59 59),(R u63 Z3265 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1213 96),Z2240,Z3343⟩,⟨⟨(R Z352 u79 79),Z4137,(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2388 63),Z3639⟩,⟨(R Z667 u79 79),(R u40 (R u34 Z1812 34) 40),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨(R u82 Z1007 82),(R u40 Z2030 40),Z2966,Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1245,Z2283,Z3463⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1526 u32 32),Z2512,Z3721⟩,⟨(R u96 (R u80 Z815 80) 96),Z1874,Z2757,Z3880⟩,⟨Z1057,Z2096,(R u127 (R u123 Z3056 123) 127),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4105,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1299 18),Z2329,Z3536⟩,⟨(R (R Z563 u79 79) u91 91),(R u98 Z1737 98),Z2604,Z3764⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),Z2804,Z3906⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),(R Z3198 u61 61),Z4006⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4121,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u27 Z1402 27),Z2359,Z3586⟩,⟨(R u15 Z630 15),Z1779,Z2654,Z3809⟩,⟨Z940,(R (R Z2006 u104 104) u111 111),Z2922,Z3926⟩,⟨Z1156,(R u123 Z2204 123),(R u63 Z3270 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1217 96),Z2250,Z3395⟩,⟨⟨(R Z402 u104 104),Z4141,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 (R u15 Z2398 15) 63),Z3649⟩,⟨(R Z693 u16 16),(R u98 Z1828 98),Z2732,Z3859⟩,⟨(R u82 Z1011 82),Z2067,Z2978,Z3949⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,Z1260,(R Z2300 u61 61),Z3488⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,(R u34 (R u1 Z1666 1) 34),Z2538,Z3735⟩,⟨(R u96 (R u80 Z820 80) 96),Z1882,Z2767,Z3884⟩,⟨Z1065,Z2109,Z3086,Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4109,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1322 82),Z2333,Z3542⟩,⟨(R (R Z590 u11 11) u16 16),(R u98 (R Z1745 u66 66) 98),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z2872,Z3910⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3220,Z4010⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4125,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1420 u32 32),Z2365,Z3594⟩,⟨(R u15 Z634 15),Z1790,Z2665,Z3817⟩,⟨(R Z964 u91 91),(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3930⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3318,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1185,Z2230,Z3328⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,Z1452,Z2371,Z3604⟩,⟨Z652,Z1799,Z2692,Z3829⟩,⟨(R u18 Z981 18),(R u40 Z2018 40),Z2948,Z3935⟩⟩,⟨⟨⟨(R Z113 u11 11),Z4081,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u96 Z1226 96),Z2262,Z3434⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1508,(R u40 Z2446 40),Z3697⟩,⟨(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31),Z1852,(R (R Z2748 u119 119) u125 125),Z3866⟩,⟨Z1032,Z2080,Z2998,Z3954⟩⟩,⟨⟨⟨Z194,Z4098,Z194,Z194⟩,(R Z1283 u91 91),Z2320,Z3496⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34),Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2782,Z3896⟩,⟨Z1074,(R u34 Z2119 34),(R Z3095 u59 59),Z3996⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2343,Z3572⟩,⟨(R u15 Z620 15),Z1765,(R u123 Z2634 123),Z3794⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 Z1959 40),(R (R Z2907 u119 119) u128 128),(R Z3916 u124 124)⟩,⟨Z1130,Z2172,(R (R Z3229 u94 94) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2235,Z3337⟩,⟨⟨Z345,Z4134,Z345,Z345⟩,(R (R Z1469 u31 31) u61 61),Z2380,Z3633⟩,⟨Z664,(R u34 Z1803 34),Z2700,Z3835⟩,⟨(R u82 Z997 82),(R u40 Z2025 40),Z2958,Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R Z2274 u124 124),Z3452⟩,⟨⟨(R u65 Z440 65),(R Z4150 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1520,Z2488,Z3716⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31),Z1866,Z2753,Z3875⟩,⟨Z1044,Z2089,(R Z3015 u124 124),Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨⟨Z542,Z4166,Z542,Z542⟩,(R u98 Z1731 98),(R u98 (R u82 Z2586 82) 98),Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z2793,Z3902⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3190,Z4000⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1394,Z2356,Z3578⟩,⟨Z625,Z1770,(R Z2643 u119 119),Z3805⟩,⟨(R u27 Z934 27),(R Z1984 u55 55),Z2912,Z3921⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2196 u11 11) u59 59),(R u63 Z3266 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4059,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1214,Z2241,Z3352⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,Z1490,(R u63 (R u15 Z2392 15) 63),Z3641⟩,⟨(R Z668 u79 79),(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨(R u82 Z1008 82),(R u40 Z2031 40),Z2968,Z3945⟩⟩,⟨⟨⟨Z139,Z4090,Z139,Z139⟩,(R u27 Z1247 27),Z2285,Z3464⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 (R u80 Z1649 80) 96),Z2513,Z3722⟩,⟨(R u80 Z816 80),Z1875,Z2761,Z3881⟩,⟨Z1058,Z2100,(R u127 (R u123 Z3061 123) 127),Z3982⟩⟩,⟨⟨⟨Z218,Z4106,Z218,Z218⟩,(R u18 Z1303 18),Z2330,Z3538⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1912 34),Z2805,Z3907⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),(R Z3199 u61 61),Z4007⟩⟩,⟨⟨⟨Z310,(R Z4122 u124 124),Z310,Z310⟩,(R u27 Z1403 27),Z2361,Z3589⟩,⟨(R u15 Z631 15),Z1781,Z2655,Z3810⟩,⟨Z949,(R (R Z2007 u104 104) u119 119),(R (R Z2933 u59 59) u61 61),Z3927⟩,⟨Z1158,(R u123 Z2210 123),(R u63 Z3272 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4063 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1218,Z2253,Z3405⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1498 u94 94) u125 125),(R u63 Z2399 63),Z3661⟩,⟨(R Z694 u16 16),(R u98 Z1829 98),Z2733,Z3860⟩,⟨(R u82 Z1012 82),Z2070,Z2989,Z3950⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4094,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1267,(R Z2302 u61 61),Z3489⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,(R u34 (R u1 Z1668 1) 34),Z2539,Z3737⟩,⟨(R u80 Z821 80),Z1886,Z2768,Z3885⟩,⟨Z1069,Z2112,Z3087,Z3992⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4110,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1323 82),Z2335,Z3543⟩,⟨(R u80 Z596 80),Z1746,(R u123 Z2622 123),Z3787⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),(R u40 Z2878 40),Z3912⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128),Z4011⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4126,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u96 Z1432 96),Z2367,Z3595⟩,⟨Z638,Z1791,Z2670,Z3823⟩,⟨(R Z967 u91 91),(R u40 Z2013 40),(R u123 Z2940 123),Z3931⟩,⟨(R (R Z1179 u95 95) u119 119),Z2224,Z3319,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1186,Z2231,Z3331⟩,⟨⟨Z333,(R Z4131 u124 124),Z333,Z333⟩,Z1453,Z2374,Z3613⟩,⟨Z653,(R u40 (R u34 Z1800 34) 40),(R Z2695 u124 124),Z3830⟩,⟨(R u18 Z982 18),(R u40 Z2019 40),(R u123 Z2952 123),Z3936⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,Z2267,Z3437⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1509,(R Z2458 u16 16),Z3703⟩,⟨(R (R u15 (R Z746 u11 11) 15) u16 16),Z1855,(R (R Z2750 u119 119) u125 125),Z3868⟩,⟨Z1037,Z2083,Z3010,Z3955⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4099 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1285 u91 91),(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨⟨Z498,(R Z4163 u124 124),Z498,Z498⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,Z2783,Z3898⟩,⟨Z1075,(R u34 Z2122 34),(R Z3096 u59 59),Z3997⟩⟩,⟨⟨⟨Z249,Z4115,Z249,Z249⟩,(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),Z2345,Z3574⟩,⟨(R u15 Z621 15),Z1766,(R u123 Z2635 123),Z3800⟩,⟨Z917,(R u40 Z1962 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3917⟩,⟨Z1135,(R Z2191 u59 59),(R u63 Z3235 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4055,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1210 96),Z2236,Z3339⟩,⟨⟨(R Z347 u79 79),Z4135,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1470 u31 31) u61 61),Z2381,Z3635⟩,⟨(R Z665 u79 79),(R u40 (R u34 Z1810 34) 40),Z2706,Z3837⟩,⟨(R u82 Z998 82),(R u40 Z2027 40),(R Z2963 u125 125),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1236 27),Z2276,Z3460⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1521 u32 32),Z2499,Z3718⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),Z1868,Z2755,Z3876⟩,⟨Z1046,Z2091,Z3016,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4103,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1296 18),(R Z2327 u125 125),Z3521⟩,⟨⟨Z547,(R Z4167 u124 124),Z547,Z547⟩,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3762⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1906 34) 40),Z2794,Z3904⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3194,Z4002⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4119,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u27 Z1397 27),Z2357,Z3579⟩,⟨Z626,Z1777,Z2647,Z3806⟩,⟨(R u27 Z935 27),Z1997,Z2920,Z3922⟩,⟨(R (R Z1154 u31 31) u55 55),Z2198,(R u63 Z3267 63),Z4022⟩⟩⟩,⟨⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1215,Z2242,Z3363⟩,⟨⟨(R Z374 u16 16),(R Z4139 u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3642⟩,⟨Z671,(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨(R u82 Z1009 82),Z2064,Z2969,Z3947⟩⟩,⟨⟨⟨Z146,Z4091,Z146,Z146⟩,(R u27 Z1248 27),(R Z2297 u61 61),Z3465⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2525,Z3724⟩,⟨(R u96 (R u80 Z817 80) 96),Z1880,Z2762,Z3882⟩,⟨Z1063,Z2102,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z3985⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4107,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),Z2331,Z3539⟩,⟨Z565,(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1916 34) 40),Z2859,Z3908⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),(R Z3200 u61 61),Z4008⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4123,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u27 Z1404 27),Z2362,Z3591⟩,⟨(R u15 Z632 15),Z1782,Z2656,Z3813⟩,⟨Z950,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3928⟩,⟨Z1161,(R u123 Z2212 123),(R Z3290 u32 32),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1222 96),Z2254,Z3412⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1499 u95 95) u125 125),(R u63 (R u15 Z2401 15) 63),Z3670⟩,⟨(R Z695 u16 16),(R u98 Z1839 98),Z2736,Z3861⟩,⟨Z1023,Z2074,Z2990,Z3951⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4095,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1268,Z2307,Z3491⟩,⟨⟨Z471,Z4159,Z471,Z471⟩,(R u34 (R u1 Z1669 1) 34),Z2541,Z3738⟩,⟨(R u96 (R u80 Z822 80) 96),Z1892,Z2776,Z3886⟩,⟨Z1070,Z2114,(R Z3092 u59 59),Z3993⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4111,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1329 82),Z2336,Z3553⟩,⟨Z615,Z1751,(R u123 Z2628 123),Z3789⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R Z2881 u55 55),Z3913⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4127,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 Z1437 96),Z2368,Z3596⟩,⟨Z643,Z1794,Z2673,Z3826⟩,⟨Z970,(R u40 Z2014 40),(R u123 Z2941 123),Z3932⟩,⟨(R (R Z1180 u95 95) u119 119),Z2226,Z3321,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
