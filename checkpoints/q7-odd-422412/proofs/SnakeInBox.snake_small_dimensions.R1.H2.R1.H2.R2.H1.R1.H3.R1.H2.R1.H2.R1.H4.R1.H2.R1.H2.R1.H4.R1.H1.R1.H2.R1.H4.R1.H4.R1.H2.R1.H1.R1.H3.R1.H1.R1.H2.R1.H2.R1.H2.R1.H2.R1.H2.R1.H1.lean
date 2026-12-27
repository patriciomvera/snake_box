import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15705071722) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 52232238784587) (lf 3408159)) (node (lf 5301854219) (lf 32439284441139) (lf 48934106587159) (lf 3342681)) (node (lf 48930482233367) (lf 103916399583387) (lf 995415378645057692) (lf 100065222246416)) (node (lf 2214846489) (lf 118211393151111) (lf 893005) (lf 12482723875))) (node (node (node (lf 2617434119) (lf 14630559834) (lf 2617434119) (lf 2617434119)) (lf 8633913991695749628042) (lf 14027448525) (lf 3440943)) (node (lf 3422740499) (lf 133602945163411) (lf 118761685827734) (lf 3424615)) (node (lf 50029859676187) (lf 499765) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 1400995) (lf 15638077641) (lf 1666395641519685682) (lf 15704809578))) (node (node (lf 110512261177481) (lf 15906218125) (lf 118211795902611) (lf 3473723)) (node (lf 10182981059645284720658) (lf 12685058197) (lf 1794139) (lf 3391859)) (node (lf 981870491076804746) (lf 614467) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 56628003282983) (lf 113813212455051) (lf 134705476960436) (lf 12214362166))) (node (node (lf 13624500363) (lf 3288719405) (lf 7852466261) (lf 3293511)) (node (lf 47830836371463) (lf 828762948696850582) (lf 120960977551514) (lf 3441021)) (node (lf 8117414157133615939724) (lf 1026937276964864194) (lf 128108541542568) (lf 12214255646)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 3227907) (lf 15369453626)))) (node (node (node (node (lf 1335431) (lf 119860592590926) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 12322848423588720623686) (lf 3195173)) (node (lf 9961593105863934033926) (lf 63225878470707) (lf 52232641470535) (lf 3473755)) (node (lf 119307280507017) (lf 103366643826842) (lf 6376054863) (lf 113259361976336)) (node (lf 2214830097) (lf 8486430125394151096454) (lf 130307833233580) (lf 1597603))) (node (node (node (lf 13355786375) (lf 133055537627226) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 14027432081) (lf 3277107)) (node (lf 5570453523) (lf 8929061900174174208146) (lf 5973401673) (lf 3359083)) (node (lf 32437673615371) (lf 103916399599773) (lf 827491) (lf 13087473688)) (node (lf 1384611) (lf 8560262142083443769480) (lf 134156727763122) (lf 102266258800686))) (node (node (lf 1138699) (lf 3288719403) (lf 133605361377491) (lf 3408193)) (node (lf 117108525703317) (lf 1499191) (lf 51133398212635) (lf 3375481)) (node (lf 1286173) (lf 1663171) (lf 15571148966) (lf 13087506460)) (node (lf 56628540137479) (lf 129207314800843) (lf 25233883224) (lf 119858981978166))) (node (node (lf 95118293049483) (lf 401455) (lf 14832804051) (lf 3342667)) (node (lf 118207768879251) (lf 101717107875993) (lf 6241869901) (lf 3383707)) (node (lf 2214846491) (lf 56630687948871) (lf 1630362445917470794) (lf 13825064990)) (node (lf 11879653543) (lf 14832738507) (lf 3350935) (lf 13825065027)))) (node (node (node (node (lf 1597579) (lf 128656685744206) (lf 1597579) (lf 1597579)) (lf 129205167038635) (lf 13960339658) (lf 3326245)) (node (lf 114910844559497) (lf 102816619602099) (lf 12617996333166656798742) (lf 3162463)) (node (lf 6789122479188201341064) (lf 1548349) (lf 14832836817) (lf 15369109520)) (node (lf 10805813393) (lf 5973286983) (lf 202317388120144) (lf 14630469667))) (node (node (node (lf 891803995751907463) (lf 15705350250) (lf 891803995751907463) (lf 891803995751907463)) (lf 12684992683) (lf 50033618231379) (lf 3408183)) (node (lf 14161191059) (lf 11363716799950764785684) (lf 12691760790363645214744) (lf 3285391)) (node (lf 102814874558611) (lf 103915929829532) (lf 1908965) (lf 10201374744)) (node (lf 1482921) (lf 58829979639883) (lf 958579) (lf 117659421818926))) (node (node (lf 2885902347) (lf 97318524510375) (lf 8043744303020015894674) (lf 3547567)) (node (lf 30238247673875) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3473785)) (node (lf 103914386186389) (lf 1679555) (lf 1908841) (lf 10469810204)) (node (lf 96218610196615) (lf 8043708269824413548682) (lf 208914994790492) (lf 128655075131446))) (node (node (lf 918828891648401546) (lf 401425) (lf 16443449557) (lf 3244369)) (node (lf 118209782145171) (lf 33539064487963) (lf 12839352759550854397980) (lf 3506559)) (node (lf 6375612447) (lf 98531217821732469624815622) (lf 130307900137643) (lf 1875998)) (node (lf 12416589993) (lf 15906513101) (lf 3514795) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 15369683030) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 5436465229) (lf 3244331)) (node (lf 936845490254913676) (lf 133603213615283) (lf 118211661586583) (lf 3309923)) (node (lf 7969822190145161576584) (lf 499771) (lf 1777825) (lf 85772107743256)) (node (lf 352291) (lf 14564270279) (lf 1990771) (lf 1876131))) (node (node (node (lf 92919001325703) (lf 133056342933606) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 102158438002440724053245970) (lf 3522871)) (node (lf 12013756563) (lf 16443154611) (lf 14564384921) (lf 3457393)) (node (lf 120409073885339) (lf 175925887369248) (lf 57731273482311) (lf 133051108442136)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 958517) (lf 126455514972206))) (node (node (lf 11476770955) (lf 11812593834) (lf 1744981) (lf 3293509)) (node (lf 30238650327059) (lf 100617327796375) (lf 121510733373595) (lf 3219847)) (node (lf 121508719730829) (lf 1876169) (lf 860233) (lf 133051376877596)) (node (lf 100617059360903) (lf 1679437) (lf 3129438) (lf 113262180548666))) (node (node (lf 3154370577) (lf 97318457409680) (lf 9003002018649834406036) (lf 3424599)) (node (lf 963870386017198226) (lf 1414163272302936090) (lf 121510733455517) (lf 9663922192)) (node (lf 18144022470681) (lf 127008023060679) (lf 129758144315562) (lf 11677319203)) (node (lf 15637881001) (lf 15906480269) (lf 3178773) (lf 1876163))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 52232238784583) (lf 3490079)) (node (lf 3154370567) (lf 63225610018867) (lf 52232775721031) (lf 3359067)) (node (lf 48930482233365) (lf 102816351084699) (lf 6376087639) (lf 102264245534736)) (node (lf 2214846481) (lf 127007486173319) (lf 892973) (lf 12483584058))) (node (node (node (lf 4765048839) (lf 15369715802) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 114912858316945) (lf 3457327)) (node (lf 5570224147) (lf 133603213598867) (lf 118211594469526) (lf 3457383)) (node (lf 50031738724379) (lf 499757) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 1466531) (lf 14027399305) (lf 1666395090623021106) (lf 16241279011))) (node (node (lf 900803498022609030) (lf 8707709976289488486540) (lf 133605361361107) (lf 3522875)) (node (lf 86321931657363) (lf 16443220149) (lf 52233044189259) (lf 3424627)) (node (lf 981886983818403986) (lf 680003) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 56628540153895) (lf 129207314784459) (lf 7852597337) (lf 13087719478))) (node (node (lf 909820593553113227) (lf 3288719405) (lf 7852499029) (lf 3342663)) (node (lf 47832447049751) (lf 101167352037526) (lf 120410617757850) (lf 3473789)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1049465172316979368) (lf 12482723870)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 3285391) (lf 126456320278586)))) (node (node (node (node (lf 1597575) (lf 13825253454) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 114912858300615) (lf 3227941)) (node (lf 1187857) (lf 63225610002451) (lf 52232641470487) (lf 3490139)) (node (lf 119307280490633) (lf 103366643761306) (lf 6376054815) (lf 117657408552976)) (node (lf 2214797329) (lf 8486466154191170060422) (lf 130307430383788) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 15435874405) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 14027399313) (lf 3309875)) (node (lf 10134659219) (lf 1482805) (lf 5973401625) (lf 3391851)) (node (lf 50029859659787) (lf 103916332548268) (lf 860261) (lf 113259898847256)) (node (lf 1417379) (lf 1663051) (lf 134156727763122) (lf 11677491246))) (node (node (lf 221195) (lf 3288719399) (lf 120410953375891) (lf 3440961)) (node (lf 954862087250813074) (lf 170427993702438) (lf 52232909905995) (lf 3408249)) (node (lf 51129505521691) (lf 1728707) (lf 127558852591782) (lf 113260167282716)) (node (lf 88858040197222780681601030) (lf 120410416439435) (lf 25233784920) (lf 12214640694))) (node (node (lf 95118293082253) (lf 3288719377) (lf 16443416787) (lf 3359055)) (node (lf 100615582834823) (lf 101717040857256) (lf 6241869853) (lf 3408255)) (node (lf 52229017165851) (lf 47834057990151) (lf 1630362445917470762) (lf 14362001438)) (node (lf 12416524455) (lf 15906480331) (lf 3416479) (lf 13826023502)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 13960339654) (lf 3162407)) (node (lf 792721505079361672) (lf 100617462112403) (lf 12617996332616565440534) (lf 3318163)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 1810649) (lf 126453501706256)) (node (lf 10805780625) (lf 5973352521) (lf 202317388120112) (lf 14631067738))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 63228026216531) (lf 3424567)) (node (lf 10403111059) (lf 12416622771) (lf 14564384981) (lf 3375473)) (node (lf 120407060603027) (lf 4094042145) (lf 1941733) (lf 15369175064)) (node (lf 1876137) (lf 50033081278475) (lf 7852679253) (lf 119858445107246))) (node (node (lf 5033385995) (lf 96768768688294) (lf 8929188018558074372242) (lf 3178821)) (node (lf 30238650343447) (lf 101717107957927) (lf 12765570287405265141786) (lf 3506553)) (node (lf 121506572230797) (lf 1745091) (lf 860263) (lf 15369207836)) (node (lf 127005338443943) (lf 8634004080183119200394) (lf 208914994790460) (lf 133053121708086))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 16443482325) (lf 3342675)) (node (lf 118209782145159) (lf 33539064422427) (lf 14832853205) (lf 3539327)) (node (lf 2080595991) (lf 118211393167559) (lf 15839617226) (lf 15435874334)) (node (lf 11879653513) (lf 14027432077) (lf 3547567) (lf 14631329882)))) (node (node (node (node (lf 188423) (lf 126458199326806) (lf 188423) (lf 188423)) (lf 6862972516324592599178) (lf 5436465225) (lf 3309867)) (node (lf 936845490254913672) (lf 133602810945683) (lf 118761685926086) (lf 3342691)) (node (lf 7969822190145161560200) (lf 4094124085) (lf 1712289) (lf 10200793112)) (node (lf 417827) (lf 15638012103) (lf 63228563054643) (lf 15435874339))) (node (node (node (lf 110511187370119) (lf 133056611369066) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 102158438020455122562727954) (lf 3359035)) (node (lf 14161240211) (lf 12685090997) (lf 119311441666201) (lf 3482023)) (node (lf 120409073868947) (lf 21475229728) (lf 57731273252903) (lf 10469228572)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 134706483601589) (lf 128654538260526))) (node (node (lf 13624254603) (lf 11812593830) (lf 5973385299) (lf 3342661)) (node (lf 47830836371475) (lf 828762948696850582) (lf 120410684874907) (lf 3375485)) (node (lf 6936696433977169445004) (lf 1745101) (lf 860201) (lf 286750)) (node (lf 127005875364007) (lf 5436448843) (lf 3162371) (lf 117660227125306))) (node (node (lf 5301854225) (lf 97318457376912) (lf 1761367) (lf 3490135)) (node (lf 963870386017198214) (lf 1414162721943142426) (lf 121510733389981) (lf 9663963152)) (node (lf 18144022470673) (lf 118210990497927) (lf 15772237994) (lf 11678277678)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 3244315) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 16241942642) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 5436465223) (lf 3522847)) (node (lf 5301854215) (lf 63225878454323) (lf 52232775720983) (lf 3391835)) (node (lf 101715094462613) (lf 846779546229620890) (lf 6376087631) (lf 9664225296)) (node (lf 18143888220177) (lf 127008023044231) (lf 130307900154029) (lf 1597475))) (node (node (node (lf 10134560903) (lf 126458467762266) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 14027448521) (lf 3522863)) (node (lf 3422773267) (lf 6863008549520194945170) (lf 1777753) (lf 3506535)) (node (lf 32437673615379) (lf 499741) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 434221) (lf 15638143177) (lf 16376553682) (lf 16241680498))) (node (node (lf 900812294115631238) (lf 1433647) (lf 120410819158163) (lf 3350935)) (node (lf 99516071190675) (lf 16443154581) (lf 51133398278219) (lf 3539315)) (node (lf 981886983818403978) (lf 811075) (lf 128108608413863) (lf 102265050841116)) (node (lf 30239724199943) (lf 120410282221707) (lf 206715971502168) (lf 113261912113206))) (node (node (lf 86321394720907) (lf 3288719401) (lf 6241820693) (lf 3162443)) (node (lf 47832446984199) (lf 100617260679318) (lf 1810525) (lf 3539325)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 128108407095464) (lf 548894)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 3293443) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 15369617486) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 114363102478534) (lf 3260709)) (node (lf 114908697043081) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3539291)) (node (lf 119309428007061) (lf 846779546229620890) (lf 6375989279) (lf 119856431841296)) (node (lf 88521223381137) (lf 1646665) (lf 7315726385) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 941365585509941392) (lf 3522869)) (node (lf 10403094675) (lf 4094074931) (lf 5973385241) (lf 3457387)) (node (lf 50031738740763) (lf 103916332548252) (lf 893029) (lf 117657945423896)) (node (lf 1482915) (lf 50033081294923) (lf 16309174450) (lf 13087653934))) (node (node (lf 352267) (lf 3154468903) (lf 133605092909203) (lf 3473729)) (node (lf 954862087519248530) (lf 170427993702422) (lf 12765570287955625001034) (lf 3424633)) (node (lf 85835946946058649289785356) (lf 11953940565911115726914) (lf 127558852591782) (lf 117658213859356)) (node (lf 88859811084653856798556166) (lf 129206509461643) (lf 7852630109) (lf 15369420854))) (node (node (lf 112710479126669) (lf 401453) (lf 14295916693) (lf 3457359)) (node (lf 118207768879239) (lf 101716906541208) (lf 6241820701) (lf 3441023)) (node (lf 2214846487) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 14630469662)) (node (lf 11342766217) (lf 13758980237) (lf 3449251) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 119861129461846) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 13893189830) (lf 3211559)) (node (lf 936836693155217544) (lf 133602945179827) (lf 119311441748167) (lf 3514795)) (node (lf 7969822190145161576596) (lf 4094124077) (lf 1810641) (lf 128652524994576)) (node (lf 1335331) (lf 7047094345) (lf 202317387923504) (lf 1876003))) (node (node (node (lf 92918464454791) (lf 16242221170) (lf 92918464454791) (lf 92918464454791)) (lf 15906218155) (lf 50033618214931) (lf 3473719)) (node (lf 12013723795) (lf 12685058227) (lf 119311441764505) (lf 3408241)) (node (lf 102814874558603) (lf 21475328048) (lf 2007269) (lf 126454038577176)) (node (lf 1482925) (lf 58829979607051) (lf 7852679221) (lf 11677769774))) (node (node (lf 5033517067) (lf 96768768688294) (lf 8929206032956583854226) (lf 3195205)) (node (lf 47830836387863) (lf 101717107957911) (lf 121510733439179) (lf 3539321)) (node (lf 121508719730843) (lf 1679561) (lf 7047274537) (lf 126454307012636)) (node (lf 100616656707719) (lf 8634058123378647646346) (lf 208914994659388) (lf 12482797626))) (node (node (lf 2080514059) (lf 97318524493969) (lf 14832803989) (lf 3359063)) (node (lf 819738705199775878) (lf 1414163272303001642) (lf 14832853197) (lf 83572547584016)) (node (lf 10551960966121102983190) (lf 127007486189767) (lf 15839617194) (lf 15704342558)) (node (lf 15637815465) (lf 15906611405) (lf 3383707) (lf 1876035)))) (node (node (node (node (lf 319495) (lf 128657222615126) (lf 319495) (lf 319495)) (lf 8633859947400709554314) (lf 5436465169) (lf 3326251)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 118761685926038) (lf 3359079)) (node (lf 1269787) (lf 4094124077) (lf 120960776274080) (lf 10200834072)) (node (lf 811043) (lf 13490512009) (lf 1666395641519816786) (lf 15436374118))) (node (node (lf 92919001391241) (lf 12684992653) (lf 120410953392339) (lf 3391803)) (node (lf 14161436819) (lf 12416622741) (lf 14564368537) (lf 3539313)) (node (lf 120409073868939) (lf 1597507) (lf 1612345848116297798) (lf 10469269532)) (node (lf 1368103) (lf 120410416455883) (lf 134706416615636) (lf 133052584837166))) (node (node (lf 11476885643) (lf 11745444006) (lf 6241820755) (lf 3162439)) (node (lf 47832446984211) (lf 101167352135846) (lf 120960977617098) (lf 3391869)) (node (lf 8117288054694580748428) (lf 1876173) (lf 128108608430249) (lf 1335326)) (node (lf 127005338427527) (lf 6241755211) (lf 3187075) (lf 119859250413626))) (node (node (lf 5301985297) (lf 97318323159184) (lf 52232775721043) (lf 3539287)) (node (lf 963870385950048390) (lf 103916399648939) (lf 14832803997) (lf 10939924496)) (node (lf 2214846493) (lf 127007083520135) (lf 1941613) (lf 12214255651)) (node (lf 8560118009301034123400) (lf 1695823) (lf 3375389) (lf 15436636262))))) (node (node (node (node (node (lf 1204359) (lf 117661569302606) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 5302214727) (lf 3178789)) (node (lf 5301985311) (lf 32439284424723) (lf 48934106488855) (lf 3440987)) (node (lf 101715094462601) (lf 103366643826858) (lf 6376087583) (lf 13087408144)) (node (lf 2214830105) (lf 7896134315035445444742) (lf 130307833233612) (lf 1335363))) (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 14027448465) (lf 3162419)) (node (lf 5570256915) (lf 8929043885775664726162) (lf 5973401685) (lf 3539303)) (node (lf 50029859659795) (lf 103916399665309) (lf 1876069) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 16376553650) (lf 100067235512366))) (node (node (lf 900812294652502150) (lf 26941189349415) (lf 133604958691475) (lf 3375425)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 51133398278171) (lf 3252619)) (node (lf 981886983751221386) (lf 1630403) (lf 15571148998) (lf 10469531676)) (node (lf 56628540203047) (lf 129206375243915) (lf 25233883240) (lf 117659958689846))) (node (node (lf 95117487743115) (lf 3288719401) (lf 14564368595) (lf 3244363)) (node (lf 100615582834835) (lf 101717107974297) (lf 6241869909) (lf 3359103)) (node (lf 18144022454295) (lf 56630687899719) (lf 1925227) (lf 1597470)) (node (lf 1384489) (lf 14027432139) (lf 3326211) (lf 133053390143546)))) (node (node (node (node (lf 1335435) (lf 126457662455886) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 114363102478534) (lf 3309861)) (node (lf 114910844559501) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3244381)) (node (lf 119309428007049) (lf 102816283967642) (lf 12913148743045081579550) (lf 9664503824)) (node (lf 10805813401) (lf 5436416071) (lf 7047094321) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 1728595) (lf 3359031)) (node (lf 12013707411) (lf 7852236853) (lf 5973286937) (lf 3539307)) (node (lf 85232590957988797898440714) (lf 103916332482716) (lf 958565) (lf 119856968712216)) (node (lf 1417385) (lf 58829979623499) (lf 2007157) (lf 113261375242286))) (node (node (lf 614411) (lf 1360113478899417126) (lf 133605361344659) (lf 3522881)) (node (lf 1237015) (lf 170427993604118) (lf 12765570287955625000986) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 1646787) (lf 15503769766) (lf 119857237147676)) (node (lf 100617059377319) (lf 129207314768011) (lf 7852630077) (lf 126456051843126))) (node (node (lf 112711552868493) (lf 401449) (lf 14832836821) (lf 3490127)) (node (lf 118209782161559) (lf 1531963) (lf 6241755165) (lf 3473791)) (node (lf 52229017165847) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 827422)) (node (lf 15637749927) (lf 14832771277) (lf 3482023) (lf 14362894422)))) (node (node (node (node (lf 873787397950750854) (lf 14362124374) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361715851) (lf 1712209) (lf 3162411)) (node (lf 936845489248239752) (lf 102816485367955) (lf 119311441748119) (lf 3162467)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 1777873) (lf 133050571571216)) (node (lf 319523) (lf 14027399367) (lf 202317119488048) (lf 1335397))) (node (node (node (lf 110510650499207) (lf 128658296356966) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 102157552558725185994768402) (lf 3506487)) (node (lf 14161207443) (lf 12148170901) (lf 14564384969) (lf 3441009)) (node (lf 120407060603019) (lf 21475328032) (lf 1892455) (lf 128653061865496)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 958549) (lf 15369355310))) (node (node (lf 10403029131) (lf 96768768688294) (lf 8929206034056095482002) (lf 3227973)) (node (lf 47832447000599) (lf 101717107859607) (lf 121510733439131) (lf 3187075)) (node (lf 121506572181645) (lf 1745097) (lf 7047274537) (lf 128653330300956)) (node (lf 127005875314855) (lf 8634058124478159274122) (lf 208914457788476) (lf 13087752250))) (node (node (lf 2080514055) (lf 97318457409704) (lf 16443416725) (lf 3408215)) (node (lf 963853893275631750) (lf 1414163272303001626) (lf 14832853149) (lf 85771570872336)) (node (lf 1318945) (lf 113812943986823) (lf 129758144315562) (lf 16241279006)) (node (lf 12416524425) (lf 14832738445) (lf 3244303) (lf 1597541)))) (node (node (node (node (lf 581639) (lf 133055269191766) (lf 581639) (lf 581639)) (lf 8633913990596238000266) (lf 12396576851988690042896) (lf 3359023)) (node (lf 1204243) (lf 133603213631667) (lf 972895731106496662) (lf 3408231)) (node (lf 32437673631771) (lf 4094124061) (lf 63229100089443) (lf 10939990040)) (node (lf 1368227) (lf 14564335817) (lf 1666395641519816754) (lf 15704342563))) (node (node (lf 110511187435657) (lf 15906349229) (lf 133605092925651) (lf 3440955)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 14564270233) (lf 3359091)) (node (lf 837755303000948874) (lf 581699) (lf 1612345848116297766) (lf 10940022812)) (node (lf 30239724216359) (lf 129206509478091) (lf 134706416615604) (lf 102266795671606))) (node (node (lf 13624369291) (lf 1450033) (lf 6241853525) (lf 3211591)) (node (lf 30238650327047) (lf 101167352135830) (lf 120960977617050) (lf 3416479)) (node (lf 8117414157133615939732) (lf 1876181) (lf 128108541542600) (lf 11677319198)) (node (lf 127005875298439) (lf 7315497035) (lf 3195139) (lf 12483076154))) (node (node (lf 3154370571) (lf 1466419) (lf 48934106587207) (lf 3178841)) (node (lf 1253401) (lf 103916399648923) (lf 14832738461) (lf 95667175669776)) (node (lf 18144022437905) (lf 127008023109831) (lf 893035) (lf 12215148598)) (node (lf 1400875) (lf 44535523139655) (lf 3359007) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfa41ec4490935 0x14fa41fc27104d2 0xd82420c197033a 0xe5c2084843873e) (w 0x20fc2cb4845882a 0x2126374869c908f 0x18822ffc6e90bfd 0x1ba4323484b8d9e)) (q (w 0x213e0968174909b 0x193a428c4230821 0x214e19d864f8be6 0x1b3242ac11d0611) (w 0x216632588578d9e 0x1b3636686cf0d6d 0xd8242dc2710675 0x1ba430f485d8976))) (q (q (w 0x1712430c6c910bf 0x4b43f148638aa6 0x1b9c2ec4865904a 0x1ba436448678bea) (w 0x21ae37486e690d3 0x218c29e88490d91 0x1ba431d486d8aa6 0x1964349860e8c77)) (q (w 0x1b22437c34d034e 0x21ce2e4887190ce 0x1b2243ac5ef0d45 0x21c4431486b90d6) (w 0x21e636485c690ef 0x18ba30fc84d0c3d 0xf2426e486990d2 0x21f624c841490f7)))) (q (q (q (w 0x137243fc1ef0ac9 0xf9c42148818892 0x104a442c4131107 0x1ba4359488787ce) (w 0x165c445c6e71113 0xb7a446c5530bb2 0x16b2447c0e70542 0x17c436948918542)) (q (w 0x18162f986048da7 0x972449c1ff0ae9 0x225e0ec8895842a 0xc2a44cc1c7049d) (w 0xa7c16f489b83fe 0x227e20b8412913b 0xcea450c29f060d 0x1bc42ec48a384d2))) (q (q (w 0x229e30185f1114b 0x1232454c3630825 0xc5c3a748ab86c6 0x8543b148ad866e) (w 0x3b425048af8ebe 0x221644284149163 0xb72459c3cb0829 0x154c42348b583f2)) (q (w 0x22de0ee854c908f 0x22e60d182a3002d 0x189a45dc4270825 0xa3430386278dae) (w 0xc6419a428d834e 0x22fe15f85c0917b 0x23062dc831b0ba5 0x230e133855b0b25))))) (q (q (q (q (w 0x1282462c027008d 0x1a721cfc397073e 0x231e2c8869d9112 0x154c2e586cd0b25) (w 0xc4442a48c98afe 0x232e31d864690ab 0x1a3c466c6c70cad 0x1522278c4f1069a)) (q (w 0x1e3c00b468f83b6 0x17d436d48cf8fde 0x234e174811091a3 0x18ca337c6950cdd) (w 0x1b7c32445ed8bda 0x140c3b648d58dba 0x4cc09b801691af 0x236e374868291b3))) (q (q (w 0x1f7246ec6df0c79 0x23663eb878311b2 0x1e4e3f98793002d 0x236409c8131026a) (w 0x237e46d86da91b3 0x23863eb8783002d 0x1032471c42506c1 0x13d447148e586fe)) (q (w 0x1bb637685d891c7 0x205242ec4b510b9 0x188a473c5050a12 0x340a148e98bde) (w 0x10841b04143828a 0x1da42858806828b 0x4400a813e91d7 0x1434284876a91db)))) (q (q (q (w 0x1e6400b48eb91d6 0xd241a584dc8f33 0x18be374862e91df 0x1722369c6d30b91) (w 0x18bc32348f190b2 0x23d613f82f691e7 0x19d233cc6cf0cf1 0x23e636488f78dd2)) (q (w 0x1dfe3e1877f002d 0x188c47dc6bb0ddd 0x17cc31246238bb2 0x1b4e369867a8c4b) (w 0xb92106c20d04b1 0x1b7c36e48fd83b6 0x17c62f8860291ff 0x18a2301c84d0ce9))) (q (q (w 0x178e306828f0bc6 0x1e3e40c878f0375 0x1842480c6530699 0x169a2f4c1a70bd2) (w 0x17418346118a6a 0x112c24e49038612 0x67c0d182e4920b 0xd1c1a584a2920f)) (q (w 0x242e10a85769213 0x96a486c0b9002d 0x1ba4335490f83b6 0x244e36f86849223) (w 0xdfc20946778cee 0x245e1b98412922b 0x1ec2319c84b0c65 0xe2a425c75f0a16)))))) (q (q (q (q (q (w 0x142c40c438b868e 0x14343af49198ee2 0x235c3b5491b8f5e 0x142c283881491af) (w 0x108420848d791ae 0x247e1e584dc923b 0x24863b3850b0fdd 0x2092491c1db04b9)) (q (w 0x213437349258866 0xc94426c5d90672 0x24a61928740924f 0x1502495c3470a9d) (w 0x1eb400b492d8aa6 0x241c00b492f8ef6 0x1e2c00b49079212 0x147c3ba478b8fd6))) (q (q (w 0x332499c7771263 0x14d42d24935856e 0x24e61098258926f 0x12d449dc4410939) (w 0x78e0cf81e2927b 0xb7a378c6950de1 0x1ae249fc0e7053a 0xfc42c549418bde)) (q (w 0x1ba435449438a66 0x104a4a3c6c9128b 0x80c17c49498706 0x97c12d494b863e) (w 0x1b0e36786c2929b 0x1aa24a7c0590125 0x254e2c989519112 0x1afa4aac9470b8d)))) (q (q (q (w 0x256632389578dd2 0xbaa4adc3810825 0xcda4aec1af036a 0x71c412495f91aa) (w 0x255c35949618f92 0x1b0436f863092c7 0x234646886be92cb 0xc224b3c6c90b95)) (q (w 0x1b2a4b4c2b30576 0x171c2e8896b91fe 0x25be105825892db 0xcdc4b8c8cb05ed) (w 0x25d636b85da92e7 0x25de0d380030c0e 0x1b224bcc6df0d81 0x1214166497b92ae))) (q (q (w 0x17ac36486310b92 0x121635f86c10bea 0x11f416688690b91 0x121624285a10916) (w 0x122e36086df0d3d 0x176e2ee85db0005 0x15aa2eec3970715 0x1ad22f5c5f50d52)) (q (w 0xb4209463191fe 0x1afe2d885a08d53 0x1b0616788690b95 0x177620a85dd0821) (w 0xc3a10fc22f043d 0x17cc321486980c2 0x150e0e385428be7 0x18d24bec63b0db5))))) (q (q (q (q (w 0x17c2bd497f8bde 0xf2420a498180ba 0x12162d884849307 0x19aa4c2c5530b95) (w 0x17bc326466b9112 0x2226017825a8bdf 0x1ae24c3c21504b1 0x1ae619d85ef8bde)) (q (w 0xa242d149898b2a 0xcdc47982cc9317 0x263e09d84de931b 0x1904356c6bb0d59) (w 0x8c411b82589323 0x26560f482589327 0xbda4bfc97f0d45 0x264417c49978512))) (q (q (w 0x1b7c35549998ada 0xbe44c8856a8d57 0x266e2f982f49323 0x26761a4834b09c5) (w 0x194c332c6d70cc9 0x238a1dbc34d076e 0xf2427148e389e6 0x6841878782933f)) (q (w 0x15442e54783802e 0x268e2bf85d69343 0x104a4d2c83f0b25 0xdd420949a78a36) (w 0xdcc25983609353 0x12824d5c4a3093a 0x138a4d6c4b706e6 0x15fc2ca49af8892)))) (q (q (q (w 0x1a8636786a09363 0x1382367c37f0829 0x13d41b049b389ea 0x26de27a84dc936b) (w 0x26e6015802f0945 0x9624ddc46f06c1 0x6d413e49bd80ba 0x270625984a0937f)) (q (w 0x270e25984b706c1 0x93a4e2c3810945 0xbb2319c2cf0c66 0x11a41b049c7835e) (w 0x272e27989b49393 0x165a4e6c4ab0b91 0x9e24a6c847129a 0x103a13cc27b035e))) (q (q (w 0x103a13dc49b09aa 0x102c24d49cf877a 0x274e02f841093a3 0x25fe2a0897f059d) (w 0x15224eac6ad0ad9 0x10940a249d783c2 0x27661a38414828b 0xb9416f81eb03c5)) (q (w 0x1ca438f801693b7 0x27661a489d88e3f 0x17d62fa86db0bad 0xd3400189750ca5) (w 0xa04143897692eb 0x277616185c092ef 0xb920d4c1a9002d 0x140c40349df853e))))))) (q (q (q (q (q (q (w 0xc3a473c8e71012 0x18ec35949e1853e 0x1ebc28487b093c7 0x1ec428187b28a13) (w 0x279e224849c93cb 0x1692458c85d1161 0x110c26f89e988e6 0x25c64b8833893d7)) (q (w 0x12724f6c3c90819 0x69a4f7c4a30732 0x96441f45e38bc6 0xfa426f49f184be) (w 0x3540ba49f389c6 0xa7c2d649f58a16 0xa4e14982de93ef 0x21ca4fcc6df0c01))) (q (q (w 0x244c37549fb8b62 0x27fe2ec84cd13fb 0xeb61d683b312e9 0x137c26e805f07a5) (w 0x280e19283369403 0x1a0a478c8f1066d 0x1a0e26685f58bea 0x11a502c57f0ad1)) (q (w 0x1a12503c029073a 0x233433849f993f2 0x116c466c41f069a 0x10c44ba4a098726) (w 0x12f41b04a0b886a 0x4842684a0d897e 0xb0c1834a0f8762 0x47c0ba4a118572)))) (q (q (q (w 0x1bd40bd87189427 0x26564ca825c82f7 0x104250ac6eb0bb1 0x7dc0224a178756) (w 0x286e41f833a9433 0x1ba428e8647084e 0x17644fd86e7094a 0x287e1de8850943b)) (q (w 0x1554510c26f0b25 0x1964349860f034e 0x11841578323069a 0x1acc36d85d10bae) (w 0x155614f85a6855f 0x2882511c321066d 0x9fc2d44a218ab6 0x289e188830a944b))) (q (q (w 0x78a514c21913c1 0x58c3a04a2b83d2 0x17442e984eb0622 0x1764378867a945b) (w 0x213a517c4910de3 0xba417148a7914e 0x1b7c3754a3183aa 0x28ce2ec86dd8dba)) (q (w 0x196c1a64a358ba2 0x28de36d85d28cb7 0x151c51cc02f0a91 0xd6c2c581af0aca) (w 0x176447d86a29477 0x15ea351c5530a7a 0xd6c3db858b046a 0x235646a85d691f7))))) (q (q (q (q (w 0x1aec377c6ef0bb1 0x1a8e35187b88d77 0x19ea463c8c70a79 0x38c5174a3d8d2a) (w 0x176436e85d6945f 0x290610c88b8947f 0x1bca521c4eb0e81 0xbee2ec82fb0be6)) (q (w 0xe2405a83cd002d 0x1742522c49b093a 0x1b9c27586e90db6 0x9040b185d90e82) (w 0x5c2c580b9047e 0x1eb43db877b079a 0x1b7c50a4a478afa 0x17c5198a2c9493))) (q (q (w 0x279452383d100b6 0xd6c2be87ad0f66 0x11cc23b85af0b5a 0x243426f4a2d8b4a) (w 0x11cc5228a2d079e 0x1dec2d285ad08e2 0x164247dc8fb0f5a 0x18e2486c8630d9a)) (q (w 0xb343798a2d8ca2 0x292e06b8a478bb2 0x293624d802d0939 0x1472445c88b0bb1) (w 0x21ac2e34a4f8326 0x1b742e9486b8bb2 0x154c43546dd8bb2 0x11c452689e514a3)))) (q (q (q (w 0x23ec3dc85a50b5e 0x294c27984dc94a7 0x29342848a5094ab 0xf242d285af08e2) (w 0x23ec3dc8a5314aa 0x2946181821a91f7 0x782529c3070f51 0x29562b2854905b2)) (q (w 0x127452a81af0b15 0x1dec3db8a3b06b6 0x23ec2d285ad08e2 0xf34150801694ab) (w 0x151c2a4838703c2 0x6bc11a85650af6 0x296651682d094af 0x1eb452a8a570b15))) (q (q (w 0x1dec3db8a3b06b6 0x126a47dc8fb0b5a 0x126a51dca4d0712 0xb41714a55894a) (w 0x170252dc02f14af 0x4b43af4a5d8572 0xac0f14a5f85ee 0x2942530c2dd05be)) (q (w 0x29742d64a5180ba 0x1edc47d8a5d8b4a 0xc4418c8a5291f7 0x298e1f8841094a7) (w 0x172a532c0e302e9 0x299e252887190e2 0x290a534c1930e41 0xe4c41f82af0322)))))) (q (q (q (q (q (w 0x1acc4b385910b26 0x14742ec86e70dd2 0x10443d7850514ce 0x1de43d584490f66) (w 0xf643dc85530f6a 0x1a5c36b8652855f 0x16dc2928a43869a 0x1644431853d0836)) (q (w 0x1a5435986c90d4a 0x123433a867b0dd2 0x231a33ac3690aa6 0x1a4c20e86990a4a) (w 0x1c840c986590dfe 0x129c255851d069a 0xda433a84a50952 0x1ec420887af0a12))) (q (q (w 0xfac1fa83f1055e 0x1ed43bc87ab07b2 0x10bc2be85670b32 0xabe3dc855311f6) (w 0x63c39084ab10e1 0xeac4ff84eb0e82 0x27943d885530822 0x147421787b9087e)) (q (w 0x119c23484430f66 0xabc47d87ad06c2 0x23dc4b346758f6e 0x1a0a352c48d0cf7) (w 0x24a42bd84eb0756 0x12ac390818f0e82 0x19d43d783690d4a 0x154c28e858b046a)))) (q (q (q (w 0x1ecc21f89e50f62 0xd8423384690886 0x1ee415787b70f5a 0x19d62be88fb085e) (w 0x105c352c88b0b21 0x279433a857d0aa6 0xabc1b08443087e 0x1ee447d87ad0f6e)) (q (w 0x19d62a9853c855f 0xb8a463c1930dfd 0x2dc16f4a6783e2 0x29b61d5857a94d7) (w 0x15ea537c02d05c9 0xfac2c2800d0436 0x1522538c36108a2 0x29442704a7383ae))) (q (q (w 0xfac1fa85850af6 0xd32528c44306c2 0xf341c346578cae 0x151c2a4802f002e) (w 0x6bc11a85650af6 0x1524017838694eb 0x29e62a88a778a8e 0x153a53dc3830a9d)) (q (w 0x18f243fc54710fe 0x292617c863d9492 0x1ea43af8319025a 0x14142bd81ff0432) (w 0xd843d7801707d6 0x10fc226837f070a 0x23ec3d687b70ef6 0x29fe161830894fb))))) (q (q (q (q (w 0x2ec05e85a70b82 0x1eb43bd845114e2 0x21fc53e84c111f6 0x162a538c2af0f6e) (w 0x29c41ad844714ea 0x29f447d87ad0ef6 0x29c615787b710fe 0x6c400b85651471)) (q (w 0x15ec27085c100ba 0x29441f583f50b4e 0x1ecc221844f06c2 0x1edc3bd887f14e2) (w 0xabe15788fb0f5a 0x104247dc3cd0821 0x29461b08145077e 0x158a4dbc3c3136d))) (q (q (w 0x4b4268456383de 0x196632c834c94e3 0x297248ec3bf1239 0x61c19b4a758f6e) (w 0x1a2e34a868a94fb 0x19b234ac13d09c5 0x38c166466d8d76 0x293452285728d77)) (q (w 0x2a0643b87b8948b 0x28ea541c0c908f1 0x1eb42848a858966 0xb3424385ca950f) (w 0xc6452f44878f4e 0x190c243829f0f52 0x1ba432886c90c72 0x154c2ec86e70de6)))) (q (q (q (w 0x121e13f87b90d46 0x15d42b9806107a1 0x160427485d08c73 0x1b6c329834d0c87) (w 0x1b9c34b86e90dae 0x2a042ec85250952 0x1ed43bc87ab090e 0x16b4243c5670b32)) (q (w 0x169453a85af08b2 0x18f417b46538f62 0x12cc52285ac8c7b 0x29d415787ad0ef6) (w 0x231c28e46538ca6 0x1022463c417083a 0x24a4478466d8cda 0x1c840bb81910956))) (q (q (w 0x1074463851d0dfe 0x1ee41b4866d082e 0x137443d83ab0f5e 0x29d42d285af08e6) (w 0x19b63d886530f66 0x19b4522c4710b49 0x21ec51d466d94ea 0x19b452fc4b309e6)) (q (w 0x1eb453a86530f66 0x2794279887a8ca7 0x2a26283875e8cdb 0x1eb452f8a8b8f66) (w 0x29d43298a870cda 0x19b608e84ce8ca7 0x27f62ec89fd099d 0x29da52fc3690811)))))))) (q (q (q (q (q (q (q (w 0x86c52681af0aca 0x137c05c8303002e 0x275a53ac06107a2 0x86c15081af0aca) (w 0x29d41c188b9002e 0xd6c238847310fe 0x275e03085ad0b4a 0x29d617e82310435)) (q (w 0x1eb43db877b13ad 0x15d42b987b714ba 0x126a329c2af0ca6 0x6444d249d786fe) (w 0x121c3a085cd02be 0x133426984eb023a 0x1ba436f86b30d0a 0x154c2ec86e70dd6))) (q (q (w 0x15cc03083ab14ea 0x10bc157877b0aea 0x11b422c87b30f72 0x1edc3d6836108d2) (w 0xd8423585a70ca6 0x1ec432987ad0f6e 0x7b4462448793ca 0x1b7e05789348d0b)) (q (w 0x782154c1a30551 0x14d42de41e1833e 0x11461a584508b7b 0xa9a1c3c347070d) (w 0xd2c22a42a78346 0x86e0d0821a88ab 0xf4210ec1a10439 0xd2c22943d18692)))) (q (q (q (w 0x115e1a5845688a7 0xe220f2c19f03c9 0x14d42df4389868e 0xa960d182a48b7f) (w 0x1702373c535117d 0x68411045c18a6a 0xf561a483d48443 0xf5a1e9c34907a5)) (q (w 0xd2444143d78692 0x158629885608dd3 0x15922afc5310abd 0x14cc2c545658a62) (w 0x161e29985868b17 0x87a2c4c5330b11 0x11cc4ee421f8342 0x1dee0d18a748dd7))) (q (q (w 0xdc2103c199040d 0xd041dd4371867e 0xee61a083b88777 0xa3a104c1990411) (w 0x65c0e5428f8336 0x10ee1a1843a8397 0x10e221bc343086d 0x66410244398686)) (q (w 0x7360cb81cc840b 0xdb21b7c33f06dd 0x674291436d867e 0x14860ce85208a47) (w 0x24f2292c19d0a49 0x141c427488381d2 0x22fe0758a30909f 0x2822146c19b0519))))) (q (q (q (q (w 0x24244d548c58686 0xeb61a083ac926b 0xa49ec3431415 0x179c00145e58bca) (w 0x177e2ef80028bcf 0x69a001c5e10005 0x18240d345e18c0e 0x182630581a68c0f)) (q (w 0x69a305c60d034d 0x18b415841a78c1e 0xd3632a834c8563 0x1762287c6910a1d) (w 0x194415845d98de6 0x183636b86968563 0x184a307c6d70cb9 0x1b5c30b46138dae))) (q (q (w 0x143e36b850e8c2f 0x181a2efc6d90bbd 0x1b641a646078db2 0xe3638002869b) (w 0x195a304c6c70c11 0x1ac4305462d8d8e 0x194634986608c17 0x19622f2c6930bc9)) (q (w 0x191430e46558d26 0x179e32285e68c3b 0x5a0cfc19f002d 0x65400b41ad835a) (w 0x6860d08016832b 0x5a0d1c1a3002d 0x1e1c00b41ab8356 0x195e3cb80168c8b)))) (q (q (q (w 0x5a32cc75d002d 0x1e9400b465d8f3a 0x1a4639f80168cc3 0x5a349c7a1002d) (w 0x240dd40178dfa 0x3e00781ba8013 0x6ea009c0130375 0xd1429141bb8f12)) (q (w 0x14861a285208a47 0x148a292c3450a49 0x14a429045238a52 0x149629485248a43) (w 0x1baa34bc7f90f31 0x1e140ca46b18a6a 0x191619e8644832b 0x6ea32bc7f70cad))) (q (q (w 0x1d9c32c41bb8ff2 0x19763fe865c8cb3 0x1a42330c8050cc1 0x200434946918e92) (w 0x5e38380168d27 0x28ba363c50b14c9 0x110c24346d78a16 0x1eb43298361087e)) (q (w 0x129c32a44878f6e 0x1bae24686d98952 0x1bb429286790d32 0x16643d587b50d46) (w 0x121c1ec842f0ace 0x29443d783690ca6 0x1edc3d689e50f62 0x1a8e243835b0f72)))))) (q (q (q (q (q (w 0x1bce282891d0f5d 0x1bf620b8429108d 0x63c0b182b70195 0x1474275811d0e82) (w 0xfa426684d30ef6 0x15d41d583ed078e 0x1bcc1ad842f0ae6 0x12942e543c78b4e)) (q (w 0x1d761b1840c8e7f 0x1bb442b873f078d 0x1bbc4a086fd0aa6 0x1bcc3dc8a151226) (w 0x16bc2e343c7889a 0x154c3768857078e 0x194c37982af0f72 0xf1e3d986a3090e))) (q (q (w 0x19e426981730925 0x1a8e50a86ed1226 0xabc1e383c30ae5 0xe0c43f43c7890e) (w 0x110c22383d10342 0xa92243c06106c2 0xe1422846f383be 0x67a3bdc0bd0346)) (q (w 0xc242a480bb005e 0x6d416185650436 0x1dec2d385c10362 0x121c1ad83c310fe) (w 0x18432987b70f5a 0xf1c15785730aea 0x121e1d88a5e878f 0x154c3c3c57f0b21)))) (q (q (q (w 0x21aa3c4c3c70f76 0x16942d785531512 0x1e223cbc7b30f72 0x105c3dc86ef1282) (w 0x12ac534883e8f13 0x14744a089670b26 0x154c3c486ef10ce 0x119c3d889e50afe)) (q (w 0x1ee43cb8469087e 0x1edc1b083c70f76 0x212c43547898f5a 0xf2c0d18a4d0aa6) (w 0x137450085af08e2 0x13cc2d685a50172 0xd843c4844313d6 0xf1c3dc87ad0f6e))) (q (q (w 0x1e5e01381e28f13 0x1e6600780090345 0x1eba3cec3c10821 0x1e863af86ff00f6) (w 0x1e9600380b713b5 0xc3c18482310439 0x269600680bb043b 0x133a4d5c8670c8d)) (q (w 0x1b6c48985d510aa 0x165242ac867142a 0xbcc2b649dd9116 0x18ae2f2862a9413) (w 0x17a432d83930b95 0x16442c9826d04de 0x1acc36485b90b6e 0x1eac3da886710d6))))) (q (q (q (q (w 0x24ba505c5530ef2 0x104c20883810782 0x27943d7844d0842 0x29742bf8a0b0a0a) (w 0x1eec3dc87b70f66 0x1e241ec835b078e 0x172447c848e9417 0x1bf4284888a91f3)) (q (w 0x9bc0d34a2f8842 0x164c36c826d1463 0x21ac35989670b72 0x1de43d587b510ce) (w 0x297e1de841092cf 0x28bc52f850912cd 0x15fc22485530f62 0xd6c1ec8a0b14ba))) (q (q (w 0x1eec3dc87b70f12 0x11a44f44789878e 0x169c23585ac92cf 0x281435686ee88d7) (w 0x28043d949e98f76 0x1ebc2848505087e 0x10fc4f24a0b8f5a 0x15444354a2f8886)) (q (w 0x1eb42d28a770b5e 0x154416c854894cb 0x33c523886b0f4e 0x11ac2d285af04fe) (w 0x1edc1b08a65093a 0x1d7a53ac7890f5a 0xec443f83630d46 0x110c21f87b30f62)))) (q (q (q (w 0x1e243d787b7085e 0x2992543c3c70f76 0x1e245438a750966 0x29963d687b706c2) (w 0x13f453ac929147d 0x20fc2ca4a8789ca 0x2a3e20b8427151b 0x15fc43386b3142e)) (q (w 0x2a4619185e8942f 0x16bc43585d30ab6 0x148c2d28a230d36 0x191c2cc87790f6a) (w 0x27a2549c8670db6 0x14740bb8a93142e 0x14dc43386b3151e 0x29143dd857f150e))) (q (q (w 0x20fc4948338942f 0x2a1e0c9818f148b 0xd8c24684ab0e42 0x2a3c28e817710fe) (w 0x1bb432386b30cf2 0x10fc23387b110ce 0x299450b842f08d2 0x1eb43db83610f12)) (q (w 0x285e1e387bb0afe 0x275a505c9671415 0x28bc505884b0966 0xd843c483c7142e) (w 0x1342505c7ad0f6e 0x13ac09185d711be 0xd8c43f4a17863e 0x22943378a2f8812))))))) (q (q (q (q (q (q (w 0x15644374a658f6e 0x13ac5074a958ab6 0x2a6621785a4952f 0x16543598911145d) (w 0x28be20b8429107e 0x297254dc3e90821 0x24a43418a9d885e 0xd6c3db84e509fe)) (q (w 0x13ac2fa8a0e953f 0x26222fac7411252 0x64437f883f083a 0x17d43af498982ee) (w 0x28bc54f851d1312 0x1e243db83b10afe 0x17d61e387bb1416 0x262627284ff14e9))) (q (q (w 0x1d0449484eb147d 0x28be4d5833a941f 0x2a7e0c88a75907e 0x1474507c177141e) (w 0x1ebc210857f1312 0xf1c3dd8a0b0bea 0x262605b84508beb 0x174a550c0bd08a1)) (q (w 0x10bc4554aa38c62 0x229451e8a5d10fe 0x1eba455c7b70f62 0x2a961d583b111ca) (w 0x2a4c553c49510fd 0x15fc29b87b713d2 0x1eec55281810f76 0x22ac25c87210ebe)))) (q (q (q (w 0x282c1ad87890a2e 0x17d61e385f5094a 0x27a619d88590b95 0x16a2549c5e70ce5) (w 0x6f42a64aa5885e 0x2aae1b18aa98aa2 0x169a556c6470675 0x15fc51f4aaf84fe)) (q (w 0x15fc4ee4a3f8f76 0x105c214883f13bb 0xf1e50583c70f76 0x2a1a558ca030e81) (w 0x12ac28e872102ee 0x219c32388ab094a 0x13d41ad87890f62 0xf1c50585f50f66))) (q (q (w 0xc6409c87a8878f 0x22ae50183370e82 0x22ae45581810ebd 0xf1c543c44914b9) (w 0x17d43d9835b0f6e 0x118c43743c79416 0x2ace1f384dc8beb 0x14143d784211229)) (q (w 0x14224f2c7b313ca 0xf9c21084dd0892 0x297c2844ab589ea 0x13741de891a8a13) (w 0x13d455a85090892 0x1e2450583c713ca 0x22942f88174878f 0x1e261b184088a13))))) (q (q (q (q (w 0x24a44f2ca330ba9 0x16c427e84e51417 0x1eb43db83610f7a 0x13cc3d98a89078e) (w 0x2a263d687b706c2 0x133a55ac64f066d 0x19dc24748df91be 0x10cc25580d5099e)) (q (w 0x23e606b88f8956f 0x1a0e2bf83b10d05 0x175255cc9ab066d 0x237e18f812311be) (w 0x19ae2c8866b0811 0x21544bc827f0b41 0x180c19d4855942a 0x1d7c25580d5091e))) (q (q (w 0x6440c7883f0e42 0x29b4335460382ee 0x18e42be858b046a 0x1eb43dc855306d2) (w 0xd8c375466b8f5e 0x1674290887f0d32 0x28544528979147a 0x48455b46eb8a6e)) (q (w 0x29b60c9875f0e42 0x219c37586db0c85 0x1eac3da87b70cd6 0x16c421985670982) (w 0x190e20b83c70f7a 0x17441d5857d0ae5 0x192446d88ff099a 0x60c19d466b8c8e)))) (q (q (q (w 0x109c37f8ab78ebe 0x109c41f89ab0a3a 0x190e544851d0c86 0x29b4335883f0671) (w 0x180c3a0892909d6 0x10cc2d8864302ee 0x126a321c3c70f7a 0x19ae21784c50f12)) (q (w 0x162c11a8a530ba5 0x168413f86390afa 0x171a3c4c4c10f5a 0xc841918581152a) (w 0x1e2433585d50ba2 0x1b2436d89790cde 0x1ebc4338a15114a 0x11643bc87ab0f6a))) (q (q (w 0x16c43d687b706c2 0x147420b83c70f7a 0x8d42c5466b9512 0x29b62b9857b14a7) (w 0x1bfc41f89ab156d 0x2a2428e866b084e 0x280a321c6430f62 0xc942ea86e50c9e)) (q (w 0x19ae0bb85b109d6 0x5dc3358a9f0e81 0x190e1e387bd0c86 0x1ee2335c87f0f71) (w 0xec45324a9f94ee 0x2a3c3dc87af14cb 0x219c43586b30aa6 0x16c4544851d082e)))))) (q (q (q (q (q (w 0x1eec2bf83c70f7a 0x1eec2bf8a0f0c86 0x3543af46438c86 0x172436488f7091e) (w 0x12f439084a50b62 0x190c25987b10866 0x1ef43d687b706c2 0x29e42e24643878e)) (q (w 0x29e61e484e0941f 0x147c43189471409 0x26ac45549478b62 0x29d60bb8a749157) (w 0x19ae1b183690cd5 0x1edc26e83ab0812 0x44a547c8a50cde 0xa2401987a701d6))) (q (q (w 0x4e409b87a9125e 0x15fc2b987ba956f 0x2adc49485d30afa 0x1edc3354ab789b6) (w 0x138455b87208cd7 0x102424683ab0956 0x11b422285a10cd6 0x1b0c3378a8f085e)) (q (w 0x1bb445286db0cf2 0xd843d7842d10ce 0x105c2d887ad0f6e 0x1d7c0c18a1c8cd7) (w 0x1ef433584270dfe 0x1ecc544851d078e 0x17c497466b8c86 0x293426e84df0166)))) (q (q (q (w 0x1c82497c43d093a 0x137c54788ab118e 0x10bc3018ab0943b 0x5dc4338647143a) (w 0x1c840c98a74943b 0x104253ac4df1156 0x15fc36e4a8f89b6 0x13841e486dd8f76)) (q (w 0x10bc3018929151e 0x146c50e87af14ea 0x16c449787b10cd6 0x2a243d687b706c2) (w 0x190c3d983c70f7a 0x1c8445584de8cd7 0x1ecc3358467097a 0x1eb43db83610c86))) (q (q (w 0x24bc42546439512 0x12cc425466b9516 0x1edc1b086430cd6 0x237a321ca890f5a) (w 0x1604437466b89d6 0x10cc3d848df8b06 0x10bc1d584dc925f 0x29d61e48a6c943b)) (q (w 0x17be19d85ef0b2d 0x2a2609084eb099d 0x286a3d2c0bd0f49 0xc2250dc19102ee) (w 0x2ac608e8a8f84fe 0x32a55bc6c30d0d 0x2aee0b28161015a 0x2a043768857141d))))) (q (q (q (q (w 0xec44ff4a0f8f5a 0xdc600f837093ff 0x174255ec42f0999 0x156c2e34abf91fe) (w 0x2b0e2bf85d09583 0x128424d80b708a9 0x2b1e17382de958b 0x12821b8c3710811)) (q (w 0x3bc2504ac986f2 0xf841ee84089597 0x2b3e1e784e0959b 0x2a421b4ad1826e) (w 0xeea054c59f0b3a 0x15a21ddc409009e 0x126a21bc3e507ba 0xd5c3294ad386f2))) (q (q (w 0x2b0a329c7b714ba 0x4f45674ad58b62 0x8d41aa858a959f 0xabe2b9857b055e) (w 0x2b5e2a7839b0a91 0x18e256cc2c30b81 0x128256dc57307d2 0xad41534add870a)) (q (w 0x128256fc30f0616 0xdec1b04ae186f6 0x2b9613f82cc95c7 0x864573c1350615) (w 0x138405d845295d3 0x13d41e189b715d7 0xc742e94aed86b6 0x1a6c36c85e90b02)))) (q (q (q (w 0x168429082850d32 0x2b041b4847f0b3a 0x12ac39088c70812 0x1de43d587b5094a) (w 0x23fc33788730b62 0x285445286c310ae 0x1374577c3ab0dda 0x2bc62b385b10f62)) (q (w 0x13dc3a0831f13c9 0x1382579c5b109ca 0x2bc422980bb15de 0x2bb4321835715e6) (w 0x159c3de85b10f62 0x1ee437e851c95df 0x250450786eb094a 0x190c1ec86030dde))) (q (q (w 0xff43d587b50f6e 0x1ecc21985670b62 0x23fc3c446038f62 0xd543768a150d86) (w 0x10cc2d883fd0c06 0x19ac3a087b10f66 0x1ec43d984330b62 0x133c17885d48c07)) (q (w 0x1b0c48988ff0b42 0x1394375c6ed142a 0x2bbc3d984330c06 0x180e3de85b10f62) (w 0x16c42bf83190ba5 0x1eec50a88ff0f7a 0x23d2301c7a90c06 0x23d626f85a9023a))))))))) (q (q (q (q (q (q (q (q (w 0x1544507c5470f71 0x2b342c8836306d2 0x1ed42e684f10832 0x13041e3838d0f56) (w 0x2bc613788bc95df 0xcd4579c58d0b8d 0x9b445e4af58ba6 0x2bbc277865b0bd2)) (q (w 0x16e42db88df0bae 0x250418c8af115ea 0x193c42b88ff0cde 0x1bb450a88a50dde) (w 0x1de43d587b50bb2 0x180c1e3838d0f62 0xc644264aef8f52 0x2af61d58abc95ef))) (q (q (w 0x180c57cc2af0ca6 0x28544898aef0f66 0x15fc50484d095f7 0x2bec3dd8a3f0762) (w 0x244c57787b30f52 0x1142504ca150d56 0x194c57dc3d1001a 0xd5c1aa83fd055e)) (q (w 0xabe30183c715de 0x23042b68201034d 0xabc3dd83b10afe 0x193c3d4877915e2) (w 0x285447f86ab0bb2 0x1eac3da84e70caa 0x2bbc3d98a0909d2 0xabe30183c7071a)))) (q (q (q (w 0x12321d6c0e10759 0x2f44d2460386d2 0x2a7a4d2c4530ca7 0x1eb443585510aa6) (w 0x28261fe87bd0b62 0x283a54fc4a513f5 0xe84423c397108e 0x2504577c4170856)) (q (w 0x20fc4934afd8dde 0x5dc0c781930e82 0x2c0625589fa95ff 0x2bfc54f8afd0a39) (w 0x2bf63d88b010e42 0x139427b89290ba9 0x16c450a88ff15fa 0x2a3257eca090f7a))) (q (q (w 0x231c28e857f0856 0x21543c484e50f76 0x2bfc57e87b30866 0xd5454f8b010e42) (w 0xff43de85b11412 0x1bb436182af0f62 0x1bbc4a08a1511fe 0x1d044948a7c8f13)) (q (w 0x1d040c48a44918f 0x231c5344a098dfe 0x154c50748c79412 0x12941cc83a50b96) (w 0x2bbc1e34a09878e 0x215c504851c941f 0x9bc19a4a098dda 0x17542dc85b711be))))) (q (q (q (q (w 0x2a744ff4a458bae 0x29f6108858a94d3 0x2ba41e8857b0c72 0x13dc3d98a690f76) (w 0x139452283111252 0x1eac3da87b70f5a 0x176432783fd0ef2 0xd541578a1511fe)) (q (w 0x1e241e3838d06ae 0x231e50d88c6855f 0x1e2450782af1412 0x1bbc4a085d90c9e) (w 0x16c42198854855f 0xe941d0851c8f13 0x15ec53e857290ab 0x10642c085909413))) (q (q (w 0x15cc1f8851c94fb 0x138445587210972 0x10ac42348ab8786 0x270c42a851d082e) (w 0x250446388ab0c86 0x1eb42ec86ef0c9e 0xdc2423c2af0f6e 0x4e432884e10756)) (q (w 0x156420b87a9034e 0xc8c19085530ab6 0x21ac28e83191252 0x2a7c2bf88c70ba6) (w 0x229432788ff0cde 0x211c3dd85d9142a 0xabc23d87790f6a 0x282a328c7bd0b62)))) (q (q (q (w 0x16c432884e509ee 0xf9c2b946518f7a 0xe5c562484787e2 0x29943dd485586ae) (w 0x190c37e88470f72 0x231c28e841710aa 0x1bbc54f864f1282 0x1ecc3de82af0bb2)) (q (w 0xde456246fd8ca2 0x13fc31c484786ae 0x17443dd89290afa 0x285447f8ad50baa) (w 0x16c432886fd09ca 0x19461fe87ad0f7a 0x231a37ec88b141d 0x1bf442ac51d1356))) (q (q (w 0xabc32883c7096e 0xd5c3db8a868dfb 0x2be43dd488b878e 0x1edc50a8a691226) (w 0x222c3d9835709ca 0xabc32886fd078e 0x194614f8902855f 0xb7237ec3d309c1)) (q (w 0x7fc17a488b853e 0x13ec27c83609157 0x15ec1fa8a5289f3 0x18641034a0b8ae6) (w 0xbc0f04a0f8c12 0xaa2529c5490a8e 0x299617282e30566 0x86a374c4670dd1)))))) (q (q (q (q (q (w 0x15cc2bd858500ba 0x2a1e0798adc94d3 0x210e23783ef1085 0xcda546caeb09b9) (w 0x4cc26f4a9d8632 0x2bbe18c833895d7 0xc1c18580b9054d 0x178430b820495f3)) (q (w 0x1bb4361859c8c2f 0x2bfe14e82e495fb 0xf408c4b0181e2 0xd5c1ad86429607) (w 0x1bc42198602960b 0x1bc622785ac8c07 0x148a583c0d302e9 0xfbc1b04b099486))) (q (q (w 0x2c2e14f830887df 0x169a521ca430a49 0x25a550c5a51542 0x18342f04b0d8476) (w 0xeac3ae460d8a4a 0x236c24684cd0ebb 0x1e741b04b0f91ee 0x282c1ad8a8c8f3b)) (q (w 0xf242084b1194ea 0x21ec2338a8c9627 0x2c5e1bf8546962b 0x86a546c3bd1519) (w 0xeac20a4b19846a 0x240433283b89637 0x19961ad8a8c8773 0x2c42029c0530771)))) (q (q (q (w 0x13e427043b98792 0xd5c1b98ac49623 0x2c7e1ba840c963b 0x197a590c5b10ba9) (w 0x9bc2f4434d869a 0x70c29f465f84da 0x10cc58745578aae 0x2c8e1f489ba961f)) (q (w 0x28a2592c5510a99 0x3c424e4a29827a 0xefc4284b27889a 0x2ca624a840c90a3) (w 0x2212595c44d0939 0x38c4274b2d8732 0x2cc61f489c8965f 0x1bae3c486eb0f51))) (q (q (w 0x26323c4c3830829 0x77c53d498d8512 0x2cce2278aea94f7 0x2cd60ef83830a99) (w 0x275a59bc46708a9 0x2ce61bf84a1016e 0x2cee2a383a510fd 0xd8259ec3f106c1)) (q (w 0xddc2094b3f9352 0x2d0e219848e9683 0xeac1bf892f09a5 0x1ec2497c4110826) (w 0xd8c1bf84c7091a 0x1a2c51e8413125e 0x24be219848c898f 0xefc36d8ad50f75))))) (q (q (q (q (w 0xe643d88643161e 0x51445d841106fe 0x12943d687b7160a 0x147425285b11502) (w 0x1eb43db8b05028a 0x1eee15787af0322 0x1ef41e383991175 0x2c140a2851d0f76)) (q (w 0x1ebc0c887ad0f6e 0x22923ddc7b3055e 0x1ef42d88a81098e 0x51445d8399078e) (w 0x1edc15787af160a 0x23c2263c4a50f5a 0x131c3dd4b0f8b62 0x2c140a2851d0f66))) (q (q (w 0x1ebc0c887ad0f6e 0xe6432144c7855e 0x147426388bb143e 0x1eb43db8b05028a) (w 0x131e15787af0322 0x1eee1b9844d0935 0x4c45a2c8b90611 0x1eb418883190f52)) (q (w 0x173c4628a808f53 0x164c52284cd0b02 0x1acc36d868b0b2e 0x219c452825f0c8e) (w 0xeac3dc809b0aa6 0x22ec2088375073a 0x5143bc87ab0f6a 0x1edc15787af160a)))) (q (q (q (w 0x1ecc1c6808b0f5a 0x139427f84f70c86 0x124a263c191098e 0x104a3dcc4cd0cee) (w 0x1ebc58288c5828a 0x2a063d687b7055e 0x1ec421985b10dd5 0x139427f8643163a)) (q (w 0x5142cc8a9f0a3a 0x1edc15787af160a 0x2cb2375c7b30f5a 0x1edc15787af160a) (w 0x1ea25a3c3c70f5a 0x1b6c2288a45001a 0xddc4338a5d0c8e 0x147427289171502))) (q (q (w 0x1ef41e3838d168e 0x1de43d587b50dd6 0xabc3d78b05028a 0x286a375c7ad0f6e) (w 0x1bae37587799356 0x191c50d8a9f0a39 0x1ebc582814510ce 0x1ea63d687b7055e)) (q (w 0x1c84433818b1559 0x1de428e47b5897e 0x1ea43de83c70f6a 0x1bfc41f86eb09ee) (w 0x1ebc5828145098e 0x131e3d687b7055e 0x1d043d984eb13c9 0x1bae2d884c71252))))))) (q (q (q (q (q (q (w 0x16c43758b130db9 0x1ebc58281451252 0x131c3d687b7055e 0x1b745a387bc8dbb) (w 0x51428088548dd7 0x1edc15787af160a 0x1ef41e383550f5a 0x1bfe37584c70dba)) (q (w 0xf1c37f835514e9 0xabc3d786dd0f7a 0x193c463851c878f 0xf1c51f85d909ca) (w 0x1ebc58281450dd6 0x24a43d687b7055e 0xdcc24d42af898e 0x131e59484dc878f))) (q (q (w 0x237a36eca9b06c1 0x162a375c5b90b6e 0x67a37fc5c1036a 0x12823bcc02b016e) (w 0x84c18547a98702 0x15fc2bb87d08f5b 0x12e425047af8afa 0x1ede10a87d08f6b)) (q (w 0x96241fc215061d 0x1edc3d7485583fe 0x237a3d7c7a70afe 0x1f123dbc5590ab6) (w 0xc9c00748c7810e 0x4ac2f249178652 0x13f41b04929824e 0x9940d349ab89fe)))) (q (q (q (w 0xad4187426184c2 0x3c3bf42658616 0x1d824f2c7cd0026 0x244f24a1b80f6) (w 0x11c423385a493cb 0x2a0603d87c4947f 0x114254fc2150615 0x79412e4aad88ce)) (q (w 0x11bc4da4b29932a 0x96c10f825c936b 0x138405d84dc843f 0x2d261ea8410968f) (w 0x26225a5c1d30a91 0xf9c1ea498988ce 0x134c33b848c969b 0x15d41f583d08cef))) (q (q (w 0x1f344f24b4f8af6 0x2d46151830893cb 0x25404c81f3140d 0x27a62a989e896a7) (w 0x2e41834b5584d2 0x8f40384b578616 0x1cea5acc15d02be 0x25f44d14b5b863e)) (q (w 0x153a4bec31f1296 0xa242cf4b5d837a 0x258e4b1859096bf 0x16725b0c4951109) (w 0x15f42ca448b8916 0x126c3bc84a096c7 0x11be23784de96cb 0x164c29f82470ad5))))) (q (q (q (q (w 0x91e4a088750d5a 0xd825b3c6ad1409 0x2d40d1446f88de 0x138423483ee96d3) (w 0x10441cb83ef89c6 0xae41524b6b882a 0x104a5b6c5ad0b4a 0x12825a6c415169a)) (q (w 0x271420a84130dd2 0xe641c446e98702 0x112c5b7c4a3093a 0x2dce42b85c696e3) (w 0x16b25bac4490b59 0x2dde22485a50572 0x11245bb82a50b59 0x2dee1098ade96f3))) (q (q (w 0x11ba318c6311345 0x97c12c446f93e6 0x2dfe0ec821e96fb 0x138a5c0c1db05c5) (w 0xc243ed4b838932 0x9725c2c3110632 0x17025c3c1a1033e 0x184594447188e2)) (q (w 0x2e26209841106fe 0x151c2a781ef03c1 0x15ec58c857283c3 0x2e2e1d2854c9633) (w 0xd825c6c37f0a9d 0xdfc0f04b8f86f2 0x7ac15482de9723 0x2e4e53281e30362)))) (q (q (q (w 0xdb25cac51f0b39 0x16821a6c33f069a 0x1894127436d92f2 0x2e6614482ca972f) (w 0x2e6e2988b171059 0x93a5b0c46716c1 0x904031461f8c3e 0x8fc2c54063846a)) (q (w 0x2e7e2d885c6973b 0x11ba5d0c27f0d7d 0x2424251849d06f2 0x2e8e016854e88df) (w 0x13825d2c4e51345 0x1a5634a845308d2 0x1212318c6311361 0x25ac2e94ba78512))) (q (q (w 0x2ea6234845292d7 0xbd25d5c0b70b51 0x2e2a18dc2810636 0xe641c54bad86ea) (w 0x2ec62138410975f 0x167a4f4c4ab13d1 0xfac2bd4bb38a3e 0x21c37c43eb8aea)) (q (w 0x1e4384407d80fa 0x25c5dac07d0ed2 0x2ee648d82ae976f 0x123a5ddc41d0b2d) (w 0xf0c4d94bbd81c6 0x15d45ce830a9367 0x266c2ec4b9d87d6 0x179430d499b8632)))))) (q (q (q (q (q (w 0x243304205840a 0x95230dc835001e 0x245dfc1a1033e 0x9625e0c1bb001e) (w 0x4c5e043018602 0x11525e0c77112de 0x135e26b8bc388d2 0x1dc4004800f0cb1)) (q (w 0x171a5e2c7710026 0x3ac172496b92d6 0x11ac3734bc783b2 0x7ac12d4bc98b4e) (w 0xc2a5e6c1f11797 0xb4c17549939326 0x138a169c1eb0566 0x2b5c1c34bcf817a))) (q (q (w 0x2f4e15d830697a3 0x9525eac0bb0b51 0x114212ac1f103d6 0xec0894bd788d2) (w 0x974107821e8077 0x264e105899297b3 0x96a5e9c2b317a5 0xacc1724bdb83b2)) (q (w 0x2f7e34d852297bb 0xec42044be18bd2 0x138c4f983d297c7 0x2f9e0ec82e497cb) (w 0x16825f4c44106c1 0x16c44094beb92ae 0x2fbe2d8871697db 0x1ca5f8c51f0f9d)))) (q (q (q (w 0x2fce049809b07e6 0x9725fac1d104b5 0x2fd45e24bf783ba 0x2d3e10a8b4e97f3) (w 0x22525fdc2150af5 0x16bc5524bfd8056 0xd541ab8500954b 0x2f565ea8b5097ff)) (q (w 0x3d2600c57f0ee9 0x96a601c49d149a 0x2fe40d04c0583ba 0x9643b3820b0426) (w 0x9d40e8825297f3 0x10a4215836083a3 0x3026015825a980f 0x8ec0d781b51781))) (q (q (w 0x15d403085729783 0x30362a985929817 0x17c09f4c0f84d2 0x304e1f0886e9823) (w 0x305650a86ab0ad5 0x134260bc3b10ed9 0x97c4294c198762 0x306e09c84de90a7)) (q (w 0xe22245c48b0a79 0x307622a8ac5000e 0x1592352c57f0d49 0x30860fc8c1f874a) (w 0x151a611c2030ad5 0x14a612c3a50732 0x133426784a70952 0x1b6c47b88db091a))))) (q (q (q (q (w 0x58c39d84eb0ba2 0x113c05d876d11ae 0x10bc3b5876f0eca 0x309e47d865880a7) (w 0x16bc2e082c300a5 0x309c22780b11542 0xfd41fc83f114ba 0xf641df85730afa)) (q (w 0xff42b3877106b6 0x1cec188816280a7 0xbec46e812305ea 0x17402c8763142a) (w 0xf342bd81ff1482 0x111c3b688d70cb2 0x259c3b3844308da 0xb2a613c46b04fe))) (q (q (w 0x58c39d4c29837a 0x162c50b8241047e 0x15945294a178afa 0x30b60d7820f1857) (w 0x74c2a481f504b5 0x15d46168bc50436 0xa8405c8763142e 0xeac1e686591172)) (q (w 0x11dc3b688d714da 0x309c2d2887b0b76 0x14c1b0896708d6 0x1d9c1bf838306ea) (w 0x21aa029c3630ee2 0x16bc02987690a0a 0x11bc3b64c278b4a 0x2b5c2a88387184e)))) (q (q (q (w 0x2f1410d81d30a92 0x309e03080530ee2 0x11bc1e8835b14b9 0x83c529839b070e) (w 0x2e405a8c27035e 0x1c05e829b0542 0x309e03080530ee2 0x2972617c1f905c5)) (q (w 0x30c61e8835b0ef6 0x1d9c02980610ee2 0xbd40b18b5a9867 0x285417d88dd023a) (w 0x30bc5e282330462 0x16942dd8477054a 0xf0c1b089670886 0xb453b88eb1866))) (q (q (w 0x19641c2837d005e 0x1dc43b38763184e 0x9fc03081ff00a6 0xf0c4f5836082c7) (w 0xdf461887710ece 0x1d9c0b188b90606 0x58e03080530ee2 0x2d6e1c3800708a1)) (q (w 0x309e1c2844d0cb1 0x30be1b083c316b5 0xdf431c844f0cb1 0x11ac6138c2f06aa) (w 0x15c403081630b5a 0x58e02987710ece 0x18e622783cf0cb1 0x25c03e4afb95f6)))))))) (q (q (q (q (q (q (q (w 0xdf457d8a5c985f 0x14c3b8835706f2 0xe1a57dc16307d6 0x1c05c80b508de) (w 0x29dc0d7856488df 0x11bc32c83850b16 0x15d402983cf0886 0xfac57d836108d6)) (q (w 0x11be3b3877102c6 0x1d8c5e0829f14a5 0x15d45e28565142e 0xfac1b0846b12ce) (w 0x162a50bc7670ee2 0x16ec23b8a17035e 0x17c1c3843f0b4a 0x1db41e88505000a))) (q (q (w 0xfac57d836108de 0x1d9c1d581630aea 0x58e02987690ee2 0xb7a237c35b14d9) (w 0x294c14a8a179792 0x30ba57dc1b10aca 0x75c2a481f503f6 0x17045e285a7054a)) (q (w 0xfc452e849915f6 0xe1c3af846f06c2 0x3410b821900b2 0x1da43b88767000a) (w 0x15ec2b9823500a6 0x11bc52e4afb82c6 0x309e0b18771184e 0x309c2378b5b14b9)))) (q (q (q (w 0x58c029877115f6 0x30be1ad858a95f7 0x199c25384a90c59 0x244447b83bb091a) (w 0x1be420e85910d66 0x29740fa842f012e 0xf641fc83f10aca 0x15440148c2f06c2)) (q (w 0x1dac4758a77070e 0x1dbc3b287710ece 0x14c3b483630ace 0x15ec2b982350afa) (w 0x199e57d84c102c6 0x199c4d7805d184d 0x199e0b1857b15f6 0x93c5da825f012d))) (q (q (w 0x85c02c875f0c46 0xe5c0b1857b03fe 0xde402988eb073a 0x58e3338ad7037a) (w 0x23e247bc44f14b9 0xb7c3b049118956 0x45c38d84ab11f2 0x10bc05e87790162)) (q (w 0x2a842d78a5d0dce 0x23ac0b1865911ee 0xdf41ce8ad70ed6 0x199c1ab839906f2) (w 0x14e02987710ece 0x29b20b1c2e30549 0x1b9e2b2866786aa 0x153c0f788f780c2))))) (q (q (q (q (w 0x86a47cc0530a8e 0x2f414c865903ba 0x1b9a57dc5a50b4e 0x151c2a781ef0ae2) (w 0x3442f146e780a6 0xb3c165826304ce 0x1b543128a2d049e 0x1d7c10d82ef0b8e)) (q (w 0x1d6c0ef81dd0ec2 0x3460ff81bd0ede 0x2cec06881170e35 0x15442cc81e1004e) (w 0xb142d782ab0a8e 0x16ec52e877905be 0xae415f87670ee2 0x153c47c81b515f6))) (q (q (w 0x63c0af40d180a6 0x133409184e50e76 0x2dcc343426389a6 0x235c488871b04c6) (w 0x113405d876d0ed6 0x77445786590c72 0xb7c3b080d1048a 0xb1452e842f0ef2)) (q (w 0x16ec15c82c3057e 0x1d9c0da8afb0b5e 0x151c2a8854f0ee2 0x15cc1d588f900a6) (w 0x1bcc32c40d18dce 0x1702133c0bd04c7 0x99c15cc5a708d6 0x3445e2821111f2)))) (q (q (q (w 0x14c2a3854f03de 0x1c15081e084cf 0x16b2131c54f04c6 0x83c108826304ce) (w 0x7bc47c80d1178a 0x34602985470a9e 0x6d40ed8bc10549 0x98c1e68bb684cf)) (q (w 0x1d7c068857b00a6 0x1af451682ca84c7 0x1be413585930b77 0x98c14f8761012e) (w 0x169c13f82670ebe 0xd5c1d083a70b82 0x7bc0de85510aca 0x15f402985470a9e))) (q (q (w 0x162c120823b036a 0x98e068857507d6 0x2f452e835710fd 0x14e13180530ee2) (w 0x14c2d3846b0dfd 0x14e068857507d6 0xcba068c05f028d 0x1ee2131c32d036a)) (q (w 0x12ac39142678866 0xcbe1d08564865b 0x18e61ab835b0859 0x1272343c907119d) (w 0x23442e946e78176 0xb7405a82a88de7 0x514208475f85c6 0xac614282b08f73)))))) (q (q (q (q (q (w 0x962468c3a30089 0x14c3bb48f9842e 0x7d40f7825a920f 0xd541ea88449223) (w 0x2c1e0bc8b0695f7 0xc24185821316d1 0x2f061f68160976f 0x46a613c05b00e5)) (q (w 0x2a043804c2f818e 0x26d625b89b49503 0x26223bcc34b0ef1 0x2ec26b4989892e) (w 0x158e298856289af 0x2cc2591c3491645 0x141c5384b318696 0x1e66009879894e3))) (q (q (w 0x2d0a5dec50b1779 0x3cc5f34b438a06 0x1dee1a5877a97cf 0x2a22243c505090d) (w 0x141454b4a898a0e 0x22c600588b0952f 0x2972618c8ef1401 0x14143014c33926e)) (q (w 0x2e260028b888c07 0x8121f7c99d07dd 0xd2c5b042058332 0x237e29688de96c3) (w 0x1eda33bc5030ced 0x14b437547b78a56 0x1a8e28686a28dd7 0x3e607c800701f5)))) (q (q (q (w 0x15cc2ba806107a1 0x1e660dd879881f7 0x2f52497c503125d 0x345bd4bd58546) (w 0x27fe28289fe96f7 0x222133c50304cd 0xf52044c0030bee 0x2992281c05f09b2)) (q (w 0x1c09f45f783b2 0xf245d84c35800a 0x24bc2d886d2986f 0x151c51c83868da7) (w 0x30e628f853e9473 0x72a61dc3c916d5 0x98c16341cb8046 0x30fe0de825a987b))) (q (q (w 0xe2a620c3890941 0x19da621cb4d15f6 0x311620883630756 0x311e2a48ad70ac9) (w 0x15d42b980610435 0x312e0168b689893 0x31362ba83eb0b15 0x20da41cc5531071)) (q (w 0x4c5c34c4f8aa6 0x2f442a74c51801e 0x141e685dc97a3 0x2d8e4a08b6298a7) (w 0x15ba62ac5b1103d 0x16bc2d54c578762 0x316605981408b57 0x1e8262dc0b30611))))) (q (q (q (q (w 0x3bc16f47a1976a 0x317e14f8bc898bb 0x1672630c29f0571 0x13fc4e1459d8866) (w 0x31962d8883498c7 0x319400985b10c35 0x31a6148879898cf 0x3c635c013033d)) (q (w 0x17c0a04c6d8376 0x1f1a637cb570616 0x154c2e3432d865a 0x4ec5e7830898e3) (w 0x31ce22485a4979f 0x138263ac4491499 0xc944d14c778272 0x31ee2d4877698f3))) (q (q (w 0xc3c185832918d1 0x222c01582de98fb 0x31a416f4c7f853e 0x26ea640c02b03aa) (w 0x127425189090732 0x320e09c873a9377 0x103a642c4d918dd 0x25e42cf4c8786ee)) (q (w 0x313411d85749913 0x323613586f89917 0x96a647c1f5188d 0x3c416f4c91839e) (w 0x32560ed82dc9927 0x31a264bc0610821 0x326616f82e303ae 0x175264dca331641)))) (q (q (q (w 0x1b6c552c4cf154a 0x327645288670d16 0x96264fc3690ed1 0x14c3ba4ca1915e) (w 0x1712652c7771947 0x329e46f87b70952 0x250433a84030b21 0x174c36d86e31092)) (q (w 0x1b02201c5b10aa6 0xb32360c4ab01ae 0x1bcc2cf4ca98512 0xb72379c3190512) (w 0x24ac0fc8c991896 0x24ae0eb85490a9e 0x26ba53fca7f0aa9 0x2cfa625c05d00c2))) (q (q (w 0x2912655c4f309ea 0x285443388ff0c8e 0x3c0048692995b 0x682657c8310026) (w 0x1e2a658c0130012 0x2034009800f0012 0x203c0e387c49967 0x32de08f874e996b)) (q (w 0x32da4ccc2031331 0x79412d4cb7825a 0x2c4e48a4c9973 0x38c069872c9393) (w 0x25fe0e3897e9977 0x32f6091812d0e75 0x32fe28285070ed1 0x1f1a660c1210e89))))))) (q (q (q (q (q (q (w 0x330e65d872301aa 0x5a662c6ab0ad9 0x2432e4cc7801e 0x3326416800f0026) (w 0x15b230dc0130c35 0x2e5c2ec4ccb8756 0x27cc4dd84de972f 0xe9441e4ccd8892)) (q (w 0x259c1b043a58736 0x137c4f9899d074a 0x38c1674ccf8892 0x334e5b4849c99a3) (w 0x1ae613486b9181d 0x171c16585af155d 0x93a557c8570bda 0x9a419c4cd583fe))) (q (q (w 0x336664082e299af 0x16bc2f485830ba5 0x160e29285a70d36 0xbd417b8051040d) (w 0xa845d582de840f 0x2eae5b48baa99b7 0x6821fcc3f90b15 0x22f266ec0e901da)) (q (w 0x7c413b48d591aa 0x308e2bf8c2299bf 0x9da670c00d0549 0x338e04c809503e6) (w 0x339639a81810ee5 0x339e1a583531865 0x2f4674c0b50939 0x271e0da89c699d7)))) (q (q (q (w 0x262676c41d13b9 0x311a677c2410476 0x86c12781af037a 0x1e43b54cf183fe) (w 0x16e43064cf38e16 0xc84548460d8b62 0x14742728cac9523 0xce420b839302ee)) (q (w 0x17644a0864f0b2e 0x290a656c4a50dde 0x16c42db83930b02 0x25042e385970b26) (w 0xcd4325864d10ae 0x29d450f870a9487 0x1dac46b88eb0306 0x205c3f68a4299eb))) (q (q (w 0x172c42c833499ef 0x33de2a98cf710b3 0x33e610a8c8b04b1 0x33dc67dc3190fb6) (w 0x33d46564cfd903a 0x32b63c688170fda 0x250460785cf0b8d 0x192c3268cff90ae)) (q (w 0x33fc3764d018aa6 0xcec67a85530dde 0x207467b8cff9a02 0x216267bccfd0f62) (w 0x33d419b48599486 0x1b54364864f10ce 0x1e3440b860d0b8e 0xee44754a43903a))))) (q (q (q (q (w 0x9bc5214cfd91ae 0x33ec67b855304da 0x33dc13487b1103a 0x82602682089487) (w 0x33de2d7855518a9 0xb34680c16f0ed5 0x33dc2d387c704fe 0x171c19d87db0b5e)) (q (w 0x5ac3b54d03917a 0x219c42b8d0282d7 0x1acc35b864f145a 0x34162c98d038d7a) (w 0x341e27284a50a39 0xcdc2eb85cb02ee 0x1bb432788ff10ae 0x22aa684c5d9142a))) (q (q (w 0x1b94455c2590be6 0x1b52685c3e11346 0x19541c989851156 0x169c0d3827f1a16) (w 0x1fb42d785b90b6e 0xc644b5878d102e 0x22ae2bf85530fb6 0x24e446788890825)) (q (w 0x169c151888991d6 0x3426684896b0b5e 0x172c1ed83930ca9 0x1ab442b85b70ada) (w 0x15fc37786ed10d6 0x22265ea88889a17 0xeac2008bb1100d 0x171c36489450ada)))) (q (q (q (w 0x7fc68588890b5e 0xc441908259034e 0x1fb420b88ab1a12 0x15fc2a9878d102e) (w 0xc6442a82f49113 0x1f1c61f82ca90ab 0x9fc42a87db19ee 0x215c2e385af0b4e)) (q (w 0x1af435b8a2d0be6 0x15fc2a988890b22 0x9640ff856c90ab 0x22265d889450756) (w 0x9b413788550e15 0x154c682825f04e2 0x340c60748558afe 0x207c42a87b104d2))) (q (q (w 0x290c2bf85530a3e 0x10440ff8cca9157 0x8241274a4384b2 0x88c0ff8c4c8413) (w 0x33f25eac20705ea 0x2b042c14ccb8b32 0x169c15c85af0556 0x9fc4338ccb103e)) (q (w 0x18ec47f885717aa 0x22f432386490c96 0x20743c68817048a 0x22ac290869b0c3a) (w 0x33c22c1c7db0632 0x1952665c5751816 0x16542db855907c2 0x15f42e985d70b26)))))) (q (q (q (q (q (w 0x217c47f89411996 0x332e32386490c9a 0x22f2678c41111d5 0xc642c187b11996) (w 0x206c40b87ed0fb6 0x22ac2908699103a 0x15242a885c68b07 0x15d40ff824f037a)) (q (w 0x191c42f88ab1036 0x174a681c64b10ae 0x340c2be88c31522 0x148434d878d102e) (w 0x160c67c87b11156 0x250432488ff103a 0x154442c4d038c9a 0x6f430685490646))) (q (q (w 0x1f1c13f82cb037e 0x16bc62a8cf70b4e 0x206c3c688170fda 0x160c67c87b11156) (w 0x18bc6818859903a 0x21642e34d038c8e 0x82431088570bda 0x79c2ad8c47037a)) (q (w 0xcd419083230bd2 0xbbc67c87b11a06 0x206c3c688170b06 0x148434d861d103a) (w 0x86450842099156 0x227444582b90ef2 0x317c2aa829f13ee 0x18862be8c0a8b07)))) (q (q (q (w 0xa940ff81b51899 0x169413f80bd05ea 0x6fc16548598b4e 0x169c3e3827f113b) (w 0x183457988c09a07 0x205c136826f0cbe 0x22ac290869b0f1a 0x215c32488ff0412)) (q (w 0x9a43d84af38c96 0x20741048d0999f2 0x1f1a579caf30fb6 0xc6c2a4827f116a) (w 0x1e3c2f981d317aa 0x171c0ff820f0daa 0x206c2be858d0aea 0x148434d861d103a))) (q (q (w 0x22d615587b11156 0x1a3c5ea82810f8d 0x25ac37285510be6 0x197c30688b51182) (w 0x1e3440b8af104da 0xc6430e881d1036 0x148434d820915e6 0x82413487b11156)) (q (w 0x183468487da8c1b 0x148a104c209103a 0x16c4584460d8d32 0x164c1ca83e108c6) (w 0x15fc4d889a30ba6 0x197c2d88bde872b 0x15fc1ca88c10ba6 0x1e3440b87ed0632))))) (q (q (q (q (w 0x250432488ff1156 0xe5230ec2090c9a 0x23fc45588170fda 0x82432689410c92) (w 0x16c42dc8be0872b 0x9b413785d3116b 0x205c1ca8af38afe 0x192447f88ab0f1a)) (q (w 0x2a3c2d043958412 0x196c273845d11b2 0x148c56a85b107c2 0x151c2f4802f0d36) (w 0x15442ac855b0a92 0x16862bf89b10b26 0xf7422f85590cb5 0x16c42b685c90b8e))) (q (q (w 0x96429181ff15aa 0x9a432f87b10d36 0x1d342bf85a104be 0xc4419083250646) (w 0x250430e87db072a 0x25144ab88ff10ae 0x191c324864b0c9a 0x206c3c688170fda)) (q (w 0x22f41cac2091156 0xa0432f869a8c3b 0x1f1c5cc82cb0a46 0x28b412d81bd03b6) (w 0x9a43d88af30dca 0x1e3440b861d04be 0xc6410488ab1036 0xe5419a461d8fb6)))) (q (w 0x6f468082ce9613 0xcdc4b585510a92 0x28b4433890f0f8e 0x1ec445a86e50db6) (w 0x9a4137826d15e6 0x205c2bf8b0904be 0xe54455881b0f1a 0xaf38412))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(29,65289410570967669760229511),(41,133606435250206),(49,1067464173972308107),(62,9664323631),(68,193138595101796551330933850118),(84,916177787583101432530488442964),(104,981896331680506002),(124,117659959230615),(125,1062978719307120844),(161,119859250954395),(162,1026937277300465858),(177,56221839824645732097507474),(181,963822552831238171),(189,5756068777307792465944),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(229,10847005300604660940839),(230,10847144907794660253702),(232,788223404620783751),(240,1040440377788973190),(241,1035923583082487942),(242,1035927981128999046),(258,163425616307353245215308726278),(259,777516413555760094553181634604),(260,117654858522710),(262,96768768712843),(269,837765199746654346),(270,8633918497494601515146),(271,1053944579131490442),(272,1053944579064422538),(291,128452353312716612721983535),(298,101716571013289),(304,14905419600110645796898),(305,12685099164),(306,102816485294234),(307,34760011924705551143452694),(316,11879694480),(317,66801232180508277658476742),(326,282280554095039643588122443794),(327,11289920815357093109778),(329,828762948898046099),(338,837769598330101906),(339,1089971177462849682),(340,1089973376486105234),(343,11677712430),(344,130870500135855655234215956),(348,16308928690),(361,12416606375),(381,423370803921633306),(384,851283145722814619),(397,1414162722278776874),(406,963870386016690230),(407,15638077608),(422,247614002861602096447494873094),(438,1878064824006098994),(439,12027736546106405347334),(440,6775131975356348764950071230414920),(451,963883583378350214),(452,1035941177416278150),(453,1035945575462789254),(458,176485978366038),(463,118211527385238),(466,1094502817254269129),(470,136128068501605072126751667825461470355474),(475,2028463814962558657141726528421898),(476,1090000317138518223),(477,6775141880085588885621298107613254),(483,972895731106570441),(488,981897982156300426),(489,1053955576194228362),(490,1053962173263995018),(491,1053962173398212746),(501,15772262570),(503,8412701700842472407194),(508,15906209933),(513,34760602274565154100863036),(539,1630361895557636173),(540,12470512451469814947858),(541,12470512453668838203410),(552,981902380739747986),(553,1089988771796639890),(554,1089990970819895442),(555,1089990970954113170),(565,16309199026),(567,15772328138),(568,16443449524),(578,517966189788848178),(579,100949254004974105169363023),(581,35063091988392191936053318),(611,66499000730108219992170698),(619,133055739748507),(632,247616118703174372530829410332),(636,8412710713539151020189),(641,1053963822531436699),(644,423355959239458838),(647,14351994780794426605598),(656,194620672491619),(657,194621209362531),(658,194621209395299),(673,13208332681418425950255),(682,134156727574711),(683,1612345298024587305),(687,15638249672),(688,15638249640),(689,128108541313191),(690,15638003880),(705,133606434889911),(707,15906717900),(708,15906717868),(709,15906472108),(718,13651113095330339184727),(720,156341515422657626630751398362348424847147891270276638978066448418),(725,133604757094517),(733,202863586721830),(734,16443654356),(735,16443654324),(736,16443408564),(748,3539038),(749,14351864145614343323654),(750,1035945575932575878),(751,14499438098204019736582),(752,14315123789751604543522),(753,2312442300355490579888528234397714),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,1860046026913366058),(758,3449143),(759,57179973746720),(760,3514655),(761,3547451),(762,19441987909594579362542394847122489378),(763,73146875099735434166681735),(767,3383583),(769,4243215057748501389391),(770,3547423),(771,14499591230488700059682),(772,14647165183078376472610),(773,14794739135668052885538),(774,222109000056931),(775,3187015),(776,16309330098),(777,3186983),(779,2028384577127457100133599765872650),(781,8929251051358054056050),(782,117660227231830),(783,1445681871819456550),(784,15771721837),(785,2482270),(786,3547439),(787,3186995),(789,11326598117525976858630),(790,14647165200672710262850),(791,3383607),(792,481935743032721456),(793,2029358046731506597910),(796,117112015798416),(797,3383611),(798,423371354281492506),(801,112163609231406),(802,80273610948675),(807,3547457),(808,1094478076094898315),(809,1053958323832209555),(810,14942313105852063088706),(811,80273610948709),(812,80273610948638),(813,15052993570294320398402),(814,1035908187906162790),(815,1842027226665984034),(816,1089951383434608754),(818,8929215044004330725581),(819,15772238025),(821,4280068013498871275549),(822,12765845008632473411666),(823,3514703),(826,196819494387782),(827,27506309415048039130251290),(828,3449175),(829,23019192408),(833,32342234076958386819817532),(834,109962371203209),(835,6752183951195412414550),(837,3514715),(839,127558852468911),(840,702641815480746012),(841,1053922586415644778),(842,599229175598864247485581377675),(843,125903880405126),(846,3023207),(848,3449191),(849,27506272499040244306853919),(850,58830852178000),(852,114363102060679),(853,3416427),(854,3481963),(856,16443482301),(860,59380540497952),(861,1396163716932059167),(863,203417369329714),(864,468422193693638681),(865,3449203),(867,10551929453568162258970),(870,3088753),(871,127008023109834),(873,517963990832963654),(875,396364600662482975),(876,14942313108601580388418),(878,68916926133791926685073602),(879,116560246309013),(883,972895727415115923),(884,1026938926433222791),(885,4317029045194266574882),(886,3440734),(887,3473502),(888,133605361074323),(889,4280162598437968633911),(894,70730278001249820706291850),(895,134706080940236),(911,684627416971264024),(927,25234710632),(942,114363101438023),(943,8929061902373466046630),(956,116009685147786),(957,69823509818040105039192202),(959,819735405792378934),(961,58639469985834371799629882),(963,202317321011280),(964,127007486197895),(965,927821796849270862),(967,963869287847886934),(969,981864992377716826),(971,1035923583082487945),(972,1026919683100868776),(974,68916594074383651178037387),(976,13825851536),(978,1035943925054292115),(980,972895730904776839),(982,846779546028163211),(983,7453326878971850571822),(986,118210788794518),(987,4021863132213474132002),(988,1026937277166207170),(989,8966090515553747280019),(1052,133056342933609),(1054,1094495120471548102),(1055,1058448728716075162),(1056,196819561537571),(1057,1026942225639678146),(1058,13893189833),(1059,8929264583050610270409),(1060,3383655),(1061,117659421892654),(1062,51681073430560),(1063,10551947470165694996502),(1064,129206509478033),(1065,29059588128),(1066,8966081486357548294230),(1067,3449209),(1068,777500098112391373018376929339),(1069,21475098641),(1070,8412692696941886718105),(1071,3383599),(1072,3088687),(1073,206715971493976),(1074,8486484160886587252763),(1075,3383390),(1076,914333540640047243),(1077,7785480286),(1078,522474188201197638),(1079,2028448957264014187371642338213922),(1080,6980091992),(1081,7785398360),(1082,3481959),(1083,63778587394136),(1084,27649802344),(1085,1058466873409683663),(1086,968389932254576791),(1087,127008895467718),(1088,1094495670428688586),(1089,118211795427475),(1090,8412692695292820635842),(1091,113813212455110),(1092,124829228619986729459089515),(1093,1094477526137757862),(1094,56631157719088),(1095,1094475876802961555),(1096,133604757135507),(1097,15839617067),(1098,129205167055014),(1099,1058448729051619463),(1100,11142297321521979711530),(1101,103366643630123),(1102,1396146124410445865),(1103,13893156945),(1104,1094478076094898346),(1105,21475221536),(1106,3506270),(1107,3468397745861227175958),(1108,13960339527),(1109,117654657196118),(1110,11806898077660827050016),(1111,1058439924568932382),(1112,8412683683694915035271),(1113,120410416398475),(1114,35364843809933331624427554),(1115,1044962120431952007),(1116,8965991420966902775942),(1117,13893157009),(1118,21475319856),(1119,100616656593031),(1120,208914457518133),(1121,202317387653161),(1122,1026937277166174402),(1123,927841582420713503),(1124,58830785019952),(1125,2629947),(1126,247613398288011824690650169360),(1127,963850593868234838),(1128,941344690761965702),(1129,55314591967526261657600136),(1130,486439341317906480),(1131,14631485535),(1132,707150362641645626),(1133,3383643),(1134,3416379),(1135,32946327961798488759795746),(1136,837749804301860922),(1137,8412710713539755106498),(1138,1040449725382910154),(1139,119861130412127),(1140,3481903),(1141,14362984543),(1142,107214867234971),(1143,14765744323),(1144,63777580482592),(1145,2629943),(1146,777500098112323837167787278395),(1147,1058474017013694603),(1148,129204428857483),(1149,129206576603275),(1150,1040432131183337622),(1151,3416445),(1152,14315123807345938333762),(1153,103366643826827),(1154,986407080079573139),(1155,129208119345182),(1156,14430003350),(1157,1062978718233223343),(1158,4280131071041889566800),(1159,127005875372207),(1160,15637799081),(1161,3416411),(1162,127008023118031),(1163,8412566580756741333131),(1164,15369683039),(1165,113261375381550),(1166,15772278989),(1167,990912328639307915),(1168,14362894431),(1169,127005875364010),(1170,8486484121853924925523),(1171,51680267993117),(1172,122407096840658888262115334),(1173,69823878640316193571152010),(1174,196819494158374),(1175,12618090910408166268998),(1176,1053905541636317214),(1177,1089999759597133854),(1178,8412683686994054316182),(1179,16309330130),(1180,102816149790859),(1181,972895731307430035),(1182,2028466291749516060052333485178886),(1183,842274297670213779),(1184,3481969),(1185,15906513068),(1186,3383659),(1187,517972787932627018),(1188,127007553347719),(1189,11585037195888474431514),(1190,13577551314960190857296),(1191,6494024117452704669832),(1192,3023211),(1193,199568609050672),(1194,24361468008),(1195,3383667),(1196,3039553),(1197,118211460325511),(1198,12416630957),(1199,25568968736),(1200,8486484158686758821927),(1201,203966655561808),(1202,3039543),(1203,16309264597),(1204,102816753819802),(1205,63778923020348),(1206,63778923020380),(1207,102816149790893),(1208,2213875028714173235226),(1209,270248416590954522),(1210,2028448957264014187361744988487686),(1211,16616688732438838669006218255830958086),(1212,3416435),(1213,3088755),(1214,3948017595378309505050),(1215,3837386676579804241942),(1216,15771852939),(1217,129207314800838),(1218,25233776728),(1219,129205167063215),(1220,119861331779735),(1221,13651108582383788974135),(1222,4243021385370123370518),(1223,990912328639144083),(1224,32644945174212514352021530),(1225,102816082665626),(1226,11745444009),(1227,11585073225236054728730),(1228,32644945066126123295170586),(1229,51681006338090),(1230,14698438810),(1231,1058466323049865370),(1232,25234841688),(1233,208914390679612),(1234,73148646126798443791212718),(1235,13893157025),(1236,127007553347785),(1237,1026942224498704541),(1238,118211393167510),(1239,1094495120404332698),(1240,202317320814640),(1241,129207314784410),(1242,8412710713540292042946),(1243,129207314825421),(1244,118211594215559),(1245,8412710711340798935190),(1246,96768768565387),(1247,99517681959056),(1248,118211795796118),(1249,1026940026482163906),(1250,968389382498336903),(1251,12416557208),(1252,68916926151810173283926151),(1253,1026942225773822146),(1254,206715971362841),(1255,986402681496641734),(1256,7969961829225159319755),(1257,114363102093451),(1258,1914089222441615402),(1259,1040450275608510671),(1260,1695939),(1261,8486326530506415587462),(1262,58830180974640),(1263,1094477526070509718),(1264,1094477526070542490),(1265,3023163),(1266,819754099772031030),(1267,1094495120471548054),(1268,463918593596456985),(1269,133605361361050),(1270,1058466322915647686),(1271,118211594494102),(1272,11409686577),(1273,120410617782426),(1274,10551929440923711389721),(1275,133604757168311),(1276,2842911),(1277,7718289496),(1278,423388948615282714),(1279,481935743771099215),(1280,70730278001252019864174786),(1281,21475098653),(1282,199018786078794),(1283,109412682498185),(1284,129206308126907),(1285,15772393674),(1286,1026940025743884441),(1287,2150183021712667094620374800023562),(1288,134702725243050),(1289,86441664356061815668711446),(1290,3407966),(1291,133602945155222),(1292,900821639964467334),(1293,100060860170257),(1294,120960976576587),(1295,120410416455825),(1296,24696946729),(1297,21475270688),(1298,134156727762995),(1299,102815746965565),(1300,8966176086144348250251),(1301,1035925232752582790),(1302,3547447),(1303,6308626464),(1304,14905419600110645772322),(1305,3121246),(1306,63778922938460),(1307,226507180834876),(1308,1044962121505947848),(1309,69521204589670402503540930),(1310,3514711),(1311,16309231829),(1312,73450914385104509913620614),(1313,109415461453000495118254187),(1314,940931147612221364751787589666),(1315,51680737902614),(1316,423371354281426970),(1317,423386197420032025),(1318,118761685926023),(1319,990910679237206161),(1320,8670996651920655450306),(1321,1044962119358202024),(1322,118211594469465),(1323,896317493198766215),(1324,1950088878576943126),(1325,109413756493959),(1326,133605965332690),(1327,120410483581133),(1328,8486331036855090659496),(1329,130306021105866),(1330,8929061901822569136274),(1331,824256049930616982),(1332,8670893063630258290843),(1333,950360688727310483),(1334,15772254410),(1335,896316943107408007),(1336,12765561280205473407007),(1337,127558852468905),(1338,129207314800844),(1339,8560329699376724771010),(1340,1058466873409659034),(1341,127007486042247),(1342,202317119479885),(1343,8965959893570622472346),(1344,927841588460568607),(1345,73752592536779443454320793),(1346,69521167687175055829696706),(1347,1040450275608289415),(1348,1558295504352436253),(1349,119858445148206),(1350,73148129640483477639520461),(1351,103366643630131),(1352,1842027227269890082),(1353,12507189738243388162054),(1354,259997634494815537700442308642),(1355,12765628834200219279389),(1356,16376553555),(1357,121509995208909),(1358,21475319840),(1359,1058449279075868826),(1360,1099011914372661460),(1361,202867680837692),(1362,7708172377343631250118097261527066),(1363,8523422702080295067848),(1364,127006881423399),(1365,127000640020519),(1366,981904030141407378),(1367,1896149040765526054),(1368,103366642786331),(1369,990912328639324365),(1370,29058629664),(1371,3039579),(1372,6308724768),(1373,544757697290793403921059741836),(1374,12766097270135124099163),(1375,229255959904348),(1376,25233883177),(1377,208914994782300),(1378,8929206035155875692742),(1379,824258249557745814),(1380,1040450275608436886),(1381,972895730301067417),(1382,12322848430735546228806),(1383,1058466873409495179),(1384,1058466873409249419),(1385,1040450275608510665),(1386,208914927673436),(1387,15503794342),(1388,16443408573),(1389,8707921670214006718658),(1390,1040450275608019079),(1391,8929066404872709161106),(1392,972895730502123655),(1393,68916704772860842610278535),(1394,170436315242518),(1395,846779545692643467),(1396,1058449279075721355),(1397,990912328638898323),(1398,1090000317138518221),(1399,175925820260384),(1400,21475319849),(1401,117654388654140),(1402,1711574588062597180),(1403,51681006321696),(1404,8929070911221921120426),(1405,1053962173465305226),(1406,522480785271013458),(1407,842273746773524627),(1408,968376736504135827),(1409,65288783422205408773849233),(1410,14295613486),(1411,86441664338046867269173273),(1413,1094478076094898330),(1414,8744693534778308264072),(1415,63227824668704),(1416,68916852301775236653883546),(1417,129207314809039),(1418,599234011523580212577161568458),(1419,127558852731087),(1420,1058456975590146186),(1421,13893156939),(1422,8929206035155875651785),(1423,1040445877025063113),(1424,208914927550524),(1425,1026942225639629000),(1426,127006881923177),(1427,1094493471136735379),(1428,1035927981598785670),(1429,1094493471136465043),(1430,8412692695292820660418),(1431,86441553801713007995387935),(1432,1026942225236975816),(1433,1094495670428213395),(1434,1044962121035997319),(1435,1089990971155439762),(1436,1040450275608486035),(1437,127008895606982),(1438,8744783628215627874498),(1439,69823878752919930499858626),(1440,114363102470279),(1441,12618090910408166268950),(1442,73449401725068866288173190),(1443,120960977551507),(1444,8634058125577939419274),(1445,127558852403369),(1446,1053962173465280650),(1447,8670951612624504479882),(1448,1094478076094660755),(1449,7674741838960152158348),(1450,56630754795552),(1451,103366643761299),(1452,544755278406032920444406988938),(1453,65894353330339971014918343),(1454,15503769639),(1455,13651113095330338922551),(1456,1026940026482221263),(1457,233662126358576),(1458,7969961822627082592394),(1459,233653402353738),(1460,873796744135131270),(1461,8412701699742960730266),(1462,1094490170655686802),(1463,8486470663288824971398),(1464,69521315270132641979064454),(1465,28253782120),(1466,133605361377458),(1467,133605361377461),(1468,8966104026351219949714),(1469,8929066404873044705419),(1470,11745443889),(1471,8633913996643820191879),(1472,1040432681274695830),(1473,8080642289268698595479),(1474,963868187127627837),(1475,873794544776331398),(1476,7933036814229268979851),(1477,1040450824424702118),(1478,127008023109798),(1479,69823878766432928203858114),(1480,8523364149785366216838),(1481,599232499111764944048062873734),(1482,13651113095330943262802),(1483,423364756406353958),(1484,1396179110363324454),(1485,125908511481958),(1486,129205167014042),(1487,25233875048),(1488,203421664567378),(1489,127004734316679),(1490,208922041212988),(1491,517966189788880951),(1492,1089992620221554834),(1493,73753440987893553203069062),(1494,1040450824827379878),(1495,1035947225669755014),(1496,13893189777),(1497,13651113095330943262770),(1498,13825605679),(1499,58639839069350577686372486),(1500,13825851438),(1501,1657381842778980369),(1502,12617969311018801094687),(1503,7158129430350789689478),(1504,66498484158208914712928410),(1505,1089992620489990290),(1506,98967590600734),(1507,824256600088977543),(1508,16308969650),(1509,101716638163113),(1510,12416573609),(1511,986399381686542483),(1512,1040449175492542598),(1513,102816753819818),(1515,995415378779332754),(1516,837765749569536138),(1517,100617126535303),(1518,833266548525547670),(1519,224308023312483),(1521,100949253964441708053258310),(1522,8634062630277010899082),(1523,968374537145409671),(1524,68916704768357243050016915),(1525,1860050425496617010),(1526,133054732345422),(1527,133050571595792),(1528,8486321992267675230262),(1529,53199082463666751790989448),(1530,96768768680071),(1531,127005338452103),(1532,6899893028269067485214),(1533,129206173786287),(1534,1058448728514551943),(1535,121510666248348),(1536,15704367134),(1537,7969961829223346929810),(1538,127005405601927),(1539,1026937277300359313),(1540,96768768532615),(1541,15839617163),(1542,202317388111920),(1543,202317388111919),(1544,914332989407846546),(1545,16617236419402998021066510551551901730),(1546,486447590205538346),(1547,981843547941068830),(1548,104576031423286146071388186),(1549,990912328639144093),(1550,4908912642396202648349303235002568),(1551,15638143144),(1552,15638143161),(1553,1630361895557357615),(1554,15503925449),(1555,918845935957803149),(1556,170435509936178),(1557,1040441477300601000),(1558,8671010156120789852331),(1559,65288783476248604570755208),(1560,8634067138824709456076),(1561,16309190866),(1562,102265051635847),(1563,129207314800785),(1564,13208386729564038815782),(1565,8670996655768946098330),(1566,73751338014049648795418772),(1567,11812593703),(1568,69521204589668203077222534),(1569,70730646931632093517660294),(1570,515045625596097268704669745178),(1571,15503524006),(1572,1062978717159375020),(1573,1094495120404078731),(1574,15771992234),(1575,128658296356969),(1576,68915929865478614002499718),(1577,1058472370632253579),(1578,133055269216342),(1579,13355924648408021327914),(1580,981870491076845706),(1581,846779546229465235),(1582,968375087236792473),(1583,133603213648055),(1584,133603213631668),(1585,8412710712440646025373),(1586,16242221173),(1587,1089970077414260853),(1588,8412557571359201657000),(1589,564559297457987292910505246854),(1590,8412526040113757872262),(1591,8043694750228364476572),(1592,25233883239),(1593,134156727836887),(1594,1094495120471548039),(1595,990912328102273181),(1596,208914390679581),(1597,1098993769745629214),(1598,68915671624569631903293594),(1599,1094477526137757831),(1600,68915671629080378624761991),(1601,986391133133455388),(1602,66800641758581733673107611),(1603,936862535504175239),(1604,1878064824006230066),(1605,15772033194),(1606,79168125919262),(1607,128108608233638),(1608,100617126535337),(1609,968375087236792467),(1610,1040432681274720431),(1611,114363102224523),(1612,69823878640316744065187990),(1613,63228227584060),(1614,73448811005867911578877978),(1615,927798153926205470),(1616,8670762444389066588190),(1617,133606165790750),(1618,127001244287006),(1619,7626473246008580983934069625913378),(1620,1396179110363324438),(1621,69823878793458374527279298),(1622,581896499832801746844884795425),(1623,1053941280395296874),(1624,68915929865476964667949194),(1625,927840490828922958),(1626,8486430115490425069607),(1627,981870484633411611),(1628,8486322025807343845510),(1629,963853886832238615),(1630,85768014356507),(1631,13825204315),(1632,6862891406993494630427),(1633,963870386016215063),(1634,1878060425422651434),(1635,564555065922452710034360025104),(1636,1035926881885814886),(1637,551310774452189421937830054026523894480943),(1638,8966144560948835467414),(1639,8966167083895043580058),(1640,1396163716931960863),(1641,65289927305004256930644102),(1642,1360181098931675174),(1643,175925887361056),(1644,68915671629080378624622727),(1645,1099011912090706067),(1646,7932973744041330139274),(1647,101716705263788),(1648,837769598330101899),(1649,7674629255567074533516),(1650,126454038577185),(1651,1990851),(1652,972895731106341011),(1653,118761685672083),(1654,481936842477142033),(1655,1067467472507240593),(1656,117661704470623),(1657,117657408553007),(1658,1058463566552285217),(1659,963873136876363862),(1660,15772115119),(1661,1058463571920994365),(1662,133056679297119),(1663,71032287572741056415268911),(1665,767596577798013753021543342121),(1666,8966081449523707297840),(1667,114359947468889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315445a855b1a09 0x2bcc191878d102e 0x2c26104857f1156 0x1a0416781010961) (w 0x1a3c2f481bd0f8e 0x15442ac855b0a92 0x205c2e485c708be 0x1a06455881b0f1a)) (q (w 0x243c34781db191d 0x1adc42b868097ab 0x205c3f685a10ba2 0x2c242bf82ef0f1a) (w 0xc943a6881b0676 0x2bcc18883210646 0xe5445582090c3a 0x239a340c9570c5e))) (q (q (w 0x13fc27b836106ea 0x12942a3851d09fa 0x164c2e484170aa2 0x1b844a088571362) (w 0x1fbc43386810dc6 0xcec0bb8b090afe 0xc943a688191036 0xe54455820915e6)) (q (w 0x174420b8d068d03 0x1b2436d89b10b92 0xcec0bb86810d66 0x8242bf83951612) (w 0x33dc68188b48d03 0x1e3440b85af18aa 0x5c428748e79156 0x196c53b84e907fa)))) (q (q (q (w 0x151c2f485e1072e 0x15442ac855b0a3a 0x17242e384a508be 0x139443387ef02ee) (w 0x1ec431788e70ba2 0x1adc42b857f0d02 0xc943a682ef0b42 0x2bcc18883210646)) (q (w 0x206c10489570c3a 0x1fb440b878d1156 0x233a0b8c3950676 0x2d5c18588d7027a) (w 0x6f4017824f03fe 0x164c2a885490a8e 0x219c0b886e31282 0x2bcc188881b10be))) (q (q (w 0x8242bf88ab0c3a 0xc2a0b8c6810f62 0x196c0ff84e711b2 0x6f401783e1049e) (w 0x15242a385d10c4a 0x156445a85e90d8a 0x164c46185a10aa2 0x5c435986db1362)) (q (w 0x1fb42bf86810f62 0xbbc40d878d102e 0xc8419183250e9a 0x82430e8af30622) (w 0x13dc63b41719156 0x219c2b688d70756 0x109c1c34395928a 0x151c28e81dd072e))))) (q (q (q (q (w 0x12942a884e50a92 0x1b6c2e485c715aa 0x148c0ff83950d92 0x22d434d82590322) (w 0x9bc32f87b10e16 0x205c2bf826904e2 0xc943a6881b0f1a 0x82430e83210646)) (q (w 0x2bcc0b8825f1156 0x4c414b830882e3 0x8601081cc8413 0xe1e16582cd0c26) (w 0xe562a48911188d 0x15445b486210b25 0x152417182dd005a 0x17c467450f8a9e))) (q (q (w 0x311c0fc850e8b43 0x15430b450f8a92 0xb745e48cfc8c3b 0xbd429f827f037a) (w 0x5c431d884910ce 0x266a310c57503fe 0x31542d3827f19ea 0x2bbc65688630b5e)) (q (w 0x7fc31086470d92 0x2f5440d85530aea 0x1a0667c87db19f6 0x34142c98c551545) (w 0x154c67d86810afa 0x2052340cbd51036 0x132c1d584e509ba 0x2e545028ad5085e)))) (q (q (q (w 0x21ac4a2895711fe 0x207c62a86b30d6a 0x20742bf88550b26 0x206c2a981710d02) (w 0x216462a44cb97aa 0xc6a340c7db0b5e 0x117c46f857503fe 0x17242ac855b0afa)) (q (w 0x1a042e385d30baa 0x192c31d88ff10ae 0x1f6c19a86470c92 0x1e343f68cf919f6) (w 0x16dc54a46c58f8e 0x174c46085930402 0x23fc4a0856b086e 0x191c324864d128a))) (q (q (w 0x15fc18c88bd11aa 0x10042ac83b68403 0x15426183dd0b6e 0x268c2e989b10b26) (w 0x23fc4a08a050ad6 0x1924326894510ce 0x1562bf83350c8e 0x7fc185813911ad)) (q (w 0xede4a288670ad6 0x15fc502861d0ad5 0xc2409888ce8803 0x28b4165827f1206) (w 0x6f40ee84010d5e 0x154c2ad881b0a92 0xedc35985930aa2 0xc8419283230e9a)))))) (q (q (q (q (q (w 0x8043ed80550622 0x1fb4362881d0afe 0x9140b8878d102e 0x1baa265c4cb0f8e) (w 0x7042e385cb0722 0x143c40d85530cea 0x192c32688571282 0x1fbc3c687ed066a)) (q (w 0x7fc12781bd02e2 0x212442f857d0aea 0x230466581a68383 0x230c32488ff05de) (w 0x168230ec64d1282 0x18743ed8b9d16ae 0x15d46268223047e 0x77c12781ff0af6))) (q (q (w 0x303c40d850f037a 0x205c3f6864d1282 0x88e3d887ef0f1a 0xcd22d0ccfd10cd) (w 0x1ec442f81c10446 0x88e0b582f88383 0x70430ec6470669 0x1e3c10488ce8383)) (q (w 0x2064287892b03be 0x206a287cae90fde 0x1684359850f19fe 0xc443d885750422) (w 0x1f6c2c183250e9a 0x1652287c1c10632 0x11742ac855b1826 0x28d44358afd0d66)))) (q (q (q (w 0x143c2be8cfd10ce 0x1f6c67b8583103e 0x70419083190646 0x5c43c688170fda) (w 0x335462641c18996 0x294c2a481af037a 0x165c1c986ea8a1f 0x143c2a885c70b96)) (q (w 0x93c0e381bf1036 0x1fb42be857503fe 0x215c3e387b10f1a 0x160e32689410c96) (w 0x164c40d85510a1d 0x19344a08583181e 0x4e453c45838f62 0x168646b88eb09ee))) (q (q (w 0xc943ed874d10ce 0x217c2c18335117a 0x171c2e785928b07 0x206c311850e8b9f) (w 0x16842e785510aa6 0x22f419287db0e9a 0x191c35986c9066a 0x1ec440e81c10b06)) (q (w 0x1fb402a41c18996 0x1d32287c171102e 0x143c1888325076e 0x5c44a28c230fb6) (w 0xa74229450f8afe 0x23645c28c1b053e 0x195422c84e7102a 0x33dc2e884e507c2))))) (q (q (q (q (w 0xc8c0d387db0e9a 0x1541908319064a 0x156440d854903be 0x164c60788c30aa2) (w 0x143c35986db1362 0x5c43c688170fda 0x7042bf84cb0f62 0xf40f4809a8a1f)) (q (w 0x1c2c3968a530a92 0x5dc20b85511036 0x164c60781830302 0x1acc3b588a31362) (w 0xc943a683b70c8e 0x80402a87db0622 0x5c43c688170fda 0x7042bf84cb0f62))) (q (q (w 0x31545af40558a1e 0x4e43a641c1903e 0x10420f4c325170a 0x21e2100c9d310d2) (w 0x70437989570b1a 0x315440f81710f8e 0x15f431086c88383 0x154c1dbc96b0b8e)) (q (w 0x31540e08bd51036 0xc6402a82690f62 0x215c34085c68997 0x143e2ec86ed0be6) (w 0x169c2f0827f070d 0x17b42e385af0b72 0x15f4449438790ae 0x1a040b585d305f2)))) (q (q (q (w 0x192c31f86e1066e 0x1e3440b850f070e 0x1f1c29b87db0632 0x23fc34085d28b07) (w 0x16862ec8a150be6 0x18fc13f85ed0595 0xc642d786810b4e 0xcda310c7c70fb6)) (q (w 0x28b4167876b02de 0x18842e986e50c9e 0x16342a481bd0b42 0x2f543e385830aa2) (w 0x9a43d8826f04da 0x1f6c265831900aa 0x19d40e5853e82df 0x184c103864110ea))) (q (q (w 0x18242f0827f0c32 0x154c2d785b90b4e 0x1e3440b82c9076e 0x9a4137826d02e2) (w 0x2074265831900aa 0x30fc31041cb8aa6 0x7fc1118336840f 0x1b542ba864f0be6)) (q (w 0x81c4b585c70afa 0x206c2a981cb0a1e 0x1ec412f84cb02de 0xc6440e805504d2) (w 0xf842c8416f8fb6 0x97c4c3816e8397 0x207402a82690f62 0x1b6c444880682df))))))) (q (q (q (q (q (q (w 0x315443585d30806 0x15fc18c8855103e 0x9a43d8825f02e2 0x154c02a82710e16) (w 0x2f5440d820782de 0x88e02a82690f62 0x10021dbc57f12d5 0x33dc1db832112aa)) (q (w 0x9b40b8878d102e 0x88c3ed826f04d2 0x1ec45ea881b0aa6 0x88e0b7805504d2) (w 0x174c2ac83dd0be9 0xe1c50285d71182 0x285437686ad11fe 0xe1e18c857f0dde))) (q (q (w 0x2644357816b1569 0xe1c12c81ff0ad6 0x1fb42bf83190382 0x97c0b8878d102e) (w 0x9a43d8826f04da 0x5bc11187c700aa 0x16e42e9416b840e 0x1ab447f84010642)) (q (w 0x7062bf86ef142a 0x16c446b81e90ba5 0x182c1658629051e 0xaac14b8a2d0db6) (w 0x1e3c3578945013e 0x84c105856b119e 0x15fc0e0825903fe 0x9b40b8878d102e)))) (q (q (q (w 0x88c3e3816f04de 0x7740de816b0fb6 0x1ec412f825b03a6 0x1b220b5c05504d2) (w 0x9642e381ff0bd6 0x5c42bf885518aa 0x15413487b104be 0x5ac40d855302de)) (q (w 0x5ae356856a80ab 0x15ca0b7c3c9168d 0x5c61e48a7514c6 0x153c5e881f914ad) (w 0x261a0e0c549188e 0xf2c3bc41e984be 0x4a609485da840f 0x235a111c57f1829))) (q (q (w 0x2d321c3c8eb0792 0x2ca400283b7805e 0x9c45dd440184ba 0x16b423584508807) (w 0x23fc4898aa48997 0x160e2108a5e8a1f 0x16861ad84f51519 0x176a129c1bd04a5)) (q (w 0x108450645eb81be 0x182601f809a8beb 0x262060c4650181 0x5cc16843f787ee) (w 0x496092812888cb 0x1782094c57f0b25 0xc740e281bf024a 0xbec17a831b08ca))))) (q (q (q (q (w 0x4962ec85f3145a 0x303a0e2c0d90bd5 0x167a18dc1c70b76 0x1a640d385210b6a) (w 0x20c03f85e488cb 0x20e661876a80ff 0x248a2cfc1c50bc1 0x80c17a45bb83fe)) (q (w 0x182e28f85a28bd7 0x15ba30cc1f914e5 0x188628f8a150d56 0x188e15a82bb05b9) (w 0x21ea314c26915ed 0x98231fc1450886 0xa84378464180fe 0x1abe1738c2e8d03))) (q (q (w 0x1d62362c1570129 0x18ac14746f38b62 0xc9c19489e48c57 0x1ec61098ae68f1b) (w 0xcc240cc27312dd 0x2156184830f0462 0xe00185fb025d 0x4be19f83430925)) (q (w 0x6f4125825b055d 0x29431545fb84be 0x16142bb462b8336 0x216613982588b0b) (w 0x204242fc3250e95 0x2140014869810e 0x8442c240038102 0x2226463876090f3)))) (q (q (q (w 0x11ec66180d70e35 0x231e13a8c909157 0x32c246ac2691099 0x502473c1bb001e) (w 0x20d2495c013001e 0x20d430d4991926e 0x295e0cf82dc8c37 0xd0c3f889ff0ffd)) (q (w 0x1f64043876294c7 0x29de03c870294e7 0x18f253cc0870fb1 0x75c3af4a8d84fe) (w 0x2bdc1248a488ebf 0x1f2254ac12d0632 0x25d2551c81501c6 0xd1c2a34975824e))) (q (q (w 0x2ad60368094954b 0x2b9e00280070281 0x331a577c2110ae9 0x51a579c0090026) (w 0x1efa584c005000e 0xfc04a4b5f825a 0x2eee036815c970b 0x295a5f0c0c902b9)) (q (w 0x7b41714a578346 0x2c0e1748b029827 0x25260ac269145d 0xa2431e4c8f80ca) (w 0x32b60de8bd09923 0x32c613f80cf148d 0xbaa5e8c00717a1 0x39c32c4cc783e2)))))) (q (q (q (q (q (w 0x226e44d856c9997 0x335619483271789 0x46a67ac57f1021 0x4c3484cf78192) (w 0x26267dc00f0012 0x1fc44374cfd80da 0x1e5a437c8210f22 0x8f40ae41ed83da)) (q (w 0x304c08c47978656 0x134a67fc2e91827 0x68a1dac12b076a 0x8bc4734d018542) (w 0x341604387749a07 0x2042683c0870ee5 0x31c441b4d099a0a 0x343663887e29a17))) (q (q (w 0x2b92687c11f1295 0x243c94ae581c6 0x4e4118013001e 0x1c42579c71115e5) (w 0x33d42eb4d1180f2 0x165c3db85949a27 0x345e043880e9a2b 0x275a68cca3f1865)) (q (w 0x104a68dc37f1676 0x2cec2504d1d865e 0x1c3409687029a3f 0x347a690c17500f2) (w 0x239268fc37f1736 0xcbc4eb8847040e 0x2e6c58b8b3b10fe 0x81e623853706fe)))) (q (q (q (w 0x1d7a472c5371a3d 0x14c42a3475f8362 0x348e1bf84a09a3f 0x34963cc800913b5) (w 0x3c0dd800918d5 0x349e2a9887098d7 0x1b3c442c3491109 0x112468d46cf86fe)) (q (w 0x221644284149a37 0x1b7a149c0e70525 0x317424e811508da 0xbc0f14d2981de) (w 0x284c427874e83c7 0x34ae2bf8a349427 0x33ea696c1a10af5 0xf2c52b4cfb8ea6))) (q (q (w 0xfc46774d2f8692 0x112698c5890b0e 0x1772609c1191826 0xe8c0234d3380be) (w 0x140a1d1c0930132 0x9041fc450387d2 0xfe62988cce8483 0x832104c3270411)) (q (w 0xb24455420d84e6 0x2f8e2828be29157 0x316a1dac5070769 0xa4453f4c5b816a) (w 0x2eae0038baa94ff 0x22d230bc1990c2d 0x267458848b5833a 0x25de0cd89769623))))) (q (q (q (q (w 0x3182642cc850615 0x6bc65c4c618362 0x2eae00a8baa9973 0x22d2282c5051831) (w 0xd6c37e48b58a5e 0x1bf65f2845308d2 0x239a60ccad50e29 0x327c3b94ccf846a)) (q (w 0x34d625586f4993f 0x304253bc11f14ed 0x16b426f84dd0542 0x5fe0bf86f69823) (w 0x5fa0bdc17b0e35 0x20920bcc17b02f2 0x5fe2488b4306d2 0x25f2097c12f0fd9))) (q (q (w 0x8fc626497d8246 0x303436688629a6f 0x34e614e81a28d9b 0x20e269dc1db188d) (w 0x81a69ec87113f6 0x2c5c5c688e503de 0x1db4275897c840f 0x25f63b187750e76)) (q (w 0x20ea569cad306c1 0x2c5e3ac87e71a1e 0x112460889671865 0x1cec0c286f89823) (w 0x1c0a0bcc17902f6 0x32dc3b6417b80f6 0xa746494185997a 0x240c05981a09a1f)))) (q (q (q (w 0x82c4734d3f8612 0x350e0d08c4c9a83 0x93a482c0f11209 0x193c4514d4584d2) (w 0x6ac0d683309a8f 0xa7407889da9a93 0x104411d89429a97 0x85c1e682590aee)) (q (w 0xd8c217848a9287 0x35362a985b10a3e 0x295a6a7c0ef0d0d 0x2d1a6a8cce718be) (w 0x29926a9c3c91416 0x9726aac2e5017a 0xa740d04d5785b2 0x1cea6acc30b0612))) (q (q (w 0x187c19c4d5b826a 0x357621f85a88c3f 0xbb26a7cd4f0e3d 0x295c0d481ad01fe) (w 0x119c62040ff9a9e 0x182a620c45506ae 0x31045b7460b8866 0x1da44ff87749883)) (q (w 0x85c64588f89a9f 0x6b40d182b8842f 0x1eb63d68d589abf 0x2e4a535c0bd14d5) (w 0xe7408b4b938f4a 0x23bc6964d618732 0x2e405d85ac9a5b 0x359628f8c569ac7)))))))) (q (q (q (q (q (q (q (w 0x26be1e589af0bb9 0x5126b3c4a50939 0x9fc2f54d698886 0x6f432382e50c76) (w 0x17ae101861f0672 0x18ee3ba850b1039 0x254e611857f12a5 0x32fc3b6850d1011)) (q (w 0x18fe31f8b12997f 0xc6460689e305f1 0x278e10182690afe 0x17ac4f480eb0e35) (w 0x9da2f5c2690a16 0x22fc04d80950472 0x61c37c871b0066 0x5142f581770312))) (q (q (w 0xc5c61d863b13d6 0x24640058c350e76 0x1dcc47587631096 0xd822f5c0550a16) (w 0x27ac2c181451682 0x18fc31d89e3023a 0x2c3b985eb09ee 0x142c47587631232)) (q (w 0x23ac53d884b00aa 0x141e48b188bd7 0x9a42a989528c7f 0x142c3bb87730a3e) (w 0x17ac31f8a7b0c76 0x23ac02a850b0ec6 0x119c22945eb9096 0x9f40168a668c7f)))) (q (q (q (w 0x2f6410f8c371306 0x142f581d904b6 0x120c24545eb91d6 0x120e366847d88fa) (w 0x120a4a9cc5f18fd 0x254c3bb89330b62 0x1dcc134857f0aa6 0x17ac31d80550a16)) (q (w 0x154c24149e39096 0x1dcc28f85b10afe 0x97c4a9850b0eee 0x278c0ec825b00aa) (w 0x23ac2f5863b14f6 0x17ae2108a748907 0x120e47581710905 0x31cc4f1c4b30b81))) (q (q (w 0x27a62418c7516ee 0x1b42533cbb51235 0x218c28f857f048e 0x20c441a8c650aa6) (w 0x12944e18643105a 0x190c21089ce8c87 0x12844d689e90016 0x2dfc24180f30702)) (q (w 0x14344064643800a 0x10f457149cf8ee2 0x2c4e18a4d0942 0x1dcc286880e95c7) (w 0x31fe6038bb4986f 0x15fc13485b10d99 0x1caa366c7770eea 0x1b342868d6b8302))))) (q (q (q (q (w 0x128425286cd96aa 0x246c532802f0f6a 0x17dc61b80f3000e 0x120c07980070c86) (w 0x145c20945f793d2 0x2d561c086438942 0x35be2418d6d81e6 0x1b3661b86cd1235)) (q (w 0x1ddc3ba85b11765 0x204c5f68bb29ae3 0x255c6b8850d1022 0x2f9c13f89850d92) (w 0x30dc25284b90d9a 0x171c2868bec8d9b 0x192c4ab88571ae2 0x2ece2a988a30c8e))) (q (q (w 0x4e40bc86df0225 0x14741f38c0707de 0x13d41ad835502ee 0x30dc5d9891a87df) (w 0x9740f88d409767 0xfbc5d98d4184b6 0xb94171827f0522 0x1b34250802f0052)) (q (w 0x17dc6b789cf15c6 0x27a424180f30016 0x1c6c286872a87df 0x1cec1928b0e8bef) (w 0xc943a246cd8eee 0x77c1c2854e93d3 0x2b8a1f7c48307de 0x2ece22489b7126e)))) (q (q (q (w 0x273c10d83c90af1 0x29a26b7c1b70a66 0x35bc57189b30786 0x120c07983ef000a) (w 0x2b8c53a89ce94d3 0x1ee600587b89adf 0xb7c64083030b09 0x31322c2c35d01e6)) (q (w 0x320643c82e50606 0x7fc2e58861049d 0x34942508bd3094a 0x6f40ea802f0b0a) (w 0x154c43c82691902 0xf0c3dc8c371236 0x35bc1ae835b1366 0x120c07983ef14d2))) (q (q (w 0x299410a83ea849f 0x1c12781d91ade 0x120c07983ef1766 0x161618c8970849f) (w 0x6bc1708c990551 0x14c42b28c210362 0x2a1c1c2854d096e 0xfbc5d9824f03be)) (q (w 0x93e003848301e6 0x141c3b942a991ae 0x3cc37442e1904a 0xaa61278cbf0552) (w 0xfbe3b885071045 0x1afa127c24f0552 0x34cc4d742a992b2 0x19645b486f08907)))))) (q (q (q (q (q (w 0x248402a850b0906 0x2b0c34946e9849e 0x120c6808a168de3 0x1ba63748921049e) (w 0x23aa430c213061d 0x13cc61946e98dd2 0xb5469784dd10f3 0x11242d68681049e)) (q (w 0x68c27a891e92b3 0x93c4ac8909126a 0x11242d68681126e 0x1964286878a92b3) (w 0x304409b89ea92e3 0x25c422489f71866 0x1ba4127868112b2 0x196428387928dd3))) (q (q (w 0x26be0a2840c92b3 0x262625989891865 0x10fc462c4991189 0x32dc2c24a698022) (w 0x9a44be85070fba 0xce45b9864a8b0b 0x90a543c2690aa6 0x2a1c007831100d2)) (q (w 0x644021827903fa 0x5dc1f78a8b0b0a 0x23ec64b858704ba 0x1c6a021ccbf0a3a) (w 0x2532034c72f0a0e 0x109c2e386d11282 0x157c0218553082e 0xb542d7837306b6)))) (q (q (q (w 0x30cc13f829505b2 0x16b44fb85a50936 0x32fc170898914d2 0xfbc12780f112b2) (w 0x10e37488d701de 0xcd216ac499135d 0x154c2f745858b9e 0x10c4b388c48b0f)) (q (w 0x3c44ac8011197e 0x1ba446b83ef049e 0x10e02189671866 0x2316150844d0b59) (w 0x26b4484843f0f39 0x10c462895907de 0x1e7612786e911ae 0x169424e829513c5))) (q (q (w 0x235c021879d0b5a 0x10fc49a479d8dd2 0x1e74462c421028a 0x235c021890907de) (w 0x10e3748cbf0dd2 0x1ba63b989470eed 0x1e76467850b0cb1 0x206e40d850b0ee5)) (q (w 0x2e524a6c57f0d71 0x21b4364848912ae 0x24cc2d8847d10c6 0x11f628585530eee) (w 0x18ec40d804300aa 0x154c4aa8a048913 0xee424449558a3e 0x122647588d70086))))) (q (q (q (q (w 0x1a56006813d0d29 0x24d223ec47d0c75 0x26264d6801517d2 0x23bc26e843d05a9) (w 0xd8c2178a5485ab 0x215c33a8b950b8a 0x1b6c370884912ae 0x25522e2c5530a3e)) (q (w 0x93c34b82d50756 0x1bc427286870b62 0x1a4c23d85b10b8a 0x274426e42d5849e) (w 0x197416a89708de3 0x1224021824f0cc2 0x20d44a3883085ab 0xeac1de8989105a))) (q (q (w 0x26bc2898b46935f 0x112c4828b6f094a 0x10c12782d501e2 0x141c41442d58912) (w 0x1ba617089470dd2 0x9a44a28a431515 0x261446486c904be 0x15fc65f82e1094a)) (q (w 0x26be12f8a429193 0x1a7c32786ab0676 0x5dc0de85410d4e 0x147417289db06c6) (w 0x15fc4648ceb158a 0x10841ad8043049e 0x12241f780f11312 0x15061708553197e)))) (q (q (q (w 0x1a7e41385070ee9 0x26242108a9b0a81 0xfbc127895901e2 0xb5434f8cbf0912) (w 0x8d41a8858a85ab 0xf242bd85730342 0x29d45b7423592e2 0x8d4078844b136e)) (q (w 0xd4616a8489049e 0x26222a0c5070e19 0xfbc4ac80f1123a 0x93c16a8351197e) (w 0x6dc13e42d58912 0x10445d88259028a 0x17443e8b93132a 0x247c270843d027a))) (q (q (w 0x442448043049e 0x2b521a8c2d50796 0x20c463286a78b8a 0x103243ec82d106a) (w 0x122428a89d31706 0x24761a882d50796 0x24744d6887d06c1 0xd4427284f509e6)) (q (w 0xb5400884890086 0x24761e284dc86a3 0x262600884971386 0x147c4e8c50d1025) (w 0x1acc4a28a051266 0x20424f1c57f0b22 0x1dda52ac7750a1a 0x10bc5ca49d193a2))))))) (q (q (q (q (q (q (w 0xeac35984dd12ae 0x154c2d889e30b22 0x278e4e88a550afe 0x14fc5dc825f187d) (w 0x193c42482470676 0x1b5436486d102ee 0x278c20b85c70a3a 0x12244c485530b62)) (q (w 0x147c2bf89cf05aa 0x30dc52a804313a2 0x25ec431424786a2 0x25ee25285b1172a) (w 0xd8c2a985b10915 0x2dbc217897b0942 0x147c244824f048e 0x30dc52a804313a2))) (q (q (w 0x16c4353424786a2 0x91c353c4e50917 0xd4461b8a5513a2 0x1382123c4890086) (w 0x91c1a8c3cf1302 0x91c1e78a0b05aa 0x12dc58e424785aa 0x12cc0a288c89313)) (q (w 0x32fc16a80110912 0x2326123869f07de 0x2a2c28e81770d71 0x62c5f74a8785c2) (w 0x2a6e2a985870b8e 0x114561c46d0225 0x3bc60982e9126a 0x146c54d893580d2)))) (q (q (q (w 0x105c2138421028a 0x303c35b8857150e 0x441278a8b04d2 0x32fc4c483ef05c2) (w 0x24b434e8c0c950f 0x9641b181bd04be 0x1a7664b841304ba 0x2a6c2e3827117dd)) (q (w 0x1adc42b89350aa6 0x10840a2851b0b22 0x2a1c34e8417084e 0xb54008824f1192) (w 0x122465f898907de 0x15fc17085530086 0x1dda34ec2470d3e 0x1a72464c8290a0e))) (q (q (w 0x232417084890d4e 0x10e123869f0086 0x15cc21080630b15 0x10c1e688fb1302) (w 0x10e16a8247197e 0x251c031c75d10d9 0x20d44188c650a3e 0xd1c1a4840c848f)) (q (w 0x31942bf890c85ab 0x126a244c5531062 0x256234ec34b068e 0x1642353c011002a) (w 0x2e52436c56912a2 0x3232486c57f12c6 0x15da2a0c26b0a82 0x29a44ac493596c6))))) (q (q (q (q (w 0x3c45b849518936 0xf1409e84e092c7 0xc6428687d894d3 0x1b364e88b0f0d9a) (w 0x2a1e1e589d309c1 0xb944cc81db1095 0x47405980b90632 0x10c4c784df0ec6)) (q (w 0x2d1c1c3863b0756 0x111459f499991ae 0xef431d857f1332 0x142c3ce8b47070e) (w 0x235c1278055150e 0x10c47589191242 0x246449088d71956 0x2cea4ccc04311d6))) (q (q (w 0x2d945c64a9b9a3e 0x24540214b0f86fe 0x112c4c74b3b9332 0x25c25b1ca6912e2) (w 0x1d8a5b7c011002a 0x30c25b8c7d90a1a 0x351c35e491d923a 0x10c2a385510b26)) (q (w 0x1a145864b8384d2 0x2ed41fd81930b12 0xf146aa84e100ae 0xde424c836116c6) (w 0x10f45ea891b1706 0x24144b8891d0892 0x266402181770a32 0x15fc1278b6f139e)))) (q (q (q (w 0x5e22c4cb3b14aa 0x76c36682770132 0xb9444889c703ae 0x3c405c813305be) (w 0x137448e83ed12e2 0x270c5538b6309be 0x147425284b9096e 0x273c4cc80430b12)) (q (w 0x16261278b3b16de 0x1464482835112e1 0x146659d8999049e 0x1a14366809502f1) (w 0x25c46aa813700ae 0x26dc5a384970892 0x270c5b183c31366 0x147425284b9096e))) (q (q (w 0x273c4cc85890a32 0x5e61278b3b16de 0x250428cc2690b25 0x151c371891b0aa2) (w 0x29542bf8ad517aa 0x135450589d10086 0xd841bc883d0936 0x139427a84f31386)) (q (w 0x93c4e78b6f02f2 0x32fc59d89990086 0x143437c41799676 0xf3c26e45898e12) (w 0x31fc48d46cd9862 0x10c48e8bd5087a 0x24144b88b6f139e 0x32fc47581790a2e)))))) (q (q (q (q (q (w 0x24144b88351049e 0x23ac0bc824f0a2e 0x1b8e0bc8515197e 0x1c2a482c43d0289) (w 0x9ae1358c8d0a16 0x1f6e3ed850b0ec5 0x266602182070dc5 0x1e7418c86950ec5)) (q (w 0x102c47f8b470ba6 0x15fc4d8887f0d6a 0x10c20b824f0c76 0x9c448c88d7084a) (w 0x5e437184270df2 0x15428587770b62 0x5e4371842114ea 0x2f0a4ccc99911ae))) (q (q (w 0x2ce44eb869d11c6 0x144402185371736 0x2464471451182f2 0x5e428888d71242) (w 0x346c288c9990dc6 0x1b8c02185371736 0x270c21f89d69333 0x2e6c4cc86a7028a)) (q (w 0x10840218537049e 0x10e28881790dc6 0x110c48f86810f39 0x248448c814511c6) (w 0x1b8c288804311ae 0x1d7a021c179049e 0x14343e241798c32 0x2dba127c0430ec2)))) (q (q (q (w 0x34c39d450d8016 0x2dc40998ca9063e 0x27cc48e8b6312e2 0x12dc43f8aa7070a) (w 0x28b44e7850d1386 0x1b2c47f85d30daa 0x23ac25c85f70b92 0x29542bf84a5049e)) (q (w 0x202c1a645118b62 0x251c1c783ff08ba 0x11ec4f1848b12f6 0x273c28689c307b2) (w 0x212429f86750046 0x23ac25289850d92 0x274452a851f0aa6 0xd364af85d28047))) (q (q (w 0x23ac5268b631401 0xe1443f438f8a1a 0x273c475835516c6 0x4f45db81e088bb) (w 0x2b5c2508b650056 0x10f422e836106f2 0xc4418c8b71071e 0x144428e8177069a)) (q (w 0x16c428689cf0086 0x144652a857f11d6 0x2dc45ca842f071d 0x25ac364831912ae) (w 0x30dc2a980230b8e 0x16c452a857f0a22 0x10bc5f5402393a2 0x270c2e489b70d92))))) (q (q (q (q (w 0x10bc35f438f894a 0x33c323849d12ae 0x14740bb898d066e 0x16c41448319071e) (w 0x23ac22e89c2871f 0x25c2288c50d139e 0x17264758a4d131e 0x2b741c2802b0a9d)) (q (w 0x14442e4844b12e2 0x246a288cacf11d6 0x15cc10a857d181e 0x2ee2371c3c307d6) (w 0x5dc5ce88a3042a 0x282428e85c909b6 0x193c4a086e31386 0x154c2e386d50da2))) (q (q (w 0x2dc45678511186e 0x23ac2d88023071e 0x143412789d1139e 0xe3e5598a008047) (w 0xd841bc83a10a8d 0x273c28688eb08ba 0x2dc432788bc88bb 0x30dc4d8845d0d7a)) (q (w 0x301c2c489e304e2 0x23ac52a838f087a 0x8c20b850d139e 0x1b34059897088bb) (w 0x293424e89b709be 0x242c533451191d6 0xa2415488bc8b93 0xf9c1f885c88553)))) (q (q (q (w 0x30dc0c5858687e3 0x1de4076854d0bee 0xd8457183a1072e 0x2dc4567897107e2) (w 0x301c2c482710552 0x1444217844b087a 0x27444e788eb0a2e 0x8c20b850d049e)) (q (w 0xef44e1402388ba 0x2e9c3b043f18692 0x20b222ec0430a16 0x91c41644898912) (w 0x131c10384a507e2 0x125443d42478046 0x91e011824713da 0x19743308d4d0d25))) (q (q (w 0x2a1c5a384dd081a 0x12740598c02898f 0x25522c3c04309be 0x197433086930b62) (w 0x8c58785870896 0x2cc09f458991de 0xaa209fc4df093a 0x1dfc330801704e2)) (q (w 0x63c09f842f0896 0xbbc02185890326 0x33746a483068553 0x127409f8b690166) (w 0x1e0a09fc8ef09be 0x4fc22584db0346 0xeac2c482a9031e 0x256c587851d098e))))))))) (q (q (q (q (q (q (q (q (w 0x23bc1238023150e 0x91c6a98234848f 0x8d60118a8712b6 0x10c3b0850b0f8d) (w 0xaa62858776848f 0x1f6c285845d0eed 0x119c4c7445d80aa 0xdd41c183610f3a)) (q (w 0x1dcc5d38a9b0fb6 0x2a1c285847d0eee 0x1684477824700aa 0x131e11a89190046) (w 0x131c01183871629 0x320c18444c7846a 0x2dca2c4c311064a 0xcdc253864b0f6e))) (q (q (w 0xa0c2c4834d11e2 0x1ddc2d8848504fe 0x142c22e87650eb6 0x131c28e805502ee) (w 0x122211ac235048e 0x12944e18a75040e 0x15fc28f886c8507 0x20b42a9890c869b)) (q (w 0x51441a8c651062 0x81c378842f087a 0x105c47782830bd6 0xa0e01182350842) (w 0x9ac2a888b71095 0x9ae2bf89b10b22 0xaa662a85b10551 0xa9c50882b708f1)))) (q (q (q (w 0x174c0ff8311060e 0x1ad44a288ff0ada 0x102c3ce826b0d66 0x247c26e898f0756) (w 0x51421384170086 0x18ec2bf88ef1232 0x117601182350506 0xe0c20586950f39)) (q (w 0x12261e58694890b 0x10541d584db1135 0x251447f85d30622 0x1e7413586b30d6a) (w 0x105c22e8445090a 0x23bc48c8145084e 0x122411a863b0afe 0x2432135c0230506))) (q (q (w 0x154c40f834d143a 0xaa411a841708fa 0x8d21a6c2830c76 0x2e9c3bb42358a2e) (w 0x9ac02a87db0a16 0x91c1a6881b046a 0x8c1dc82830552 0x142c37c40238506)) (q (w 0x141c3e442358e16 0x1ba2123c0430ec2 0x147c2d88cbf00c6 0x21ba031c8c905c2) (w 0x281421b83910986 0x21244a2853d0aae 0xc8419185c70d92 0x122c2e2845f0ba6))))) (q (q (q (q (w 0xb842a9851f00c6 0x32fc46b82070afe 0x1a7c46485b1048e 0x2dcc35b40638046) (w 0x15fc17085530b22 0x1a7c0318417040e 0x23242d88cbf11ae 0xefc4e140638046)) (q (w 0xa0e208826b8692 0xd3665f83ef11ae 0x11763ee85070ec5 0x97c5458319130e) (w 0x193c19d88a3066e 0x14740bb85c70daa 0x81c1708553069a 0x23242d88cbf11ae))) (q (q (w 0x1a9a031c02300c6 0x12cc13589c30f72 0x9ae1f78cbf11ae 0x8c65f820711ad) (w 0x1c3428386f8869b 0x25042cb827108fb 0xb842a985c70da2 0x18c20b8427069a)) (q (w 0x8c4648cbf0b62 0x18d40ff89348047 0x71c2a082cf0c66 0x1a9a031c2e1048e) (w 0xd6c619434d8016 0x121601184491862 0x14742c3818f027d 0x24dc24283f118ea)))) (q (q (q (w 0x112426f84dd00be 0xfc4378413f8046 0x24dc26e813f071e 0x4fe01188ef0892) (w 0xef451f8b2d06c1 0x23ac01188ef19e2 0xe3e28b813f1232 0x280c11a81910e75)) (q (w 0x23aa242c17710b6 0x68a261c919167e 0x11ac43f8d630706 0x23ac261835713d6) (w 0x26bc42544c39232 0x130c40d86b9181a 0x191c32689451282 0x33c40bb83bd090a))) (q (q (w 0x8c477851d150e 0x15428588eb0afe 0x1f6c60d873a890b 0x193c42d88bd0312) (w 0x110c13889b10d7a 0x105c2138145046a 0xe3c02a850b090a 0x4fc47589190c76)) (q (w 0x20a09fc02311de 0x270c28840839156 0x112449b887b136e 0x8d609f802311de) (w 0xe1c43d8d6919e1 0x4fc11a88eb1232 0x30ca09fc02311de 0xfbc65f84b316c2)))))) (q (q (q (q (q (w 0x8d609f88d70046 0x25642268ceb0b59 0x25345458b89070f 0x5dc4ad891505c2) (w 0x32fc02182350a3a 0x4fc34f802311ae 0x171c13f85aa846b 0x1adc5168857059a)) (q (w 0x15fc2a985910d7a 0x10fc06789d705c2 0x10840a288c51386 0x32fc34f8235082e) (w 0x235c1a6824707de 0xa0c11ac023027e 0x4fc46b8cbf07de 0x4fc2088cbe8507))) (q (q (w 0xe3c1e68386871f 0x8c46b828312b6 0xa0e09f8cbf046a 0x32fc141842708f9) (w 0x62c2f74387827e 0x250c66e827100d2 0x18c54583871652 0x275c20582e10aa6)) (q (w 0x10fc067849b149a 0x10840a288c504d6 0x8d41418417084e 0x235c65f83ef069a) (w 0x8e0218023027e 0x215c1678aa90b8d 0x33c37286e1145a 0x13941bc84a115aa)))) (q (q (q (w 0x16c452a824f0046 0x18c2458c3680c7 0x270c4e884e514aa 0x13cc27a850d06c2) (w 0x282a031c9cf0046 0x273c4e1849b09aa 0x1a601184f50a1a 0x25fc5b8883f1771)) (q (w 0x2da451680cf1952 0x13641e786d51376 0x154c50585c709aa 0xd8c1bc837b186e) (w 0xd8403185b100d2 0x273c4e8824f0a1a 0x18e01184f309ea 0xdcc1b08a7510f9))) (q (q (w 0x144c34e827b040e 0x18c27984f509ca 0x21e401140638046 0x8a031c0630892) (w 0x2afa031c0630a2a 0x171c31d86cb0afe 0x139440d85530772 0x18c01182a911d6)) (q (w 0x15fc2a8896c80d3 0xdd44f6863b0a8e 0x238c27282a900d2 0x13d448c836111d6) (w 0x18c490802309e6 0x103426a8c3280d3 0xd8447588e306ea 0x248427984f51232))))) (q (q (q (q (w 0x4fe011806300d2 0x23ac1bb84830f39 0x13cc27a891906c2 0x18c03489210046) (w 0x30cc26a844f081e 0x246447184f3027e 0x1a447589210046 0x122c170406380c6)) (q (w 0x2324272869f040e 0x18c01188d7197e 0x8c1f48a0a80d3 0x20fc654845c827f) (w 0x25fc36a8a8b145a 0x25645b480b30b8e 0x126c067836311f6 0x270c23489c91376))) (q (q (w 0xb842a9813f06c2 0xd342d88247040e 0x2624034802307de 0x18c46488d7197e) (w 0xc6a034c0230a2a 0x16bc54585a704fe 0x11344ac896d1712 0xb842a989671866)) (q (w 0x10c2bf895b122a 0x91c65f802309ca 0x18c34f88d700d2 0x282a021c0230a2a) (w 0x4fe4b38c331662 0x10c03483ef0046 0x256c4a8423580c6 0x12dc1b987bb135a)))) (q (q (q (w 0x235c03483ef046a 0x4fa11ac063197e 0x1a40218235084a 0x18c1f78cbf0046) (w 0xd6c2218c308047 0x18e0d58d428087 0x1a60cf81a9188d 0x26c11ac23900e5)) (q (w 0x1a745c74247812a 0x84c594424f907a 0xd2c00a8b6c84d7 0x46415e80cc84f7) (w 0x268c41342838226 0xb860118ab88553 0xc6e0c1817d0ded 0xd363e680d30e65))) (q (q (w 0x133a1c3cd4f0ed9 0x5ea1c7c023025a 0x5f43a7417b8322 0x60438c43ef8eda) (w 0x141417989a28817 0x1ab434586db0ada 0x15fc37788a510ce 0xc6415442f38046)) (q (w 0x8c5468c9c881f 0xfd44b3850088bb 0x8c57b43f595b6 0x120e21789fe88fb) (w 0x1172242c3191a25 0xec4179448b8632 0x23fc242877505e7 0x121601184e5142a))))))) (q (q (q (q (q (q (w 0x1a0a261c93715a5 0x4b424544c78046 0x103a242c4e5090a 0x8c27284851466) (w 0xc7c091845c890b 0x175c2be8ada8247 0x8c50a88ff09ca 0x297455e8a6c863f)) (q (w 0xc6418f445d8046 0x70c167431f890a 0x102e0be840a8387 0x1c22242c3b11409) (w 0x22c2245c7690306 0x14c4529450186f6 0x3a408945078366 0x3cc570450b8186))) (q (q (w 0x144613483348a1b 0x2b5c250802b03c1 0x120c418453d86f2 0xc7a241c80d126e) (w 0x8c517431f99ce 0x155e0118c148a83 0x102c38d81870e75 0x1d2c4ff8756830f)) (q (w 0x285448984cf0242 0x28522c3c023070e 0x1d5c1d8857f198a 0x9640ff885f064a) (w 0x15042ab825f055e 0x16260c3802305c2 0x16ae0118a331a25 0x9bc35588b51409)))) (q (q (q (w 0x28bc1d88a151a56 0x217c19287570646 0x14dc01184e505c2 0x28ec21785868b8b) (w 0x162425c8bff0b8a 0x28cc63c458789ca 0x1626011817d0eea 0x34ac4ff85af1531)) (q (w 0x8c2c4874b0eae 0x1d8a2c3c4e50b0e 0x11a4542458982fa 0x161e1fa85868b8b) (w 0x13942e4ca330551 0x8c2c3874f064a 0x2a243b443f587ea 0x71c38045878e96))) (q (q (w 0x82c3cc45eb8e26 0x33a460145ef8532 0x18ce6048adc8bef 0xc2231ac7b11689) (w 0x222a2f7c30b0bde 0x1a0e0ed863b98be 0x1a5609a8131177d 0x1a7e0ef80f313bd)) (q (w 0x2c2c02e81310341 0x2462846a79142 0x174451088b48d6b 0x250435686db090a) (w 0x1334191868911b6 0x8c2bf83b1098e 0x13fc63184c28d13 0x1a2421786b789fa))))) (q (q (q (q (w 0x13943f087d90fca 0x244c33646b98a6e 0x16ac1888a150612 0x17b4614466d8046) (w 0x26ac376827f15ae 0x139440687c50cda 0x245c3d846bd8046 0xde456b8b6503a6)) (q (w 0x20c2365c5131356 0x1af436586898d12 0x1a0c28984c3085e 0x13fc27e853709ca) (w 0x318c29e89aa8987 0x139435e86890986 0x13f4619842f0a6e 0x155435886a68987))) (q (q (w 0xfd435c84c30d3e 0xe1445b44c3863e 0xe140ee854e8a7b 0x4c40d083068d07) (w 0x18d63d886351172 0x1a2609a81310f15 0x305234fc8230d95 0x22c43b6872f0302)) (q (w 0x1ac601183791046 0x1f24523827f1205 0xea2353c0230d4e 0x10742ae870d0082) (w 0xca43188013082e 0x1e4c3538311064e 0x1a7c3d982690d62 0xde422684a1019e)))) (q (q (q (w 0x13fc63189ab0d6e 0x1f74413882309ca 0xfd418f84c31012 0x1f644ff87e48083) (w 0x32c4250441d89ca 0x318c4d5837b0cda 0x8c272880d0f8a 0xc8c1908a308987)) (q (w 0x133c52285cf1252 0x1acc3648553071a 0x26ac48988ff0c8e 0x298c3cf882f106e) (w 0x27fc2418a1510ce 0x644a984c3070e 0x10bc20e84e50c6a 0xfd402089671866))) (q (q (w 0x1baa00cc023063e 0x79c2eb85d50f3e 0x1e6447f89ff071a 0x28542d58a631356) (w 0xc9c19482b90906 0x30cc21784e50622 0x203a1c3c02312ce 0x3412241ccf5181e)) (q (w 0x219c359848313fe 0xe1c2728019055e 0x259c619842f083a 0x8c1fa831f0082) (w 0x196c0e18a908033 0x16dc20c80cf0552 0x1f2425088ff0bda 0x28543768a350d4a)))))) (q (q (q (q (q (w 0x1fc431a895306f6 0x209c2bf87911042 0xaa6011838d0aa6 0x8c27283110b91) (w 0x1db404387b2870f 0x26ac1c382a9083b 0x209441184e518c6 0xc7c00c88090fba)) (q (w 0x68200cc04107ea 0x244c22e40418426 0x13fc01187e1142a 0x641fa84e509fa) (w 0x1ec45a742a9863e 0xe1c0aa8b9c870f 0x55600c821507ea 0x154c2e743878552))) (q (q (w 0x1c4c0c1877288bb 0x2ba41e88a0a8907 0x641fa83350622 0x8c13488670c8e) (w 0xe1c15784ff0552 0x107200cc02307ea 0xc7c3ee880902aa 0x62437c40198032)) (q (w 0x8c4fe41558e76 0xaa660b87748313 0x55200ccce70031 0x171460e41558636) (w 0x211a18fc0191476 0x6821c3c9ab18c6 0xfd61728be701e2 0x76c172827f12e5)))) (q (q (q (w 0x5d60118174883b 0x1342246c0230919 0x8c26744c38046 0x133601184cc899f) (w 0x124a248c0230921 0x8c24744938046 0x134601184d2891f 0x249a204c0230811)) (q (w 0x8c4fd44d38046 0x16ae0118a468abb 0x219a2e4c0231495 0x8c33546318046) (w 0x19b601188728cd7 0x176234fc02310d5 0x8c37645d98046 0x1ac60118a148d4f))) (q (q (w 0x1bba35bc0231149 0x8c1dd46b98046 0xdc601183708777 0x142217dc02305f5) (w 0x8c56645098046 0xabe01182ae8d7b 0x1a92365c0231335 0x8c57e46a58046)) (q (w 0x1b8e01188768dc3 0x28d2372c023160d 0x8c64d46e98046 0x18f6011863c8ddb) (w 0x33b2377c0231939 0x8c11146f18046 0x1c2601189dc8447 0x2132314c0230c51))))) (q (q (q (q (w 0x8c287475f8046 0x49601181248a1f 0x2e5a310c0230c41 0x8c2fd47838046) (w 0x1e660118a488bf7 0x23523cec0231529 0x8c64847b38046 0x1f1e0118d3c8f73)) (q (w 0x34aa3edc0231a4d 0x8c0bf480b8046 0x206e0118a1282ff 0x21c240fc0231a41) (w 0x8c097482f8046 0x2126011888c825f 0x1342011c023114d 0x1a2c35b484b823a))) (q (q (w 0xc7e4e5831e909b 0x1ef242dc259055d 0x28f4248485f810e 0x330c041876090cf) (w 0x21ae12d82ae8107 0x1d9a436c087055d 0x161a437c7eb010e 0x21c640388090866)) (q (w 0x213e0ba884f1981 0x15ea439c3ab0999 0xaba43bc21518de 0x1940ae425784ae) (w 0xe1e27b838690f3 0x335c12f890f055d 0x3c449d487d8672 0x1ea607987a8911b)))) (q (q (q (w 0x3da44dc13918f9 0x46a452c005001a 0x1cc04a48439086 0x193c36d8a44914f) (w 0x22ae18c85d90c62 0x1c5e38b81830eed 0x2da418488ab0fcd 0x2541bb815902a6)) (q (w 0x1e8c40188330826 0x20d44d5838d09ca 0x22c60bb8c8f100a 0x5dc45886c50225) (w 0x26ac01f85130a2a 0x20143bb817d0eb2 0x44a362c8350e2e 0x4c40618309016a))) (q (q (w 0x121441d8ae90cc2 0x17a41be869b0a46 0x156c41c85530752 0xc8419185cf0aa2) (w 0x1f9c52283110666 0x1acc36486db0d5a 0x18c435c88ab0c9e 0x20a436288130bb2)) (q (w 0x1454289838d007e 0x5f43ac89ab09ee 0x20cc40288350eee 0x13940bb87a31006) (w 0x18c432346c58e2e 0x59408580949053 0xcd418883250eb2 0x5f43bb48b19052)))))))) (q (q (q (q (q (q (w 0x22c428e48c98eb2 0x2322458c6c502ee 0x147450688b100da 0x201441a81770d8a) (w 0x232647f86b09163 0x1764188864f0669 0x235e31886b291ab 0x5f43ac806517c1)) (q (w 0x20ea46dc1770eee 0x17c02e857b0e12 0x22c4603841711b6 0x236e40288350d8a) (w 0x1f9c475c3190f31 0x3ec626813903fe 0x1984075895d023a 0x23c608d81130166))) (q (q (w 0x45423c82bb0b7d 0x19840b280b30176 0x3244788033011a 0x7ac44a885e8cc3) (w 0x46c15d861b0656 0x57c0ae823d011a 0x8fc0b2423d8192 0x198411fc58b0482)) (q (w 0x1d6441d80c9047a 0x236c3bb817d0e12 0x10a460384271026 0x5dc45884170a2e) (w 0x8f640288350d8a 0x20e43f38c050d29 0x20ec0ff86a50f32 0x32411f866104b2)))) (q (q (q (w 0x109c3bb817d0eb2 0x105c28b8429180e 0x26f408e833302ee 0x8f412f8269055e) (w 0x90640288350d8a 0x1d62330ca2d19a1 0x28343bb817d19fa 0x97c0bb82410a3a)) (q (w 0x8f440288350d8a 0x574085809c8483 0x1a5628e8a0d00da 0x46c15d8bcb0c35) (w 0x5740af808d00d6 0x1a5428b8c070192 0x9043bb817d0eb2 0x8f412f8269055e))) (q (q (w 0x1b140bb8805106a 0x906318861c847b 0x1dda11ec23d0e2d 0x8f611e87390302) (w 0x1d7a30dc41307a1 0x8542ba461d84be 0x4ec05b8be48d2b 0x1ce61888ba48e2f)) (q (w 0xb7c0ec829d033d 0x76c2a7480585c6 0x217e2d889cc906b 0x1022458c4330311) (w 0x10cc26848db882e 0x24364fc84d091e3 0x2d22487c3e907a1 0x8ac17c4917992e))))) (q (q (q (q (w 0x1a743f7422b845a 0xbe655b84ce845b 0x133a48ccbcd055d 0x99c3ee44cf8866) (w 0x10cc249491b8fce 0x206c42787dc9243 0x213e36186a69037 0x35625580d5091d)) (q (w 0x143a091c4eb0245 0x83c42c492789d6 0x24d60c089f490b3 0x1ac249bc0e30a11) (w 0xed44ba436d86da 0x244c27484e709a2 0x1ac44ff836b06ca 0x1b821b2c3b10d46))) (q (q (w 0x15ba49dc52f0a52 0xd924a2c199033a 0x10cc351893b067e 0xec435886ab128a) (w 0x1344203849286cb 0x9a44c382ae880f 0xcc04d46a384be 0x25164ea86b89277)) (q (w 0x234a4a3c4ff1775 0x9da01cc03901d6 0x1ae2469c1b1036a 0x18c451b494d8d5a) (w 0x2f415349518afe 0xc8405085e2854f 0x28b419b82cb059e 0x1764137826d0c9e)))) (q (q (q (w 0xab42f149558a82 0x255e33786b68bc7 0x13424acc3b11289 0x25ae219895f8762) (w 0x25b63e487c50fa2 0x1db43ba896b0eed 0x38c65449718ed2 0x175a346c68d145a)) (q (w 0x255c24349739192 0x106c20c865a890f 0x25ee030841492eb 0x1ada335c5b10cd5) (w 0x25ca433c36910ce 0x16c437449738632 0x104c1cc8b2292ff 0x1de44fb49858822))) (q (q (w 0x134a4c4c2131116 0x1fc4455498d82fa 0x246c13388210f22 0x25a415f8bab0d8a) (w 0x323c5c38055019e 0xddc1b98113185e 0x26ac27b838d007e 0x251c506851d09ca)) (q (w 0x2ec41d586b5018e 0x99e213841306c6 0x2ffc01f83cb114d 0xacc05f42bf87d2) (w 0x2da416348a7822a 0x1a5413188a7020e 0x104c01483d5035a 0x98e1878c3c820f)))))) (q (q (q (q (q (w 0x98c16c8b8901f9 0x1332131c00d022a 0x1b141f78433109a 0xacc5c485a900aa) (w 0x18412e826305ce 0x309c04a8029020e 0xd8423984750d6a 0xafc2c589cb1662)) (q (w 0xeac27283e9130a 0x99c21384131762 0x98e51e86b6820f 0xa6c11e42bf891a) (w 0xafc2178433017e 0xa40858109035a 0xfb435a83ef012a 0x283402a8a1f0782))) (q (q (w 0x41c28e84a50972 0x104c1b18bb104ce 0x13ac3ab4107884e 0x99e4a6856e8213) (w 0x8545068bd30229 0x16b411e42c790a2 0x12e402a86770866 0xb1c281851d094a)) (q (w 0x24ac05c80ad0176 0x5041f7814318b2 0x104c1b18bb10756 0x2b621389d3023a) (w 0xef4163ca0d0a39 0x2a8c3b644cd89b2 0x8f4131892f0922 0x6b414980bb0b52)))) (q (q (q (w 0xa408782b50586 0x154036809502ca 0x129428984b9141a 0x13344e9841306c6) (w 0x140e06384271762 0x14740a98b851355 0x133405686b50a06 0x15045d88427020e)) (q (w 0x2b613a827304be 0x1b5c2a0817d0e85 0x24bc3a74107894a 0x28f42f98b17131a) (w 0x41c66d86b70bb2 0x42c0b28b5712fa 0x8bc11b81ab021e 0x338c04a83630052))) (q (q (w 0x154252825f0826 0x234c2e084b9084e 0x9da083c2af097a 0x41a087c1ab0352) (w 0x283459183bf07da 0x1ca083c0ad097e 0x2541bb82391356 0x1ce21380330826)) (q (w 0x1cec3a78a710e89 0x1f741f788ac86ef 0x8ec1178574897b 0xf544d5823519c6) (w 0x337a11dc51d07d2 0x30c04a811b0472 0x2b411d8bff007e 0xfa41ea807300c6))))) (q (q (q (w 0x1ce21381070a3a 0x12f41bb81210985 0x1764358864f1226 0x338c11b8c8512fa) (w 0x26ac1b084e5160a 0x254506803f0a3a 0x18402d83c1079a 0xeac056842700e6)) (q (w 0x272c11a8b8480e7 0xf2c506851d09ee 0x2ec42138073077a 0x2b641f82ae80e7) (w 0x1762083c7b3055d 0x7fc365423594b2 0xdde14482fa8477 0xf0665488f31539))) (w 0x1244249845b0875 0x12f6098815a87d3 0xba617482e70025 0x266c0370129))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1825612478804273427332050008104978),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,657604719695413264),(12,1094496220117393614),(16,10847144907794660253719),(17,409860003831472150),(28,6752269527285920596103),(29,65289410570967669760229511),(32,7158178969948368552070),(33,8966171583096624423118),(41,133606435250206),(42,1753174),(49,1058452574858985606),(52,1040438176349503622),(57,68916409543876023940227217),(62,9664323631),(63,14942159963120948469778),(65,117659959230487),(68,193138595101796551330933850118),(84,916177787583101432530488442964),(86,1058448728715903022),(96,10183021592041931055122),(104,981896331680506002),(106,1540278906819698713),(124,117659959230615),(125,1062978719307120844),(127,64986920965225922866233430),(131,11677433888),(132,1053928081825964123),(135,7158133933400661246086),(145,133596770164765),(146,2028404386284037918960722901221407),(148,202317321011248),(151,188030850195478),(159,1094503917369925832),(161,119859250954395),(162,1026937277300465858),(170,10470162465),(177,56221839824645732097507474),(181,1914089222441812010),(183,1058466873409659027),(184,15772377295),(186,1288047087694594070),(188,1089998115900416169),(189,6862913961276924706847),(191,846820508149126327687409426454),(194,119857236893723),(195,10470228001),(196,50583642456090),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(224,1040449175492681894),(225,1396172513025007638),(226,117570471175457090184601610),(229,1657384043480326221),(230,10847144907794660253702),(232,788223404620783751),(240,1040440377788973190),(241,1035937327380496551),(242,1035927981128999046),(244,129205167054897),(246,126455515504777),(256,936862534497353867),(258,163425616307353245215308726278),(259,133056410869967),(260,102816485187731),(262,96218878451851),(267,15772016779),(269,837765199746654346),(270,8633918497494601515146),(271,1053944579131490442),(272,1053944579064422538),(273,7181451306),(277,1414190210337841178),(278,14497112150),(282,30239925518358),(285,11476099122),(286,16241279009),(287,8744747595017273712788),(288,491568),(291,62871669612204502599942280),(295,601708682971479263127449272524),(297,96768768688167),(298,101716571013289),(299,96768433111086),(304,14905419600110645796898),(305,343),(306,102816485294234),(307,58830449360938),(309,8486344547104015343750),(316,11879694480),(317,133603750527158),(321,534854175943384603354314457224),(326,282280554095039643588122443794),(327,11289920815357093109778),(329,828762948898070675),(338,837769598330101906),(339,1089987120515678387),(340,1053962164874338334),(343,1425454),(344,130870500135855655234215956),(348,16308928690),(351,48384350765126),(355,68916889222287180860489881),(361,12416606375),(362,13960339651),(368,491552),(372,8043613682685285965914),(377,481935743771074619),(380,1670886045396910106),(381,32438948806682),(384,851283145722814619),(397,85771570913311),(399,569521334997426736627015286978),(406,963870386016690230),(407,15638077608),(422,1031424380426772503),(424,129207382007947),(434,4243233072146943696927),(438,63779392602162),(439,12027736546106405347334),(440,827042477460455760500823244872),(443,517946396431958042),(451,73148535509389344387907741),(452,1035941177416278150),(453,1035945575462789254),(455,12765561280206010277919),(458,15503581350),(463,118211527385238),(465,53198934889711963091337350),(466,1094502817254269129),(470,136128068501605072126751667825461470355474),(474,12765628834200420605963),(475,8634058125025498710151),(476,1090000317138518223),(477,827043686533867342118183862342),(480,517946396431876118),(483,972895731106570441),(488,981897982156300426),(489,1053955576194228362),(490,1053962173263995018),(491,1053962173398212746),(500,846853145309220564801958363154),(501,15772262570),(503,119857237147681),(504,8412701705241391390923),(506,532372856547274895651708911754),(507,8154397742013869195409),(508,1094502817254269082),(512,70730646931628243549544618),(513,202317119479825),(515,856757873700759480692629520406),(516,1504246261309063238),(517,85772107784223),(519,14020579458185006104635),(526,571983612963129055019895357466),(539,1630361895557636173),(540,12470512451469814947858),(541,12470512453668838203410),(552,981902380739747986),(553,1089988771796639890),(554,1089990970819895442),(555,1089990970954113170),(558,1693555776943530032),(562,67133518563449852033142546417290903586),(565,16309199026),(567,15772328138),(568,16443449524),(574,3959816224),(577,126453501706273),(578,1630361895557619791),(579,3948067152569081397327),(580,8929210537655454359691),(581,113259361976353),(582,1540279456911474758),(583,1540279456911474710),(584,1540279456911376406),(585,1540278906820018198),(606,56826413324833400558870668),(609,1558296054712582170),(611,3948017612972844769340),(613,1094494570581213330),(614,7674750846158937096327),(615,12765664863547799822362),(616,1558295504352788506),(617,3221487645),(619,133055739748507),(632,247616118703174372530829410332),(636,8412710713539151020189),(640,8412683683695116361863),(642,12765628834750780792858),(643,127008962429102),(644,17594266632214),(645,65289927079803932852248712),(646,972895730502393991),(647,126039482614136231619428378),(648,21475328047),(652,202317388120111),(656,194620672491619),(657,194621209362531),(658,194621209395299),(670,1044962121572802695),(672,393248),(673,13208332681418425950255),(682,134156727574711),(683,385056),(686,942168),(687,15638249672),(688,15638249640),(689,128108541313191),(690,15638003880),(705,14698537165),(706,1693555791506505776),(707,12766074726298262585422),(708,102258473967645),(709,15906472108),(718,13651113095330339184727),(719,16616688722534411402086030355577626634),(720,1089991520709894349),(725,3691397142),(733,127005875363883),(734,16443654356),(735,16443654324),(736,16443408564),(738,69521389057112788866498754),(740,47832447205401),(743,1693555777010638896),(748,432),(749,14351864145614343323654),(750,1035945575932575878),(751,14499438098204019736582),(752,14315123789751604543522),(753,2312442301262406305528384630046738),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,8486322008206566809616),(758,3449143),(759,73450656103665879947215002),(760,3514655),(761,3547451),(762,8412692693643553161369),(763,7969961829223347151000),(765,401447),(767,3383583),(769,4243215057748501389391),(770,3547423),(771,14499591230488700059682),(772,7674750854956036858001),(773,111829881547431942942285874),(774,222109000056931),(775,3187015),(776,16309330098),(777,3186983),(779,247605539200129040543652315146),(780,127006009647273),(781,8043717277023668322442),(782,11878760480),(783,2213825487468602114080),(784,517972787932512298),(785,103916131229862),(786,3547439),(787,3186995),(788,3959808032),(789,282270278373146871828672757766),(790,14647165200672710262850),(791,3383607),(792,413),(793,8523368657782637453447),(794,73449401725068867697614982),(796,117112015798416),(797,133603213631654),(798,32989308665882),(799,1089990421198299282),(800,247607957051781782249547227154),(801,118211393142934),(802,80273610948675),(807,3547457),(808,1094478076094898315),(809,1053958323832209555),(810,14942313105852063088706),(811,80273610948709),(812,80273610948638),(813,15052993570294320398402),(814,1035908187906162790),(815,1842027226665984034),(816,1950106471098531871),(818,8929215044004330725581),(819,15772238025),(821,517963990430081053),(822,950360),(823,3514703),(826,196819494387782),(828,3449175),(829,23019192408),(832,133605361115283),(833,127008022847623),(834,109962371203209),(835,6752183951195412414550),(836,7600900817820719300686),(837,3514715),(838,12802558348944292110367),(839,127558852468911),(840,702641815480746012),(841,1053922586415644778),(842,129758144192687),(843,125903880405126),(846,14497276099),(847,950376),(848,3449191),(849,15772114993),(850,7181500496),(851,420),(852,114363102060679),(853,3416427),(854,3481963),(855,65288746582760457151651976),(856,416),(858,8412589094907057373352),(859,428),(860,424),(861,1396163716932059167),(862,1504253408134668358),(863,203417369329714),(864,468422193693638681),(865,3449203),(867,10551929453568162258970),(870,8117553796213143863435),(871,8523422702080295076047),(873,517963990832963654),(875,396364600662482975),(876,14942313108601580388418),(878,68916926133791926685073602),(879,116560246309013),(880,63779392733266),(881,7785472088),(882,10551785325185745502233),(883,972895727415115923),(884,7785513052),(885,4317029045194266574882),(886,7718273084),(887,8965919311140156309530),(888,58829174079505),(889,133051376902172),(894,599233709255209296722970951818),(895,134706080940236),(900,7181303856),(907,70730241049204429214081162),(911,684627416971264024),(924,208922041884779),(927,25234710632),(942,114363101438023),(943,4026925088),(956,116009685147786),(957,69823509818040105039192202),(959,819735405792378934),(961,26391433527334),(963,202317321011280),(964,127007486197895),(965,927821796849270862),(966,6973711533059362496566),(967,963869287847886934),(969,981864992377716826),(971,544750745893543643508466991252),(972,32989308600346),(974,409860004838113311),(976,13825851536),(978,1035943925054292115),(980,972895730905047175),(982,58639839069354977142194310),(983,7453326878971850571822),(984,846779546028187787),(985,4026916896),(986,118210788794518),(987,4021863132213474132002),(988,517946946456313882),(989,8966090515553747280019),(995,16242229336),(1005,843864),(1026,58639802162356030840946826),(1029,7785504860),(1036,102816082665617),(1037,86446239720617418101612566),(1039,708167595791243854139286085654),(1044,321),(1047,852056),(1050,127006882062511),(1052,133056342933609),(1054,1094495120471548102),(1055,1058448728716075162),(1056,196819561537571),(1057,4624936622303477235056755025805448),(1058,13893189833),(1059,8929264583050610270409),(1060,6912868400),(1061,1558330689328922698),(1062,347),(1063,371),(1065,29059588128),(1066,842272098311438490),(1067,3449209),(1068,129204361732241),(1069,11812552750),(1070,8412692696941886718105),(1071,206715904253977),(1072,842270998598467723),(1073,206715971493976),(1074,8486484160886587252763),(1075,463919145969901590),(1076,1053955569616281631),(1077,11812519982),(1078,11677589535),(1079,13826023471),(1080,104580127140965141401460814),(1081,1558357077675171922),(1082,3481959),(1083,8670951602728899829916),(1084,66496823744058005491163275),(1085,1058466873409683663),(1086,1441278886632980512),(1087,127008895467718),(1088,1094495670428688586),(1089,118211795427475),(1090,1026940026280861894),(1091,113813212455110),(1092,113261911916591),(1093,1094477526137757862),(1094,972895731307700371),(1095,1094475876802961555),(1096,133604757135507),(1097,15839617067),(1098,129205167055014),(1099,1058448729051619463),(1100,11142297321521979711530),(1101,68916852234211894783967389),(1102,1396146124410445865),(1103,13893156945),(1104,1094478076094898346),(1105,21475221536),(1106,117657945956491),(1108,13960339527),(1109,3689763185494476677154),(1111,1058439924568932382),(1112,517964540790104090),(1113,120410416398475),(1114,526977238139502632),(1115,1044962120431952007),(1116,8965991420966902775942),(1117,13893157009),(1118,21475319856),(1119,100616656593031),(1120,208914457518133),(1121,202317387653161),(1122,73450656225275166661820566),(1123,100617059377297),(1124,381),(1125,2629947),(1126,247613398288011824690650169360),(1127,963850593868234838),(1128,941344690761965702),(1129,12148154542),(1130,1548336),(1131,369),(1132,707150362641645626),(1133,1504317179809054790),(1134,3416379),(1135,32946327961798488759795746),(1136,837749804301860922),(1137,8412710713539755106498),(1138,127008023109782),(1139,1026919682631098536),(1140,3481903),(1141,3959767066),(1142,107214867234971),(1143,14765744323),(1144,12765664862997775466522),(1146,777500098112323837167787278395),(1147,1058474017013694603),(1148,129204428857483),(1149,129206576603275),(1150,1040432131183337622),(1151,3416445),(1152,14315123807345938333762),(1153,103366643826827),(1154,68916852360328080130695362),(1155,129208119345182),(1156,14430003350),(1157,1062978718233223343),(1158,1292583126337929242),(1159,995415378242396298),(1160,15637799081),(1161,3416411),(1162,127008023118031),(1163,8634058125577939419307),(1164,12416524334),(1166,8634067138824709456011),(1167,990912328639307915),(1168,12618090910408099020822),(1169,127005875364010),(1170,8486484121853924925523),(1171,126039482614135679782985754),(1172,122407096840658888262115334),(1174,196819494158374),(1175,12618090910408166268998),(1176,1053905541636317214),(1177,1089999759597133854),(1178,1288077324264357913),(1179,391843406298734618),(1180,102816149790859),(1181,7674638256168789745799),(1182,2028466291749516060052333485178886),(1183,842274297670213779),(1184,3481969),(1185,129206509232267),(1186,59380809154602),(1187,7563885732483294199953),(1188,127007553347719),(1189,11585037195888474431514),(1191,6494024117452704669832),(1192,7785504828),(1193,133603213631623),(1194,34458075469070690897117216),(1195,335),(1196,486447589735653418),(1197,118211460325511),(1198,12416630957),(1199,12765628834200420999194),(1200,8486484158686758821927),(1201,69521315270132644193656966),(1202,3039543),(1203,16309264597),(1204,102816753819802),(1205,104576326629737570555781146),(1206,7018293144695921571928420030791706),(1207,102816149790893),(1208,856727655831627959765636988954),(1209,7248511035),(1210,15052993570294656000066),(1211,2028404386284037923462673126735878),(1212,3416435),(1213,113812742430859),(1215,7718404188),(1216,15771852939),(1217,129207314800838),(1219,129205167063215),(1220,73449143452635238231269527),(1221,13651108582383788974135),(1222,3221479453),(1224,15369650290),(1225,102816082665626),(1226,11745444009),(1227,11585073225236054728730),(1230,14698438810),(1231,1058466323049865370),(1232,25234841688),(1233,208914390679612),(1234,73148646126798443791212718),(1235,13893157025),(1236,127007553347785),(1237,1026942224498704541),(1238,118211393167510),(1240,202317320814640),(1242,8412710713540292042946),(1243,129207314825421),(1244,118211594215559),(1246,96768768565387),(1247,99517681959056),(1248,118211795796118),(1249,1026940026482163906),(1250,968389382498336903),(1253,1026942225773822146),(1257,114363102093451),(1259,1040450275608510671),(1260,1695939),(1261,8486326530506415587462),(1263,1094477526070509718),(1264,1094477526070542490),(1266,819754099772031030),(1267,1094495120471548054),(1268,102265050865722),(1269,133605361361050),(1271,118211594494102),(1272,11409686577),(1275,133604757168311),(1279,481935743771099215),(1280,70730278001252019864174786),(1281,21475098653),(1282,199018786078794),(1283,109412682498185),(1285,15772393674),(1286,1026940025743884441),(1287,2150183021712667094620374800023562),(1288,134702725243050),(1291,133602945155222),(1292,900821639964467334),(1293,100060860170257),(1297,21475270688),(1298,134156727762995),(1299,102815746965565),(1300,8966176086144348250251),(1301,1035925232752582790),(1302,3547447),(1308,1044962121505947848),(1309,69521204589670402503540930),(1310,3514711),(1311,16309231829),(1312,73450914385104509913620614),(1313,109415461453000495118254187),(1314,940931147612221364751787589666),(1318,118761685926023),(1319,990910679237206161),(1320,8670996651920655450306),(1321,1044962119358202024),(1323,7158165463545855164550),(1325,109413756493959),(1326,133605965332690),(1327,120410483581133),(1328,8486331036855090659496),(1330,8929061901822569136274),(1332,990912328303599755),(1333,116010826260627),(1334,15772254410),(1335,896316943107408007),(1337,113262180384815),(1339,6862837339606898417691),(1340,927843781712404511),(1341,127007486042247),(1342,202317119479885),(1343,1094477526070632602),(1344,927841588460568607),(1345,73752592536779443454320793),(1347,990912328505090187),(1348,1558295504352436253),(1351,103366643630131),(1352,1842027227269890082),(1353,12507189738243388162054),(1355,12765628834200219279389),(1357,15503925446),(1358,21475319840),(1359,1058449279075868826),(1360,1099011914372661460),(1361,8043744286519219970071),(1362,15571148995),(1365,127000640020519),(1366,981904030141407378),(1367,1896149040765526054),(1368,103366642786331),(1370,7674768860558251925640),(1373,544757697290793403921059741836),(1376,25233883177),(1377,65289853522512868277403784),(1378,8929206035155875692742),(1379,824258249557745814),(1380,1040450275608436886),(1381,972895730301067417),(1384,1058466873409249419),(1386,208914927673436),(1387,15503794342),(1388,16443408573),(1390,1040450275608019079),(1391,8929066404872709161106),(1394,1396214296614461471),(1395,119857237680263),(1396,1058449279075721355),(1397,990912328638898323),(1398,1090000317138518221),(1399,129758144192685),(1400,21475319849),(1401,810742502202146832),(1402,1711574588062597180),(1404,8929070911221921120426),(1405,1053962173465305226),(1407,842273746773524627),(1408,968376736504135827),(1409,65288746528717261354746001),(1412,119859250946183),(1413,1094478076094898330),(1415,8523368657784717983882),(1416,8412701696994047139994),(1417,129207314809039),(1420,1058456975590146186),(1421,13893156939),(1422,8929206035155875651785),(1423,1040445877025063113),(1424,208914927550524),(1426,127006881923177),(1427,1094493471136735379),(1428,1035927981598785670),(1429,1094493471136465043),(1431,86441553801713007995387935),(1432,1026942225236975816),(1433,1094495670428213395),(1434,1044962121035997319),(1435,1089990971155439762),(1438,8744783628215627874498),(1440,114363102470279),(1441,12618090910408166268950),(1443,120960977551507),(1445,127558852403369),(1446,1053962173465280650),(1447,8670951612624504479882),(1448,1094478076094660755),(1449,7674741838960152158348),(1450,118211392749703),(1452,544755278406032920444406988938),(1453,65894353330339971014918343),(1454,15503769639),(1455,6863008500583537827867),(1458,7969961822627082592394),(1459,233653402353738),(1460,873796744135131270),(1461,8412701699742960730266),(1462,1094490170655686802),(1466,133605361377458),(1467,133605361377461),(1468,8966104026351219949714),(1469,8929066404873044705419),(1470,11745443889),(1471,8633913996643820191879),(1472,1040432681274695830),(1474,7674750846159474008204),(1475,873794544776331398),(1477,1040450824424702118),(1478,127008023109798),(1480,8523364149785366216838),(1484,1396179110363324454),(1486,129205167014042),(1487,25233875048),(1488,203421664567378),(1489,127004734316679),(1492,1089992620221554834),(1493,1099011909875818634),(1494,1040450824827379878),(1495,1035947225669755014),(1496,13893189777),(1498,13825605679),(1502,12617969311018801094687),(1504,66498484158208914712928410),(1506,98967590600734),(1507,824256600088977543),(1508,16308969650),(1511,986399381686542483),(1512,1040449175492542611),(1514,15503646895),(1515,995415378779332754),(1516,837765749569536138),(1517,100617126535303),(1518,833266548525547670),(1519,224308023312483),(1520,66498779112442267255906444),(1521,12322906976431257542726),(1522,8634062630277010899082),(1523,968374537145409671),(1526,133054732345422),(1527,133050571595792),(1528,8486321992267675230262),(1529,53199082463666751790989448),(1530,96768768680071),(1531,127005338452103),(1532,6899893028269067485214),(1533,129206173786287),(1534,1058448728514551943),(1535,121510666248348),(1536,15704367134),(1537,7969961829223346929810),(1538,127005405601927),(1539,1026937277300359313),(1540,96768768532615),(1541,15839617163),(1542,202317388111920),(1543,202317388111919),(1548,14020579417504619397136),(1549,990912328639144093),(1551,15638143144),(1553,1630361895557357615),(1554,15503925449),(1555,918845935957803149),(1557,1040441477300601000),(1558,8671010156120789852331),(1559,65288783476248604570755208),(1561,16309190866),(1562,102265051635847),(1564,13208386729564038815782),(1565,8670996655768946098330),(1568,599232500292500697545736077446),(1569,70730646931632093517660294),(1570,515045625596097268704669745178),(1571,15503524006),(1572,1062978717159375020),(1573,1094495120404078731),(1574,15771992234),(1575,128658296356969),(1577,1058472370632253579),(1579,13355924648408021327914),(1581,103366643605651),(1582,968375087236792473),(1583,133603213648055),(1584,133603213631657),(1585,8412710712440646025373),(1586,16242221173),(1587,1089970077414260853),(1588,8412557571359201657000),(1589,1026919682631073959),(1590,8412526040113757872262),(1592,25233883239),(1593,134156727836887),(1594,1094495120471548039),(1595,990912328102273181),(1596,208914390679581),(1597,1098993769745629214),(1603,936862535504175239),(1604,1878064824006230066),(1605,15772033194),(1609,968375087236792467),(1610,1040432681274720431),(1615,1035941169831927838),(1616,8670762444389066588190),(1617,133606165790750),(1618,127001244287006),(1619,7626473246008580983934069625913378),(1620,1396179110363324438),(1622,1040449175492280359),(1623,1053941280395296874),(1625,927840490828922958),(1626,8486430115490425069607),(1627,981870484633411611),(1628,8486322025807343886470),(1629,963853886832238615),(1630,85768014356507),(1635,101717040857265),(1636,1035926881885814886),(1637,6752197464743073595422),(1638,8966144560948835467414),(1639,1067478468093370536),(1640,1396163716931960863),(1641,65289927305004256930644102),(1642,851283145185796126),(1643,175925887361056),(1644,68915671629080378624622727),(1648,837769598330101899),(1649,7674629255567074533516),(1650,126454038577185),(1651,1990851),(1653,118761685672083),(1655,1067467472507240593),(1657,117657408553007),(1658,128656685768782),(1659,65289853400915678606860424),(1660,15772115119),(1661,810742502202245148),(1663,7969817691493806317718),(1665,1026919682966642856),(1667,126450682945583),(1668,128656685744175),(1669,1693482118187745386),(1670,1693479916211699770),(1671,968376736571383955),(1672,125903745441823),(1674,111224274817874524841050146),(1675,1035941170838364191),(1676,16309231826),(1678,128106997792936),(1681,1040450275608486038),(1684,65289927187904618030137497),(1686,71032509456151275084267654),(1688,130307832676497),(1689,8486466158036507517062),(1690,684626314170916880),(1691,130307900022954),(1692,7158178974346951868550),(1693,127005875364008),(1695,58639839069352228094664838),(1696,8412557572458780418214),(1698,166029410254886),(1701,69521167570066619963170950),(1704,8965959893568273334406),(1707,824257149844930711),(1708,58639839069354975732777094),(1709,842258351797813276),(1710,1099011914171326642),(1711,1094481371877949574),(1712,7416487435122425118868),(1713,16308723859),(1714,109412029908202684592807978),(1715,118211594076249),(1717,927825091356794911),(1718,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e12f826910d5 0x201a2b7c4150fd5 0x204c408880f0c16 0x9a44d8460b9012) (w 0x1b1660085928cef 0x309a365c3691241 0x23244d1480787da 0x24cc64486b090a3)) (q (w 0x2e72453c7770ee6 0x19c1d148ad9302 0x11b422943a3800a 0x20343f5836091e7) (w 0x239a48dc42b084e 0x1242490c1eb12d2 0x2e40d0492b81ae 0x1744918d32929b))) (q (q (w 0x221e443841492fb 0x33ca4c2c35507a9 0x158a4c7c0791a6a 0xb44ef45458a8a) (w 0x9a41204563805e 0x266e43a86b89333 0x26be14f81b50571 0x32cc1618d3f1421)) (q (w 0xb7c3f58953135e 0x15540eb829f18be 0xce45be82ae935f 0x5d42ff864719ae) (w 0x1a243a5876902fa 0x33c14f830f023a 0x5dc4a7848a9363 0x26ce6b58768929f)))) (q (q (q (w 0x187c4a7878b111e 0xabc0f68a2b04d2 0xc444d881ff1312 0x317c16f81bd12a6) (w 0x1e2a0f6c9af053e 0xb7c0f6890318b6 0x18ec4a9829f18be 0x187e3848ca283db)) (q (w 0x97c4de8269055d 0x253e323888f8672 0xc6c4f8861f0715 0x105c0c3842718ba) (w 0x223c49386488637 0x17fc0ba8d5b0eda 0xc4414f831b129e 0x4d402e811d0ca2))) (q (q (w 0x105402f8845027a 0x33c14f820100be 0x27da100c63b05ae 0xc6e20a85dd0932) (w 0x169c53f853518d9 0x8c4030831b03ae 0xa7c31d820113c2 0x184449042018ca2)) (q (w 0xc6e14f89e10462 0x80430fcc5f05bd 0xa7c30f4201853e 0x6841a589f68c3f) (w 0x19264508c5b0c77 0x27dc62f87791115 0x254c0f682010c3e 0xb9418d8b0a83db))))) (q (q (q (q (w 0x2802100c29f05be 0xc6e6038427087a 0x333a30fc6510c91 0x345d546498a66) (w 0x223e0758cca9117 0xa4a450c4291235 0x1c6a5429385ce 0x249e00389629237)) (q (w 0x2d924a3c191128d 0x247c48e494f8d3a 0x1b3648f86cc923b 0x1c5a280c3550a01) (w 0x64c0394717801a 0xe8e0d783a280e7 0x171248fc69d1475 0x6ec35a45c586ae))) (q (q (w 0x1ad60cc8a0e8377 0xc7a4b1c3031aad 0xd64280431f8d3a 0x14061a985c486b3) (w 0x2e722e2c00512f9 0xd8c249497d842a 0x7f601281fc9313 0x21821bec37d116d)) (q (w 0x7d468e4861827a 0x22de1c188b7180a 0x253a4d7c5fb19a1 0x2e341bf80050d9e) (w 0x2cf420846cf9722 0xeac46d4845908a 0x13442cd8c5691b7 0x26c62d7866c8b37)))) (q (q (q (w 0x1dac3b98c9f1259 0x271e21986be9377 0x3ea1cdc39b0a89 0x57c0c345458b16) (w 0x15c0b249c982ee 0x57a0a1c1470286 0x4b43ec47978f2e 0x257a4e6c7691012)) (q (w 0x338410d495f825a 0x113415185ac8437 0x27461388540939f 0x1be24eacc710ee5) (w 0x217428549dd84e2 0x278e18c89e890bb 0x12320a1c14302bd 0x2ea427149e986d2))) (q (q (w 0x19242bd44e389c2 0x243c2b946498ae6 0x1dca487c51d1816 0x123a4f6c7cf01c6) (w 0x2da42d649f3885e 0x112452683cf093a 0x89435a49f59102 0x89617b82f500a2)) (q (w 0x1ad613982751789 0x2bc17e82550221 0x210c0af4255816a 0x96c09880c303d6) (w 0x26c3b3877117f2 0x6bc5f986b5007a 0x1ad45fc800d007a 0x16bc2d88c7a9087)))))) (q (q (q (q (q (w 0x283408980b712a2 0x30c41f89470eea 0xc4419882550262 0xf40d787670ee2) (w 0x5dc42186b517f2 0x25fc27289c884ab 0x18d41848777015e 0x1d9c60081870262)) (q (w 0x9545fc80af800e 0x962198c6b5130e 0x30042b548438d6a 0x210c0ff89cf1266) (w 0x1aac35a877517f2 0x33540e987730d62 0x17b41678083064e 0x6f40e787610d4e))) (q (q (w 0x335419386b5130e 0xf961f284f09087 0xc9c35a884304b5 0x6c41984843830e) (w 0xb3c08087da8663 0x96c0de81d90ec2 0x2bc32c86a70bda 0x210c3d887730e36)) (q (w 0x24e405786589393 0x272642189c9180a 0x56a057c843015d 0x84c0328305056e) (w 0x1f6c3b942b7826a 0x16ac04181010d06 0x1c6c13f82910ec2 0x272435a82b70cb2)))) (q (q (q (w 0x40605781771086 0x24cc2a885490ee5 0x1aac4a0856b0b26 0xc163ba86b10d72) (w 0x1c243b4841712b5 0x4e43b684cb12b2 0x94460083050bde 0x1964080830703fe)) (q (w 0x97c35a80af056e 0x1dc40bb87751392 0x1762057c8430662 0x6f41658101945a) (w 0xa4444a876104a3 0x261c35a830704fe 0xbbc12280af115e 0x2f12057c1871086))) (q (q (w 0x10bc63d42b79032 0xc1627584c70dda 0x139427083ab1289 0xc0418781ff10a2) (w 0x1dd460083050eda 0x91465087690622 0x201c04c430585de 0xc142138bb10663)) (q (w 0xadc0da82b50586 0xcc215bc1770e76 0xc162138bb11032 0x201c037806707a5) (w 0x10a449c83d280cf 0x261c18280670132 0x1be2d8895080cf 0x1dd44e580430eee))))) (q (q (q (q (w 0x1d9c3b88c070856 0x131e27588508663 0x1dd419283310eda 0xc942634331930e) (w 0x131e4c3876d0eea 0x131c5e789390cb1 0xadc03383311276 0x5dc05783050e76)) (q (w 0x2bc0d8825480cf 0x1ddc14c85a684ab 0x23242e985af0b62 0x313215bc3251802) (w 0xbbc12282b7115e 0x1cec03386b504e6 0x322c4c3406784aa 0xade1778245115e))) (q (q (w 0x17b408880cf0599 0x1d8432c86a70066 0x9fc14882970566 0x2ec2182c0c702ee) (w 0x1da4198c56d0756 0x1dd435889590d56 0x4e43b682b71802 0xc14183830903fe)) (q (w 0x19c12a8cd50f62 0x34c412140af815e 0x1ad45e2820b00d6 0x335415b8177015e) (w 0x12f2057c06704aa 0x232463c42438186 0x1d9c4d5873b09ca 0xc9437642558ee2)))) (q (q (q (w 0x26ac39d84e5056f 0x1ddc182c7710ece 0x12f43b8813e897b 0x4fc12a8774827f) (w 0x9562128412827f 0x19d225ec84d0a09 0x44a263c3690a3e 0x1d1215ec119057a)) (q (w 0x32dc3ee8121197a 0x1dde10188108d6b 0x1e623d8c17d0e91 0x60c38048078406) (w 0x21360c1870c9087 0x1d52428cb5f0f91 0xdac1f446e38dc6 0x22be134859487d3))) (q (q (w 0x209c40a84c71049 0x22c4558836c902b 0x25413c48c98866 0x12ac38d49338472) (w 0xf6c1f185689277 0x186630c8c4687b7 0x12d621f84b50939 0xde4612894f15ad)) (q (w 0x11ac51f8cd2928b 0x1f421a9c43f06a6 0x31a417249c997e2 0x210e421876093f3) (w 0x173c31a855106f9 0x1c0c52283110666 0x191c35986c90db6 0x1c3c38386311156))))))) (q (q (q (q (q (q (w 0xe340c186fb0e0a 0x1c4438389ab09ca 0xccc2e7437d8306 0x1acc36486db148a) (w 0x27ee2a986310c8e 0xabc5da81451351 0xe344fd871306fa 0x1c4438286fb1356)) (q (w 0x13940c187070e1e 0x14721bec15509fa 0xe3a383c4bf084a 0xd821c7c4330d1a) (w 0x2baa346ca3f184a 0x582222c44509f2 0x19406589fb8582 0x13e443d40cb801a))) (q (q (w 0xd5c61d8443186a 0x21ee09684d089f3 0x7b24fec8d70b2d 0x5542a04a0187fa) (w 0x35044b48a098272 0xb6a507c25b04be 0x138c20a8303005a 0x76412e83fd03da)) (q (w 0x1884672854085b7 0x1aa420b8597189e 0x18c43598cd901d6 0x97c12e820b03fe) (w 0x76444b8a7b04b6 0x284611e85408c43 0x283c16d83ab0c42 0x7b40ec825b04be)))) (q (q (q (w 0x60c2a042db87fa 0x96c12f87110ee2 0x2d6216dc2db03b2 0x55427b84df11e6) (w 0x138c1de854102ee 0x9a41fe81ed1412 0x44a16dc2db055e 0x18fc26f44e388ce)) (q (w 0x4e4310c4f70a3a 0x18fe1fe81ed02ee 0x61c2d08033048d 0xff40f681770c7e) (w 0x1d5216dc2db084e 0x2f6c15745a1864a 0x1504327825f1146 0x1c00282db0bb2))) (q (q (w 0x105c13489fc85b7 0x29ec0fc85608c7f 0x20cc2ce88168ac3 0x14a629785291042) (w 0x157a2cec9c70e19 0x158452d84130742 0x2124416455f94f6 0x15f4457456194a2)) (q (w 0xd7c6348aef0e23 0x105c00584250ac2 0x1acc15782690826 0xf5444b8a610c62) (w 0x296c20a82db110e 0x33622b0ca7b000a 0x6bc0d981d503fa 0x225c2af82790ac2))))) (q (q (q (q (w 0x105416d888707aa 0x29ba0eac00514b6 0x225c6a08b4d0522 0x1db20fec00503b2) (w 0x16c44ea4279909a 0x60c22e87128abf 0x1b2411e83350abe 0x18c42a0864f0d66)) (q (w 0x9f22b0c2690bb2 0x7f412d820b0366 0xaba0fec1d904ba 0x7b40ea81fd0ac2) (w 0x75653d82db07fa 0xd9c1f185b31199 0x9a44248c0f10c6 0xf8c46641fd925e))) (q (q (w 0x129c1348849181e 0x158639687270952 0x7f22d9c4ab0fb5 0x16cc39787270ac2) (w 0x155c02a823d19ca 0x1acc36489790a52 0x1adc31886b1147a 0xff415781d50116)) (q (w 0x9da045c2db1402 0x26c03989330366 0x22c01984270326 0x752045c1d50016) (w 0x22e0458949084e 0x245c354835d13f1 0x231c44a825d084e 0x75416d881903b2)))) (q (q (q (w 0x1acc388408b8116 0x7f62ab82ae83ab 0x138a16dc31905ed 0x145bf44e388da) (w 0x16ce07989c48ac3 0x802388c85304b5 0x27dc26580bb016e 0x14135472d853e)) (q (w 0x205e0f184a084d7 0x1cec27582b70e75 0x1dc40be8752856f 0x1a2c043858690a7) (w 0x3c10682af0d6e 0x8f401482b70d0e 0x10f425a84e307de 0x10ac21483611106))) (q (q (w 0x1ed4484847b084e 0x127421781551606 0x5dc0778d2905ce 0xade42981870972) (w 0x2f442a86b50311 0x11a427284d708aa 0x127469482e7085e 0x3bc48489cb07de)) (q (w 0x12e415b88530a3a 0x6226bc177030e 0x272c59884d70822 0x1274484851d10a6) (w 0x61c25c82b701de 0x249c14144d782ee 0xdcc1ce8bff06f2 0x147424e846909ae)))))) (q (q (q (q (q (w 0xadc07787b50972 0x91a26bc18702ee 0x12fc01f8283001a 0x61c0bb835506ae) (w 0x1ad417c424782aa 0xbe613f829d0d7e 0xbe405f811d1161 0x11d4448823d0866)) (q (w 0xfbc272805508d2 0x5dc00a851d1396 0x1b7426b824710a6 0x5412381770a3a) (w 0xfdc506424790a6 0x39c2138177048e 0x61c0aa801500e6 0x1b4c1f742f990a6))) (q (q (w 0xfde02a823d0cca 0xd8c1fb82a1142d 0x283445d818701ce 0x39c12382f9094a) (w 0x135c4298187002a 0x1a42123c155084e 0x1cc04d42f982fa 0xfde213800b0066)) (q (w 0x1cc04c805b0821 0x91c1fb82f90022 0x5540c38177084e 0x2f1c17c424790a6) (w 0xae423ac293052a 0x2f640dd4587830e 0xa7c17c88bf03b2 0x61c23a85870542)))) (q (q (q (w 0x266c496447590a6 0xb743aa81bd06d2 0x3c1738295192a 0x214c23a820d118e) (w 0x135c02a8155030e 0x1d5216ec2470e96 0x215c3798bd518e2 0x1d5216ec2dd0d4e)) (q (w 0x171c63885510a92 0x1612173c6a710ae 0x170c53e865b0cbe 0x16a42178bbd0952) (w 0xb9c2d785b90b6e 0x215c33c82cf037a 0x1764353864f145a 0x38c3a3873d0ea2))) (q (q (w 0x1ae44a086bb04fe 0x21b2173c5d9145a 0xb9e173874305ba 0x11a42d4827f0b55) (w 0xc44376447388e6 0xe3e1c787451192 0x1d5c1c783b907dd 0x11ec11e86f31016)) (q (w 0x1cec123874309ca 0x18244e5438f8e96 0x1d4c3a48073084e 0x28341de8b4688eb) (w 0x11d4543851d0d22 0x1d4c1fb84270e92 0x2ec41f68098877b 0x1d240398427141a))))) (q (q (q (q (w 0x1b721f6c7530e96 0xfb428e8bff08e6 0x5542138177077a 0x38c3a4840b0ea6) (w 0x1d2c39d82470e86 0xe3c1f6851c877b 0x5542058427077a 0xe3e3a5873b02ee)) (q (w 0x278c157825f12dd 0xef619b88a30676 0x1d5a111c51f0445 0x98c24943ed8e12) (w 0x97c134885a8817 0xb8223ac70908e7 0x222c59544d793c6 0xb3c06f89768b0b))) (q (q (w 0x1d1439d81bd0596 0x9b4157893904b6 0xcd412f826904de 0x1d0c2ec864f145a) (w 0x37e02487470ea2 0x15fc2c883ff0ad9 0x1d5c2a9892d03fe 0x76c47c875508e6)) (q (w 0x1acc12f825b037a 0x21d435886ab0c62 0x176432783350d72 0x266415740df81be) (w 0x6c44df40df81be 0x15dc31881d487ff 0x1d5c10c830b00be 0x37c18889e30e12)))) (q (q (q (w 0x156c2e741d584d2 0x157422d89751522 0xdb431886b30d92 0x1d4432887590de6) (w 0x9fc13487470e7a 0xc440ea89e31206 0x167c39d41d581be 0x16ac2ec8a2d113a)) (q (w 0x1243a3873d0ea2 0x7543a1890304fe 0xc444f183230642 0x94412e41d581be) (w 0x278c109890304fe 0x1d0406f87430622 0x12043a6425183aa 0xdb428486e31882))) (q (q (w 0x1d6437982dd1246 0x47409e896304fe 0x1eb448186510e76 0x1d0412889e30426) (w 0x1d2406f831103aa 0x37e1fe800d000a 0x75606f89430e95 0x94668a83210669)) (q (w 0x1acc0a2826908b2 0x1d243a986310c8e 0x104420b87470e7a 0x75413883ec85bb) (w 0x104420b84270dee 0x37c3a582dd0e82 0xb76239859683ab 0x974157857f181d)))))))) (q (q (q (q (q (q (q (w 0x104c1b1892d037a 0x1acc43a82dd082e 0x1d542a986310d72 0x1d7c513874485bb) (w 0x1d34239838f08fa 0xb7402f8417122a 0x75403083cd0eae 0x18423a80df0e96)) (q (w 0x1d2c0ea83cd0eae 0x27ac61940df81be 0xe3a0eacd63089e 0x1cea16ec73b05ce) (w 0x2a7432385ff165e 0x1d0c184874505ba 0x1d3c6b18a1715b2 0x1d3422380b703aa))) (q (q (w 0x75605e85a7089a 0x1d3415182dd09ad 0xa6c2d285c106a6 0x37c00381d50b5a) (w 0xb7668c8a4c83ab 0x2b741c287790a9d 0xac5d142e785ba 0x171c375859287db)) (q (w 0x311c281855103ce 0x215c3a3873d0a92 0x11d632689410c96 0x6f40ef8cd10e85) (w 0x1d34254873b08ea 0x75434884a505ce 0xb9e323862f01be 0x11d601789a10a8d)))) (q (q (q (w 0xb9c23a89a10a91 0x754348864b10ae 0x8cc5f942e781be 0x9c423986f70126) (w 0xcdc19a817704be 0x1a44013882901be 0xcd2119c0df03aa 0x161e41484758a06)) (q (w 0x254c4f142338466 0x8cc06f81d50d22 0x170e55786a68b3f 0x30322e7c1dd0729) (w 0x22543ab857f11ae 0x1a9c55781bd0a06 0x278c2e787550aa6 0x754348859f0e86))) (q (q (w 0x170a2cfc23301be 0x278c4a98743038e 0x8cc06f81d50d22 0x8ce2a9859f055e) (w 0x170e0ef861905c5 0x18262a481f9188d 0xb4e30482d31791 0x33436f82c50b4d)) (q (w 0x1d343608719022e 0x151c1ab8add0aa2 0x9c017887f1536 0xb4c3a18753037a) (w 0x8cc3aa83ed0b86 0x45e06f81d50d22 0x100c0bb8bf30ded 0x1b4432789411146))))) (q (q (q (q (w 0x5dc45142c58daa 0x12ac38c82e70232 0x1d3416285cb094a 0x15440d781f50e96) (w 0x311c0148383070a 0xb4c08b854f0a92 0xabc119875507da 0x37c0ea86910b3e)) (q (w 0xe9c0fd8564822f 0x28b44d7833a83ab 0x117c2e841f58c9e 0x2a4432d85b70cda) (w 0x18c436d8647066a 0x18c435985930ab2 0x8ce33e8bbc83f7 0x1a42162c1f50e75))) (q (q (w 0x278a169c0e901da 0x1502173c3110612 0x128401783a78a06 0x100c01583a68807) (w 0xb9c62d86e6874f 0x33ac26b82e10622 0xb9e06f83a70d22 0x1d343a182c50bb1)) (q (w 0x174a162c4a505ce 0x1d144f18af111be 0x45c37987470e7a 0x7ac1de8cfa874f) (w 0x288c1d38aff127e 0x39c31886470db6 0x129c25482c50526 0xb9c3a684ab0e32)))) (q (q (q (w 0x20645f94293894a 0x1bdc3a081930066 0x15044e8825f04d2 0xb9c3a684ab0e32) (w 0x37c1498691094a 0x1edc2e3429389ae 0x1bb42e9828508be 0x10bc37989e30d7e)) (q (w 0x1d1c39e82d3093a 0x1b6c36484a501be 0x1d1435386c30c62 0x1192162c1170eb2) (w 0xa142c08c710caa 0x2bc44a885d3034a 0x129c37989e3074e 0x1b0c162874d0952))) (q (q (w 0x1a9c32386c90db6 0x1d1c39e87510c62 0x69608b87590e8a 0x191c36d82b1074d) (w 0x1d643a286310bb2 0x12bc4f181170de6 0x69438c84ad0206 0x61c14941038526)) (q (w 0x4541188920834b 0x2ec058830f0612 0x154456e85490d22 0x9fc63885c70eaa) (w 0xb4c24e842f0d7e 0x5dc25280df0ea6 0x18c436486f30526 0x45c3ac86a70d86)))))) (q (q (q (q (q (w 0x45206fc103034a 0x2ec058885512d2 0x2fc06288548207 0x16342e940bf8206) (w 0xf842ca40c5866a 0x2a4446f865b12fe 0x156c06283210666 0x1d3425484a70b8e)) (q (w 0x1acc36486db01be 0x1d4437986310c8e 0x45c3ac87470e7a 0x15743ac40c58526) (w 0x15d2062c0c5022e 0x1fc30640df9a6e 0x308c32082031132 0x69610f82ae822f))) (q (q (w 0x85454f89950f19 0xa1614a84ca8463 0x6640ce8c570f3d 0x6f454e8954833b) (w 0x1ef434785490fa6 0x1a9413485511072 0x193c41987a30e12 0x25d440942938bb2)) (q (w 0x1ef434f8a430b6e 0x97c134858f0cbe 0x15fc41988030f46 0x1ae43568541082e) (w 0x1764327823d1446 0x139c21889fe8563 0x8f42ab87bc858b 0xb9e0ab811a85a7)))) (q (q (q (w 0x49c28480a309a1 0x1d7a1d3c6b70d16 0x97c2a043bd8622 0x10c618c82e08807) (w 0x12ac49544658fce 0x12b614682248957 0x101e21a80db080d 0x2d32159c2b311f9)) (q (w 0x2842257c41500c2 0x25ec12c459584be 0x20ec15882928b3f 0x16541698987047a) (w 0x16aa11ec23d08ca 0xa4e28482e105e2 0x4a2158c11d11d5 0xc2a094c6310d66))) (q (q (w 0xeac0ff84e10e72 0xb4e2bf8a050ad6 0x1cd4178c4a50fb5 0x12942ae823c88cb) (w 0x21fc24a8a5c8ad7 0x12cc25b87330ad6 0x112447a446588ca 0x15ae0438720892b)) (q (w 0x30ca2cacc330479 0x2f8a2e8c23d0892 0x1b6c57a460d92ae 0x186631886470d92) (w 0x1c9411e83190b62 0x149433a87348c5f 0xe4438f869b0c66 0x16e437585850cbe))))) (q (q (q (q (w 0x16342e385cb0b5e 0x166439887270e3a 0x3574603463384be 0x16bc112851d04fe) (w 0x25cc2e988c109ca 0x9a415788f90c66 0x1cc439b88bd04be 0x1ae443a83190c5e)) (q (w 0x1b2435888ff11ba 0x17643278af10c62 0x1ccc39481770e4a 0x119438d81830dea) (w 0x10fc512863c844b 0x14743978c07025a 0x268c2d784e5092a 0x237447f822512a2))) (q (q (w 0x1ca40bb862f0d62 0x60c37a83190e66 0x10c439284650e36 0x7a415742258e4a) (w 0x268c66b83390e6e 0x18042ff88ff0c8e 0x13dc067818702ea 0x89438d846513ce)) (q (w 0x10bc2fb41e989ca 0xff40f681890dde 0x11940f4872f0032 0x1bb20f4c4e5044a) (w 0x17fe11e849589ca 0x21cc64341e983d2 0x3d421786b70d16 0x1eec4d681ed0936)))) (q (q (q (w 0x641fe8373084a 0x1ccc27b89ab0e5e 0x139411284650e52 0xa7c430871e8c5f) (w 0x1c5a319cc75164e 0x18cc60185f7107e 0xdcc3958087055e 0x20f422489e71396)) (q (w 0x1ccc38c81210e5e 0x474112871b0e52 0x7a42ff862f08ca 0xc9431787188243) (w 0x115460141e98242 0x17fe28f84848bef 0x17fc39b8cf90ad5 0x1cd439586b10d56))) (q (q (w 0x7a411e8387163a 0x1c6427b89ab0e5e 0x1ca43998121064a 0x486112871b08ca) (w 0xd8c39a894f0a99 0x1a9430685510aa6 0x97c13482af1272 0x1cac18d872f0e12)) (q (w 0x1ca439984270852 0x159c2328121044a 0x15ae19282e083d3 0x14740bb81910e32) (w 0x119409081e90c5f 0xc94351875e83d3 0x8940bb81910e32 0x942319c1e90e6e))))))) (q (q (q (q (q (q (w 0x1764318864f0d66 0x1a8c22c87270e3a 0x1cdc319851d180e 0x1194394873303d2) (w 0x18ba0f4c121044a 0x119409081e9082e 0x7a60c189d08243 0x48638d81210dea)) (q (w 0x8963cc83330f05 0x108c443806d16a5 0xcce2be897284a3 0x45a092c2030249) (w 0x1ab41448281050e 0x176435c81250c4a 0x4965ba823c822f 0x1422143c34917f5))) (q (q (w 0x34c090442394ee 0x16b62d6823c88cb 0xe9600c83a51395 0x32ea317c4a100a9) (w 0x1734370446588ca 0x1ae4356856913fe 0x2b645a845698762 0xa8c6b185a708d6)) (q (w 0x18ce4ee85408547 0x46a320c17d0189 0x7e60ea856503f2 0xafa325c559105d) (w 0xf0c208842f193e 0x12943208053136e 0x339c4298a0d0a2e 0xafe0c384b900aa)))) (q (q (q (w 0x193632d865f0669 0x16dc2dc86470c96 0xafc3ba89510c62 0x214c2528a0d07b2) (w 0x1d943b78ce7030e 0x31432083250eb6 0x105c2ac8590857f 0x1394277851d0c9a)) (q (w 0x191c35986db1346 0x254431885b70b72 0x1d943b787751802 0x192a328c3250eb6) (w 0x199602a86558952 0x1a1e1c689cb13ea 0x13b432685b90b8d 0x1b6c3438a4509de))) (q (q (w 0x1a9c31888570c8e 0xc943ad87650ede 0x194402987730aa6 0x339c4298177057e) (w 0xaba029c0c50c82 0x1d8c32380670a22 0x14c1f781230c62 0x5540628641064a)) (q (w 0x19e00083e880a7 0x16c603805f17c1 0x48e214834907a2 0x1d8215fc1830e25) (w 0x22f43b143e99502 0x8e411b8aba89db 0x1be40c086f48473 0x62c0c1871a89df))))) (q (q (q (q (w 0x16c4370418b89de 0xb6a328c43309df 0xf7c37442db825a 0x179c33483bb0d7a) (w 0x19bc204804f010a 0x1604374404f8d6e 0xecc26843bb89d2 0x49c20343df8256)) (q (w 0x160633a87e2880f 0xddc144824d0469 0x19a62cc8af8846b 0x8f2224c4490479) (w 0xa6411e4295852a 0xa6e14d823c8533 0x8f22d3c5a70479 0x16a411e45a58b4a))) (q (q (w 0x16f62cc85bc8b53 0x1152343c8b90479 0x10fc11e44558b32 0x110e221823c887f) (w 0x114a223c4470479 0x166422b44538b32 0x113e227823c88af 0x8f2226c44d0479)) (q (w 0x16642df429f853e 0xa86150823c8b7f 0x8f2351c9f70479 0x290411e46bd93d6) (w 0x1b464ef823c8d83 0x8f2369c5991589 0x11ac11e46d592ce 0x1b762cc884688d7)))) (q (q (q (w 0x8f236fc8f50479 0x166457646e19542 0x1ba651f823c8dc7 0x8f21dcc5990771) (w 0x2de411e46f39666 0x1bde5bb823c8deb 0x2dea38cc59914c9 0x16645f7471d8b32)) (q (w 0xae615c823c8e3f 0x8f2390cc750479 0x1664632472b98e6 0x1cd62cc8c668e63) (w 0x8f22aac5550479 0x339c11e473798c2 0x1cf65b6823c8e73 0x8f23a0cc4b0479))) (q (q (w 0x279c11e46ef8dde 0xfe61fc823c8e8f 0x8f23a5cccd0479 0x143c11e44cb8996) (w 0x1d3650b823c8a1f 0x81a3a8c5990f8d 0x1a0411e42078b32 0x1d566af823c8d03)) (q (w 0x31023abc8c50479 0x254c11e47598b32 0x1e7e6a8823c8f1b 0x12220bcc59902f1) (w 0x358c11e44898b32 0x6600c823c8f47 0x8f231ac6350479 0x220411e40438086)))))) (q (q (q (q (q (w 0x17be2f7823c8f77 0x8f2127c24f0479 0x9ec11e47bd955e 0x1f1e2cc8bec84f7) (w 0x8f23e9c5991349 0x166437e47e793c2 0x200e585823c8dfb 0x8f2405c59912e1)) (q (w 0x166430541ed83da 0x18ee31d823c8c17 0x8f2100c2010479 0x166456f461f8c3e) (w 0x20662cc8b369027 0x8f2419c599114d 0x158c11e46118c22 0x20e64fa823c8ac7))) (q (q (w 0x8f241dc9cf0479 0x1a3411e4285850a 0x14a62cc85288d1b 0x8f2310c5990c41) (w 0xd4c11e45858b0a 0x20f6514823c86a7 0xa9a25ac4b50479 0xb7411e42a78b32)) (q (w 0xdf61be823c85bb 0x8f2396c72d0479 0x16641c344f989f2 0x16662cc85f6870f) (w 0x8f21d2c3a50479 0x14c11e42a38546 0x8f61d8859a80a7 0x12f22cdc8191371)))) (q (q (q (w 0x11245f244bd89d6 0x9d4139800e8bef 0x20fe14485aa9033 0x204435c851f02d5) (w 0x25643e2416b901e 0x154c61c48478fa2 0x21864d885a890ab 0x174a439c31912a1)) (q (w 0xf962d88b2107ca 0x2d0a440c4a50ab9 0xc44037488b84c6 0x1d0c0be87609123) (w 0x2834173851c912f 0x1f3404a806d05cf 0x229e44b81770f86 0x229c603851719ed))) (q (q (w 0x225c0bb87c30f9a 0x7c415d89e4914f 0x13fc4ae809d02ca 0x5dc3e187cd180e) (w 0x229c086835b112e 0x2763e187cd141a 0x1f3404e806d1419 0x147204ec8970f86)) (q (w 0x3240ab810d980e 0x27944b487be89ff 0x1f2c04d81f11156 0x54c0bb87c10efa) (w 0x301c1c6851d09ca 0x225c035806d06c2 0x54e0bb87cd0f86 0x18c40f5864708e9))))) (q (q (q (q (w 0x57c161831113ca 0x225c05b80b31506 0x1e9a23ac1770226 0x1dfc60488b99112) (w 0x1474047842708ea 0x13fc089815309fa 0x1f0c3e6806500d6 0x274453889702ee)) (q (w 0x27940f8809280d7 0x13f44ae81650576 0xcaa047c89702ee 0x1ac0474093846e) (w 0x252047c8a7020a 0x1f340478105980e 0x23e03581770f86 0x1ac3e187cd0209))) (q (q (w 0x5dc04781130192 0xbaa035c897013a 0x26f445c408f8576 0x109c08a80b30efe) (w 0x2760bb80990a2e 0x2ec3bf81371559 0x12e416182b50b52 0x8dc28e89e51102)) (q (w 0x544047809d0122 0x26ac0bb803d0066 0x225c3e1806b007e 0x42c086409d8f9a) (w 0x41601f89ab0192 0x26ac036808d058d 0x2740ae408d807e 0x26ac082808d02ca)))) (q (q (q (w 0x225c0bb87c30f9a 0x1ae421806b007e 0x26c03681f105cd 0x1d8204ec03d012a) (w 0x1ae03587230302 0x10c2082c42f0b49 0x1e9a085c7bf00d6 0x16c4638410d80f2)) (q (w 0x59631886c902a7 0x23ac3df42b58f9e 0x162c2bb890b03fe 0xeac1d887d110b2) (w 0x23c41b1862e8587 0x33c0b982c30812 0x1f4413687088587 0x4744948231034e))) (q (q (w 0xb0c01185090f7e 0x288c44480850f4e 0x2a0421485b11582 0x1f043be87cb082e) (w 0x1f14440876100d6 0x18c436486470f92 0x8c635b868b0cde 0xc4418c88c90f7d)) (q (w 0xe1c2d886ed00aa 0x1f340c8851d09ca 0x1f2415a88810f86 0x8c63b08a810462) (w 0x14740c889d10e01 0x8c427b888100d6 0xcb421e8c1a8587 0x1dfa163c55d0216))))))))) (q (q (q (q (q (q (q (q (w 0x28e421e86cd149a 0x111416380c903f2 0x644603842b0852 0x22043e187cd07d2) (w 0xb0c11884f7056a 0x1c0403589d083f3 0xad2118c1f9084e 0xb0e0fc82311352)) (q (w 0x14740c7885f0e45 0x18c436482c31356 0x7e4118891500aa 0xad444087c30f9a) (w 0x8c627b801883f3 0x31da15accf914a5 0xc4417042c38786 0x1f0c45b8635058f))) (q (q (w 0x1f140fc810b00d6 0x4a43e842e79436 0x4a467c87a68253 0xcb6138855300f2) (w 0xcb43e782e70219 0xb1a086c10b0ec2 0x1f0c2e7863500d6 0xb9e0fc810b0f9e)) (q (w 0x191c17388a30f4d 0x228a173c06b0c62 0xcb6318864700d6 0x26a094ccf90251) (w 0xa8c20b8041004e 0x140c4c387d10d4a 0x1f0c094825f08e6 0xb9c2a9832d0f4e)))) (q (q (q (w 0x1c040c881f90216 0x2e643b14027821a 0x84165410d99a2 0x5442e4021859a) (w 0xb360198bf28253 0x1d2a173c3991715 0x1bd409287a3016a 0x2e605c8124816b)) (q (w 0x133a196c9110375 0x280c3a9439989d6 0x31c21f4c177031e 0x194223ac6a710ae) (w 0x1a54267c8310a3e 0x13fe29a85550a66 0x9fc2d185390b95 0x222c067892f13b6))) (q (q (w 0x10cc301880d0116 0x215c3c785350aaa 0x332435386c30cf2 0x14e60dc81b3036e) (w 0x19c403c8087083d 0x303442483e30c5a 0x129c25487f50a4e 0x13fc15782690a72)) (q (w 0x2f1441186b91282 0x6e40db878f1992 0x15dc267441f8366 0x244c0ff88f10756) (w 0x332429986b10f32 0x1e3c3f0812d0632 0x133e0d981b9036e 0x1d4c272818f0f2d))))) (q (q (q (q (w 0x2c454481890176 0x16a4399842f08a2 0x244c2f8827f126a 0x1ac435b863d099e) (w 0x107c3f08319025a 0x208c1af85350f1e 0x6e40d981b7178a 0x18f413f85a6883f)) (q (w 0x20c2267c12d0a6a 0x7fc2ba84ff80de 0xc6409684cf0f32 0x2f1441185330fc2) (w 0x133e0dc81b3036e 0x12e40f182ed05c5 0x6cc0dc849d0946 0x1ccc0c0855683c7))) (q (q (w 0x246c22a81e301de 0x14cc1af8695055e 0x6e40d981b7178a 0x14d42678555083e) (w 0xd8c39f86d283c7 0x78c418851f0cea 0x215c20f835f0aa6 0x133c2aa86a70d42)) (q (w 0x6cc0db8cc90a6a 0x21c45041e38372 0x1a3c157835f1a22 0x64c50342ed8a62) (w 0x6cc13b8ce3012e 0x15d41ea4097836e 0x1044579809700b6 0x6f43c181ff00f2)))) (q (q (q (w 0x21c40685490a8e 0x1a3c157826905da 0x14c41ae8bc503c6 0x6dc0dc81b30a66) (w 0x28f45a186e0812f 0x1e3c0718cd10c6e 0x6cc0dc84a50972 0x208c1af81b70a6a)) (q (w 0x454058845483c7 0x78c1f485a7093a 0xb2c067834d04fe 0x17643278a2d059e) (w 0x1f34175835f0a6a 0x78e0dc81b3012e 0x1e3c175c6610bb1 0x6cc04b87cd03c6))) (q (q (w 0x171a0f1c1b70372 0x152c664853b0e62 0x6e4219849306c6 0x6f429881b70366) (w 0x14d4370867910ae 0x1e3c071882306be 0x1a9c0d981b9036e 0xbb60f180970f9a)) (q (w 0x7141c9867f0961 0x34c41883b50f0e 0x10bc15285ab0d2a 0x18444c8858504fe) (w 0x1294157873108c2 0x1f6c0e3855318e2 0x6cc0dc85491992 0x14cc29881b70a6a)))))) (q (q (q (q (q (w 0x11ec0de87f50f2a 0x1ac448986a710ae 0x208c3e686b91282 0x1dc417681e3012e) (w 0x78e21887e0812f 0x9a4157869509fd 0x1cac0f185330ebe 0xdb2176c0970a6a)) (q (w 0x306c184842f04fe 0xc943a984f70272 0x78c39a82ed0622 0x1cac0db81b90366) (w 0x16aa176c0970a6a 0x4e45e280e3151e 0xb8418883250ea6 0xbb43c7809703c6))) (q (q (w 0xbb60d981b9036e 0x1aac3a9813905a5 0xb8435886db064a 0x3324418851f0c62) (w 0x14cc298868f0d2a 0x1f3429a8555012e 0x6dc0d981b905da 0x13dc60d42d383fa)) (q (w 0x78e16981e285db 0x58402d85610345 0x13940a584e10ea6 0x18f408e81770ff2) (w 0xcac13f831912e6 0x155434086110fc2 0x20c42bf81e30a6a 0x52e04b81b9036e)))) (q (q (q (w 0x1f8413f823b0ae9 0x1cc42aa86110296 0x52e299853508ea 0x184413f86bb0ee1) (w 0x8ee3e686a70bda 0x52c11d873508e9 0x6cc0dc81b70f1e 0x6f466887708297)) (q (w 0x20b434787cd0a92 0x6cc298878f0296 0x1a9c2f681b70372 0x8ee0b682ce8297) (w 0x20b42a48bc5037a 0x6cc3e681e30a62 0x215c63881b9036e 0x1cac39a86a70bda))) (q (q (w 0x25c0db81b90a6a 0x3322169c14b0366 0x1cd4169868f18e2 0x1a9c42b814b0e56) (w 0x6e40d985310a6a 0x8ea0a5c097036e 0x2f142838cc9038e 0x78c3e686a70bda)) (q (w 0x6e40d9814b055e 0x205c172423b836e 0x114c13f84b901de 0x6cc2aa87a50d7e) (w 0xb4e217835f0a6a 0xb4c1a6c8bd0fc1 0x9a40f181810e66 0x1b0c11d814b055e))))) (q (q (q (q (w 0x137c31886470d4e 0xd32169c771012e 0x25c42982690272 0x191c0a582af03c6) (w 0x78a169c2d30c62 0x13dc169434d90a6 0x170a169c097069a 0x23540af435d81d6)) (q (w 0xd7434b81330186 0x5dc5e281810e66 0x6cc157826903c6 0xd3427b81b70372) (w 0x52c16980970476 0xcac03785548267 0x2bcc03281610622 0x2b444188bc50306))) (q (q (w 0x78c0bb8535026e 0x13dc0dc81b70366 0x8ec0998097069a 0x23b427b88ee812f) (w 0x52e447893a8267 0x104c20b89dd0e11 0x122422b41b38eea 0x6ca0dbc3fd03da)) (q (w 0x1a9c33c849306c6 0x33c217876b18a6 0x19e424983631176 0x10bc3b5888f0d4e) (w 0x98c24741b3819e 0x6cc452814b0373 0x6ce3b5842f019e 0x2cd42a8867b091d)))) (q (q (q (w 0x33c45280f70296 0x6cc3b580b7085e 0xabc31f84128297 0x105433c898883c7) (w 0x8ee49180610d4e 0x274402281770235 0x11b437c81d705ae 0x10940a284270a9a)) (q (w 0xd8c0f184130aa2 0x19e42478493094a 0x8ec075834b0d4e 0x1dac0d9814b111e) (w 0x52e04b80cf085e 0x10541e687090ee9 0x1ea432c8499113e 0x6ce0a58497016e))) (q (q (w 0x97c134859f055d 0x1ea432c84990366 0x52e05b814b092e 0x6ce0bb815d02a9) (w 0x1c0c40f812d1219 0x92419d41e38e1a 0x147c31882670c8e 0xf340f1871503da)) (q (w 0xff400b87130796 0x8ee21780790756 0xb6403c830f03c5 0xf2c030805f171a) (w 0x10bc1a5823b161e 0x3bc20a818b0756 0x2dc0a584970f52 0x62c2a0423b819e))))))) (q (q (q (q (q (q (w 0x2e1c030825904be 0x2dc24b87a90696 0x1054077823b055e 0x109c4c7423b9176) (w 0xabc3538679091e 0x1aa402a89830ac2 0x10bc06780f70116 0x92611d814b016e)) (q (w 0xabc03c88bb002d 0xd2c12480eb170e 0x207a124c14b016e 0xabc35b85f11176) (w 0xd364f1875e85a7 0xd7603889a702ba 0xd7446382850011 0xb4c12d8bd904be))) (q (q (w 0x33c07b808b1612 0xd6c5eb87790296 0x2dc22b845108da 0x3de04b823b0492) (w 0x3dc0758b690995 0x2dc1a5824908ae 0x22ec0c540f78476 0x115c26d86208493)) (q (w 0x5c21382b9081a 0x3ac5b481ad05f2 0x3dc0bb81830492 0x8ec0a580b70696) (w 0x16c02f815c81ef 0x5dc02984150493 0x2f5c228845708da 0xb6426542859166)))) (q (q (q (w 0x2dc11d845704ba 0x922169c0f700c2 0x252c3a7435d831e 0x244c26888270fba) (w 0x206c35a860111ba 0x63403c81e286bf 0xb4c157835f0492 0x10bc06783ab079a)) (q (w 0x2f5c0a588a5050a 0x3dc0db845108da 0x22cc20a80b70476 0x63443c40f781ee) (w 0x6362138a4e8297 0x33c217840b00a9 0x3de07b849906c6 0xffc4b4842310d5))) (q (q (w 0x155c48c8008836f 0x25740aa80c5036e 0x11b428d811b16b2 0x17d4213814509b6) (w 0x1aa420a888711c6 0x1407c834b019e 0x3f401680250056 0x6de04b80f7016e)) (q (w 0x109c0f1c9dd1091 0x6dc3b986a9082e 0x153c07b80b701fa 0x2dc07e802d0056) (w 0x11a45ac41b781ee 0x78c3b9423b86b6 0x46c0c7881a83c7 0x51c03881f10366))))) (q (q (q (q (w 0x9745fe822f04fa 0xac00280cf1812 0x17ac167411b804a 0x46c15780790e02) (w 0x1adc2ec85f1145a 0x1aa420b81e308da 0xd6c1ea802b0a9e 0x3f40168005082a)) (q (w 0x2dc5568bd708a2 0x33c07b80f9036e 0x2ab45eb818c8057 0x2dc07c81b70056) (w 0x45c38a402b81ee 0x1c0c382870f0df6 0x45e482841281f3 0xac24c834b169a))) (q (q (w 0xd2c08b411b812e 0x2dc0314117812e 0xd320dbc11b0696 0x96c0d9823b04be) (w 0x97410780710a36 0x11b42128b31084e 0x25c44a834b028a 0x10544c18895028e)) (q (w 0xcea038c413110e 0x191c21382690316 0x3b403882af0c62 0x1de408d8413036e) (w 0x1c60158499016e 0x7f40aa835d0829 0x109c0a2851508da 0xac24c834b0826)))) (q (q (q (w 0x3dc038800501ea 0x2ca208dc097016e 0x1840a2843f040e 0x1408d84150826) (w 0x3dc015849900e2 0x2f5a015c0970696 0xac1e3407189aa 0x46e04b836081ef)) (q (w 0x270a0a2c0970289 0x25c43f4147812e 0x6de04b88848367 0x3a107c0971419) (w 0x25c004400f812e 0x8be04b8b6a8013 0x238a11dc097180d 0x25c634427d812e))) (q (q (w 0xb4e04b874a850b 0x2c4219dc09711cd 0x25c3ab434d812e 0xd8604b83f086bf) (w 0x93a1dac0970bdd 0x25c4e5424f812e 0xfa604b8c62878f 0x6ea1f8c0971355)) (q (w 0x25c18f41bb812e 0xffe04b889a863f 0x340a039c09700e5 0x25c18d440d812e) (w 0x107e04b8c6a8637 0x1b3a211c0971241 0x25c4224453812e 0x118604b868c88af)))))) (q (q (q (q (q (w 0x11121fbc09707ed 0x25c27c4445812e 0xe9604b83a488d3 0x48a1c3c097070d) (w 0x25c40c4123812e 0x23604b808c8913 0x4a204ec0970139 0x25c05a4129812e)) (q (w 0x125e04b89b4816b 0x56a04bc0970659 0x35c167432d818e 0x29c549843a81af) (w 0xda4433840b08b6 0x29e284804b010a 0x10ee1888ae50611 0x4ba22dc0af02a9))) (q (q (w 0x99a097c7ed01c6 0xd141a082af0406 0x275c0158d228407 0x12c6043876484cf) (w 0x133e1a183451315 0x13561a1834110f5 0x136e1a1834509dd 0x150a26ac4d50ec9)) (q (w 0x1ae2277c345067e 0x266c27744f996ce 0x12c43d544ef8ff6 0x133e42784ce89ff) (w 0x13bc13386e908a5 0x1d9426d8263025e 0xb243d584ff0fd2 0x1adc34584d484c7)))) (q (q (q (w 0x13be50287fe88a7 0xcfc35386a10ce9 0x1ffa27fc7fb068a 0x4bc3b244f989f2) (w 0x1ab41a284ee825f 0x2352277c3410d72 0x8544c3830704be 0x1f542d1827f09de)) (q (w 0xd1435384cf0d86 0x4ba267c2630686 0x28f426a87f1016a 0x33e43ea86b70d16) (w 0x13e41648263099e 0x18f2097c3450682 0x1f5413f811d0632 0x1f0435185ad09be))) (q (q (w 0xf0c58c4263825e 0x153c56b85630236 0x1a0419e864503be 0xd4419ec12f0f82) (w 0x15ca131c2630886 0x20f41e787d50666 0x98c27284f3067a 0x7b2131c12f0f82)) (q (w 0x1f0410187d50962 0x98c3ff87ab025e 0x13fc09787c117aa 0x244c42582008407) (w 0xcfc20586b1019e 0x4bc3e083430682 0x1d32100c2030fe2 0x98e09787c1053e))))) (q (q (q (q (w 0x1d94188818105c1 0x3bc079861f0e4e 0x1f0410087ed04c6 0x114c3ea412f825e) (w 0x4be10187f1025e 0x6da100cae91ab1 0x6de1bf82670966 0x1652097c4db025d)) (q (w 0x253c1ab820388a2 0x142a78a9b0366 0x186c5364263800e 0x85c2b2832f06aa) (w 0x7842a7854703de 0x34741e8426384c6 0xd5c2ca432f83de 0xd5c0d943338366))) (q (q (w 0xb6437f85a6867b 0xccc19e84510942 0x153c2ba83eb08c2 0x23dc006801104c6) (w 0xcce2a7854703de 0xd54396832f1631 0x7bc54d8565129e 0x153c13181db0a8e)) (q (w 0x3410142638666 0x46c1ba837907a2 0x98c1a383eb0af6 0x67c1e68a388407) (w 0x6bc6238565005e 0x10fc197c3470b16 0xfac2bd8575088e 0xcce101835704c6)))) (q (q (q (w 0x159416c82b50e79 0xcbc0d7849d188e 0x11842bd85750b16 0xd5c131834707d6) (w 0xad6199820308d6 0x322c12c81af1855 0x15d415a82a10b16 0x80c235835707d6)) (q (w 0xdd41df811a8407 0x11340d64259868e 0x1dec5ad82b9070a 0x96407d83550b2a) (w 0x15cc0308263068e 0x25c5a542598406 0xa6c616821b0676 0xe0c36080630542))) (q (q (w 0xd5c1ad846b01f6 0xd1c2b9806104b2 0x11ba04bc20304c6 0x86e10180970ae2) (w 0x9660d8829514a5 0x96432481d70549 0x6c40b142598a92 0x9641cd85650c12)) (q (w 0x1d340d88c2a82c7 0x85c10c81630572 0x12641c2844d0342 0x98c1a3859516b6) (w 0x86c10180970ae2 0x25c2b8866682c7 0x6c42e042598406 0x96422b81628537)))))))) (q (q (q (q (q (q (w 0x80c04b85710436 0x9da04bc263068e 0x338a0b1c099046e 0x1b41228163035e) (w 0x234c04c41638322 0x9140c881631576 0x1e7a0b1c06d06b6 0x6463c681350262)) (q (w 0x1472101c4f70a39 0x46a10dc43d0476 0x2e1c4364237887a 0x32d212cc78b0cb2) (w 0x32c4a342639a0e 0x1d9c0c08728854b 0xdfc36b8054856b 0x26dc0a3433386c6))) (q (q (w 0x2b2219ec4491072 0xcfe484811b08c2 0x141c289450365 0xcfc21f849c8683) (w 0x49219fc90908c2 0x24243a082d3129a 0xd0419f83eb012e 0x15041258660867f)) (q (w 0x7dc08a424b8bb2 0x30c25c818f0a16 0x7de10c88ac8187 0x27c21a1c3ab045d) (w 0x71c06b434583fe 0x26c046809886b7 0x1ed21bfc42700e6 0x142c0618045073a)))) (q (q (q (w 0x40c24e404581d2 0xe6e074849c8207 0x17921e6c12f0db1 0x4bc2f343d1825e) (w 0x114e0978900888f 0x176a22bc12f0cb5 0x4bc2ef4461825e 0x126609784f088df)) (q (w 0x24a2258c12f0f6d 0x4bc37544cf825e 0x816097820489ab 0x1fa26dc12f194d) (w 0x4bc0e2407f825e 0x13be097862a838b 0x3452001c12f0005 0x4bc45544f1825e))) (q (q (w 0x13fe09788cc89f3 0x222283c12f12e9 0x4bc0fd4089825e 0x146e097864c83f7) (w 0xf92027c12f009d 0x4bc05343e5825e 0x4be0c887e6814f 0x1c620c8c1b50471)) (q (w 0x4411741b583be 0x18744de422f8796 0x262083c9e3020e 0x5540c3842700e6) (w 0x4402b810702ee 0x41e037877480af 0x8ba02bc057045d 0x8ba02bc057026e))))) (q (q (q (q (w 0x45202bc057027a 0x119c23684e31432 0x8e654e87e4845f 0x5be02b816f1a59) (w 0x137a1e5c1db0e21 0x20ec05a44678892 0x149e4ee84ec8a3f 0x6ea298c0871365)) (q (w 0x2f7412d82e303e2 0xb8c0ec800517b2 0x96a299c1d9112a 0x1c9229ac1d90806) (w 0x18c43238181117a 0x14d4318864709da 0x14cc075825b04be 0xfda299c1d9112a))) (q (q (w 0x14c3d945358326 0x1d3229cc533055e 0x1ce410b80630542 0x27a42d781048a77) (w 0x14417b410590c6 0x8ac2eb405185ea 0xd1c0d9422b863a 0x9fc28742f7869e)) (q (w 0x9ee13d81a0863b 0x152287c0e30ecd 0xb44067850f1212 0x238414486a70bda) (w 0x6841a3854f037a 0x20d458c82208a1f 0xd1c28787c30443 0x9ea287c1a10692)))) (q (q (q (w 0xd241a3850f0442 0x21c2b742218342 0xd1c41a82af0692 0x22c213dc1a10cb2) (w 0x7bc20f434989ca 0x784552854f0416 0x6c42b241e1868e 0x9ec1a781e1154a)) (q (w 0x3d20f0c1a10442 0x242434e80f58972 0x21ba110c8cf03df 0x9ee0d082af13b2) (w 0xd1e0d089d90fd5 0x854470812d11d5 0x1ae43568d651002 0xd1c13d81a103fe))) (q (q (w 0xd3e3c981e10cba 0x88616480e30441 0xf8c1c9893d0815 0x2564243836910ce) (w 0xa1c0f78693119e 0x5cc09687d70c76 0x68432b819503fe 0x2140f0865d04f6)) (q (w 0x16b20cac3470102 0x18ec47082fb04fe 0x65428482210f86 0x1e4c0d0834b03fe) (w 0x6560d08767069e 0x3f2110c1bd059d 0x31c61781110972 0x97c22e824081fb)))))) (q (q (q (q (q (w 0x1acc3bf822104b6 0x1a9c2f686310d92 0x23ac47041118cba 0xa1c6b286928443) (w 0x1ab408882210c76 0x19741a381ff0d72 0x68413d879303c2 0x65432c816d02d2)) (q (w 0x88417687b08223 0x65632c834b02d2 0xd2c176856b0d21 0x68408881ff032a) (w 0x444158899c832b 0x65447081ff0342 0x4ce099899c8223 0xfd45f380150221))) (q (q (w 0x6861598b80832b 0x7864cb88cb066d 0xaba110c5fb0a81 0x13ac062427b916e) (w 0x540f742b18dda 0x8d611a8a728567 0xb3e1418ac30939 0xee25d80ed0075)) (q (w 0xae217dc3c50699 0x58c0d243478346 0x12e40a3833d0316 0x26e4390800b000a) (w 0xfa422480531836 0x58e00580530e42 0x13dc1e38359030d 0x2ad40a341a58016)))) (q (q (q (w 0x251a19ec18b0016 0x14721a6c06d13f6 0x58c1a7c1771102 0xd641f84163834a) (w 0x69600581770a3a 0x62c28e84cd07e1 0x6960058177034a 0xea44ad85990749)) (q (w 0xfc4286837b006e 0x5dc0c5851d09fa 0xde0b1800b000e 0x14741f881570075) (w 0x5dc0d280370016 0x3b401982ce806f 0x5dc01b818702aa 0xee25c8037800e))) (q (q (w 0x61c0bb833d006d 0x34c41fd41578076 0xd34584889507ae 0x2640c882770012) (w 0x256c0ab80350d0a 0x12dc0a383e900da 0xec0c3818b0966 0x140bb8163006e)) (q (w 0x1ed40c540098016 0x8ea01ac0250052 0xa401280351382 0xaa2012c0090016) (w 0x1adc33784090302 0x105c250836301f6 0x6042af40358012 0xd41f686310d92))))) (q (q (q (q (w 0x10f421f846d047e 0xfc425989b3149a 0x10ac11d8429084e 0x5dc0c3818b0242) (w 0x103201ac0090016 0xde12d825d03e2 0x4643da802f0f42 0x32411d8145057a)) (q (w 0x5dc25c80ed0226 0xd40058009004a 0xd407684b9059e 0x26012800702ee) (w 0x10a409980630635 0x5c09084b90a3a 0x5dc32c81830302 0x1e82012c4f70012))) (q (q (w 0xcac2a380ef1972 0xe841cb839f0126 0x8ec063842d02c2 0x10f41ae83e700b6) (w 0x12e428e891d09c2 0x5dc00881370012 0x9402b84f715a2 0x32c236891c806b)) (q (w 0xd40c5806502ba 0x13dc012813715a2 0x86c26e402582ee 0x41c37683cf09ca) (w 0x5dc00880c502fa 0x61c25c815500a6 0xd417c8658806b 0x96004802513c6)))) (q (w 0x112c0c384b90735 0xec27b8aea8077 0x11a012c0250896 0xee04a809903e6) (w 0x4743dc81810ec5 0x11b40a1815d0622 0x5dc0358c03087e 0x11e0c3800d004a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,222853085496281290389990891538),(4,14429511713),(7,98967590600843),(9,981883686357368922),(11,657604719695413264),(12,995415378846400626),(16,93702598165046504173453352),(17,409860003831472150),(18,120410953170977),(19,12215099446),(21,14161666199),(26,8080642263975903854625),(27,101716906598566),(28,6752269527285920596103),(29,62871522038249713900290182),(32,7158178969948368552070),(33,8634067138824910782578),(34,534855082637753817925621514374),(35,299484376407557524039948682023555052085273),(39,2353021984515705045999965473857554),(40,1414163272303001611),(41,10469916705),(42,1753174),(43,14698537099),(49,1058452574858985606),(51,846853145309220564802562342919),(52,1040438176349503622),(53,12214255649),(55,7718395964),(56,995413179554685074),(57,932351787373109393),(62,9664323631),(63,1823983689890258962),(65,117659959230487),(68,23575750736072334194589702),(69,963884132261617799),(70,58638805916562365898399881),(71,103916265455784),(73,103916332548273),(75,129208120197234),(78,62871300717857624883929233),(83,2312449737668424247267662166745110),(84,916177787583101432530488442964),(86,1058448728715903022),(87,842269347316768798),(90,986406528377864306),(92,986406526297202802),(95,4381463517766556177396218415202451),(96,10183021592041931055122),(97,7932861146354064474259),(98,1277980),(104,981896331680506002),(106,1540278906819698713),(107,1396163716931960857),(111,15772131498),(122,8006855301975522820230),(123,972895730905194647),(124,70729023284799812738998288),(125,1062978719307120844),(126,3732414031956004239241178665517190),(127,64986920965225922866233430),(128,311),(129,4381532845129503353626679974215827),(130,113651645130188548031045711),(131,128650578460702),(132,1053928081825964123),(133,12483739702),(134,11437819058458370433062),(135,7158133933400661246086),(136,94018043199622),(139,986406530055790790),(141,116561924391106),(144,14429650968),(145,4462669917834470966809689838526609),(146,120410953105522),(148,64987289796530653948436616),(151,842273747042017394),(153,14698438842),(159,14832697374),(161,544759510679549847462585991314),(162,116562259992770),(163,119311441690818),(165,66496713050082214595928203),(169,25233875047),(170,10470162465),(178,942183),(181,70730646877534465519370282),(183,8670960626971927199878),(184,15772377295),(186,1288047087694594070),(188,1040433780786274419),(189,6862913961276924706847),(191,846820508149126327687409426454),(194,119857236893723),(195,10470228001),(196,50583642456090),(197,10201727009),(198,990910679170097297),(202,64986515114354248252702858),(206,1630431714076123171),(207,873790146729820294),(208,1040432131384664214),(209,873796743799586950),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(217,15503786182),(218,69822329095781459772366963),(219,15503909071),(220,48384350765078),(221,98967791960232),(224,1040449175492681894),(225,1396172513025007638),(226,14351814606019314769930),(229,1657384043480326221),(230,10847144907794660253702),(232,788223404620783751),(234,1908873),(240,4243021385370123370522),(241,126453501526046),(242,1035927981128999046),(244,253969),(246,102816619053134),(247,968381134483374214),(250,1950106471098482719),(251,15772115083),(252,100066095161398),(253,3984947121668663607330),(254,1425440),(256,581890458303198084178522620038),(257,986407079609893021),(258,17531121683048928624328710),(259,127008023109747),(260,102816485187731),(262,96218878451851),(263,119310703411353),(267,15772016779),(270,8633918497494601515146),(271,1053944579131490442),(272,319520),(273,63229100089386),(274,2176927492972508094490),(277,14020939676883748233242),(278,14497112150),(279,527426234951974958342899630214),(280,995413728974577778),(281,15938383244286520385567),(282,62266542416893019322269718),(283,8080642294216836841666),(284,1441280536102125600),(285,116562259886225),(286,7343088965789655503642497999257626),(287,8744747595017273712788),(288,491568),(289,56826413324833400894414988),(291,932345738648887327),(292,8117481711128026448011),(293,391843407305375775),(295,69823546729544850863652978),(296,7637875372410832879761),(297,96768768688167),(298,13893181638),(299,96768433111086),(300,927848185665241222),(304,14905419600110645796898),(305,8486430115492035682343),(306,102816485294234),(307,127008090284239),(309,1035930730847658123),(316,119856431841313),(317,127007485648942),(318,995415928199569602),(321,534854175943384603354314457224),(322,842273747646120104),(323,129205704024239),(326,282280554095039643588122443794),(327,11289920815357093109778),(329,265742616732360726),(330,100617462112370),(332,102816485367922),(333,16443408553),(335,102816619585650),(336,100617327632498),(337,12550561906),(338,4462655061343376415008098866045067),(339,950359589014364275),(340,1053962164874338334),(343,1425454),(344,85769625231420),(345,118210587705478),(346,13087473697),(347,968388831131959329),(348,12081053810),(350,7969808679346279465096),(351,1035907085977788447),(353,8670960626971792859293),(354,481935193746874447),(355,1548320),(358,435806883542358035070301847687),(361,986406526230118514),(362,13960339651),(365,1414180314733232159),(366,118211593953394),(368,491552),(371,127008157278374),(372,8043613682685285965914),(373,47832447107103),(374,120410617634973),(376,1777767),(377,481935743771074619),(379,1892547),(381,8080597252170094690443),(384,851283145722814619),(386,121509457584158),(398,126034722966855094764986394),(399,8486497688185728516296),(406,56826191963904516446953612),(407,4807512977707272227259021507747986),(408,13356375034210422710314),(409,8523328116583991533599),(413,98967590625448),(415,1058472920454709362),(416,15503908999),(417,986402130867994699),(418,9664077867),(419,7158147428805843665010),(420,995358745675096090),(423,120960238641185),(424,129207382007947),(425,968391027135135858),(429,11437445244293988343833),(431,7933041317829701451890),(432,986407629835854027),(434,4243233072146943696927),(438,63779392602162),(439,12027736546106405347334),(440,827042477460455760500823244872),(443,517946396431958042),(446,995374690136760351),(447,7637825832814931812497),(451,8523391175781982118003),(452,1035941177416278150),(453,1035945575462789254),(455,702609375860367388),(458,15503581350),(460,12765664862997775097882),(463,118211527385238),(465,6494033124652429222027),(467,409868250168680467),(470,136128068501605072126751667825461470355474),(474,6936818041063652671602),(475,8634058125025498710151),(476,1058466323318300787),(477,7785373773),(478,12683968544),(480,517946396431876118),(483,121510733349058),(485,1950185644526788640),(486,1824012830639841356),(488,1823976541990764550),(489,1053955576194228362),(490,1053962173263995018),(491,1053962173398212746),(493,1630361895557537869),(495,12765556771658379026443),(498,940869190163957114404801576988),(501,15772262570),(503,119857237147681),(504,121509458231453),(507,932333094064758919),(508,1049459124130234482),(511,8080516178031825715357),(512,70730646931628243549544618),(513,1450016),(515,104584701379487241093767187),(517,47834259308566),(519,14020579458185006104635),(526,571983612963129055019895357466),(527,98967590600871),(529,6899915544067912818842),(536,483360),(539,1630361895557636173),(540,12470512451469814947858),(541,93698650796019503876988959),(543,118211795902578),(545,120410819158130),(546,8080633280969596706963),(547,1841990940500246534),(548,120410953375858),(550,118211661160562),(551,120410684416114),(552,981902380739747986),(553,1747451636638908488),(554,981901281160478835),(555,1837523629186318408),(557,842269348054966302),(560,1751918947952836614),(562,83566574952471),(563,990912328974418034),(564,581898015011997957338149478514),(565,14295646322),(567,1769933346462318598),(568,16443449524),(569,1392689),(570,950375),(574,3959816224),(577,126453501706273),(578,1630361895557619791),(579,3948067152569081397327),(580,810745251450986635),(581,113259361976353),(582,1540279456911474758),(583,1540279456911474710),(584,1540279456911376406),(585,1540278906820018198),(586,14832001084),(587,995415928736506050),(588,30226576990133590396829724),(597,1540278906014588953),(598,28683240919391626156782271801033873548783030435858),(599,1053962173465280683),(600,490950089381412898),(602,968391028141899890),(606,481935193209544730),(609,1558296054712582170),(611,13208386729563971575887),(613,981902378457514098),(615,14942272545964605792262),(616,1558295504352788506),(617,3221487645),(618,526981084618227746),(619,12483526688),(621,930965972413156858389449736226),(625,7859263322892843270280),(630,175934343086110),(631,34456525915544701768908806),(632,13577181984602884276258),(636,450410545104248866),(639,30226244908204568443682832),(640,1035949424760234190),(641,1359921),(642,12765628834750780792858),(643,1837523629186359375),(644,17594266632214),(645,65289927079803932852248712),(648,21475328047),(652,202317388120111),(653,792311851387529059206137544738),(655,986406528109142130),(656,194620672491619),(657,194621209362531),(658,194621209395299),(659,175934343872542),(660,1666451723256750181),(664,927825089276420127),(665,129204898619527),(666,113809722318983),(668,8670793959146265657404),(669,8670793969592632918130),(670,1044962121572802695),(672,393248),(674,1058465773025591468),(682,134152969445490),(683,385056),(686,942168),(687,206723622002718),(688,1053944579668435079),(690,15638003880),(692,4243233075995502854223),(693,262173),(704,13208904686951492796474),(705,14698537165),(707,1359932),(708,102258473967645),(714,14228799602),(717,65894464024291018871464051),(718,111833681743350910123655184),(720,126454307012669),(722,16376283250),(723,16376021106),(724,134154512908402),(725,3691397142),(726,14094319730),(729,968389382498607239),(733,127005875363883),(734,16443408499),(735,16443146355),(736,16443408564),(738,7896138809287613046923),(740,47832447205401),(743,15503581319),(744,120410953384050),(748,432),(750,1035945575932575878),(752,14315123789751604543522),(753,2312442301262406305528384630046738),(756,15089887040847405711394),(758,3449143),(760,3514655),(761,3547451),(763,70730241089747271422132338),(765,401447),(767,13355960682153648021583),(770,3547423),(771,14499591230488700059682),(773,7505070978810781986970028349177906),(774,481935193277063238),(775,3187015),(777,3186983),(779,247605539200129040543652315146),(780,950332),(782,11878760480),(785,103916131229862),(786,3547439),(787,3186995),(788,3959808032),(792,413),(793,9663938590),(794,58639839069350577887559794),(796,117112015798416),(797,56524034345510701504708722),(798,32989308665882),(800,10469253151),(801,118211393142934),(805,720969),(807,3547457),(808,63228496011351),(809,1053958323832209555),(810,712777),(812,80273610948638),(815,1842027226665984034),(816,1950106471098531871),(818,1753161),(820,6936818044912748806259),(821,517963990430081053),(822,950360),(823,3514703),(827,202317320814639),(832,120408805367922),(833,127008022847623),(835,7158178972145177116786),(836,7600900817820719300686),(837,3514715),(841,1053922586415644778),(846,14497276099),(847,950376),(848,3449191),(849,115461271773298),(850,7181500496),(851,420),(853,3416427),(854,3481963),(855,65288746582760457151651976),(856,416),(859,428),(860,424),(861,1396163716932059167),(862,120410818691186),(863,203417369329714),(865,3449203),(866,1657453312712507422),(867,10551929453568162258970),(869,103367400792108542871592982),(872,842273746773524594),(873,8043753311868605218931),(874,14832803954),(875,396364600662482975),(878,8523377665534265466995),(879,777500097263769101223275757627),(881,1058466323318284403),(882,10551785325185745502233),(883,972895727415115923),(886,7718273084),(887,6567554351181762887706),(888,58829174079505),(889,990912325082046578),(891,120410953130098),(894,579422134970316159343226077299),(899,990905730965176473),(900,7181303856),(907,8634062628076712550547),(910,6899902034917157068915),(911,79172689879056),(912,986407080079450226),(917,134155117191282),(918,981902379061796978),(923,102816619503730),(924,1597554),(926,945858188544196722),(931,986407080079573106),(936,15435980888),(938,873778601320824946),(940,569518312461471699435135221875),(942,114363101438023),(955,8634004010904221769771),(959,819735405792378934),(964,127007486197895),(966,102816619225202),(969,981864992377716826),(972,32989308600346),(974,409860004838113311),(975,6899906522572792053874),(976,13825851536),(977,10403078258),(982,58639839069354977142194310),(983,7453326878971850571822),(984,107212852961311),(985,4026916896),(986,118210788794518),(988,517946946456313882),(989,990912328974811250),(990,1896078122265534502),(995,113257550340174),(1001,70730056608798486438461555),(1005,843864),(1011,842273747041992818),(1025,846779546565034098),(1026,58639802162356030840946826),(1027,481918149437284378),(1029,856725237389638826925274415130),(1033,6899902032168378056819),(1034,886435798775263908915116195919),(1044,321),(1047,852056),(1049,8634112118189757710366),(1053,118210050547826),(1055,63225878470678),(1056,196819561537571),(1059,70729761325728686972256298),(1060,6912868400),(1062,981863889644036127),(1064,8043618185727237677083),(1066,1612351895698726950),(1069,11812552750),(1072,115460667228248),(1073,206715971493976),(1074,8486484160886587252763),(1075,463919145969901590),(1076,1053955569616281631),(1077,11812519982),(1078,11677589535),(1079,13826023471),(1080,104580127140965141401460814),(1081,7785504827),(1082,3481959),(1083,8670951602728899829916),(1086,1441278886632980512),(1088,1777779),(1089,118211795427475),(1093,517963990832963606),(1094,972895731307700371),(1096,12684517483),(1097,15839617067),(1100,11142297321521979711530),(1102,1396146124410445865),(1105,21475221536),(1106,117657945956491),(1108,13960339527),(1111,202317387923503),(1112,517964540790104090),(1114,526977238139502632),(1117,13893157009),(1118,21475319856),(1121,202317387653161),(1128,941344690761965702),(1130,1548336),(1132,707150362641645626),(1133,1504317188130594886),(1134,3416379),(1136,837749804301860922),(1138,127008023109782),(1140,3481903),(1143,14765744323),(1144,12765664862997775466522),(1148,129204428857483),(1149,129206576603275),(1150,1040432131183337622),(1151,3416445),(1155,129208119345182),(1156,14430003350),(1159,71335294308881244779823264),(1160,15637799081),(1166,1053963273782313099),(1167,8486475169637500305608),(1169,127005875364010),(1170,8486484121853924925523),(1174,196819494158374),(1175,12618090910408166268998),(1176,1053905541636317214),(1179,391843406298734618),(1180,102816149790859),(1181,83568857112606),(1182,2028466291749516060052333485178886),(1183,842274297670213779),(1184,3481969),(1185,129206509232267),(1188,127007553347719),(1191,972895730300936330),(1192,7785504828),(1194,34458075469070690897117216),(1196,486447589735653418),(1199,104576031409769848825667615),(1200,8486484158686758821927),(1202,3039543),(1205,104576326629737570555781146),(1206,7018293144695921571928420030791706),(1212,3416435),(1214,129205167055002),(1215,7718404188),(1216,15771852939),(1218,1053962173196869770),(1222,3221479453),(1225,102816082665626),(1226,11745444009),(1228,491567),(1231,1058466323049865370),(1233,208914390679612),(1236,127007553347785),(1238,118211393167510),(1241,113259898847265),(1245,13208904702351903080478),(1246,96768768565387),(1252,8634112154473641828406),(1254,981897980947316763),(1257,114363102093451),(1258,206723622010910),(1260,1695939),(1262,9664077854),(1265,12483526717),(1268,12618036865563303231567),(1270,1035927976699158551),(1271,118211594494102),(1272,11409686577),(1273,1540347076943732758),(1281,21475098653),(1285,15772393674),(1297,21475270688),(1302,3547447),(1310,3514711),(1313,109415461453000495118254187),(1318,118761685926023),(1323,7158165463545855164550),(1327,120410483581133),(1332,990912328303599755),(1333,116010826260627),(1337,113262180384815),(1340,927843781712404511),(1342,202317119479885),(1344,927841588460568607),(1345,73752592536779443454320793),(1352,1842027227269890082),(1355,12765628834200219279389),(1358,21475319840),(1361,8043744286519219970071),(1365,127000640020519),(1379,824258249557745814),(1381,972895730301067417),(1384,1058466873409249419),(1386,208914927673436),(1387,15503794342),(1388,16443408573),(1394,1396214296614461471),(1395,119857237680263),(1400,21475319849),(1402,1711574588062597180),(1405,1053962173465305226),(1407,842273746773524627),(1408,968376736504135827),(1417,129207314809039),(1420,1058456975590146186),(1421,13893156939),(1423,1040445877025063113),(1426,127006881923177),(1428,1035927981598785670),(1440,114363102470279),(1446,1053962173465280650),(1447,8670951612624504479882),(1449,7674741838960152158348),(1450,118211392749703),(1454,15503769639),(1460,873796744135131270),(1472,1040432681274695830),(1474,7674750846159474008204),(1484,1396179110363324454),(1486,129205167014042),(1487,25233875048),(1488,203421664567378),(1494,1040450824827379878),(1495,1035947225669755014),(1496,13893189777),(1498,13825605679),(1502,12617969311018801094687),(1504,66498484158208914712928410),(1512,1040449175492542611),(1514,15503646895),(1519,224308023312483),(1522,8634062630277010899082),(1523,968374537145409671),(1530,96768768680071),(1531,127005338452103),(1533,129206173786287),(1535,121510666248348),(1536,15704367134),(1542,202317388111920),(1543,202317388111919),(1548,14020579417504619397136),(1551,15638143144),(1569,70730646931632093517660294),(1570,515045625596097268704669745178),(1571,15503524006),(1572,1062978717159375020),(1575,128658296356969),(1577,1058472370632253579),(1592,25233883239),(1595,990912328102273181),(1596,208914390679581),(1605,15772033194),(1609,968375087236792467),(1618,127001244287006),(1620,1396179110363324438),(1622,1040449175492280359),(1623,1053941280395296874),(1625,927840490828922958),(1635,101717040857265),(1636,1035926881885814886),(1640,1396163716931960863),(1650,126454038577185),(1653,118761685672083),(1655,1067467472507240593),(1658,128656685768782),(1660,15772115119),(1663,7969817691493806317718),(1668,128656685744175),(1669,1693482118187745386),(1670,1693479916211699770),(1671,968376736571383955),(1675,1035941170838364191),(1692,7158178974346951868550),(1693,127005875364008),(1698,166029410254886),(1712,7416487435122425118868),(1715,118211594076249),(1718,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc442bc8181020d 0x10fc2368143047e 0x94068818702ee 0x266204cc05d001a) (w 0xabc0c087630632 0x17404c891f1246 0xcac04983a28133 0x2640b0815d0582)) (q (w 0x11c0c3806502ee 0x61c09084fd00ca 0x440a3823b0856 0x201c53940478852) (w 0x248c1578d09023a 0x2407784a10712 0x5dc06481430622 0x23a049c02509fa))) (q (q (w 0xf608a8113007a 0x23e3b188070ee9 0x201c46c860d0fb1 0x126c1b1808f10d2) (w 0x4740048235087e 0xaec07e408f80d6 0x8344de832b0122 0x13f4064814b001a)) (q (w 0xaba048c0110476 0xf40678091011e 0xc4402e85770126 0x48c0a1814b047e) (w 0x240bb84fd0192 0x342158417004a 0x11c21481470476 0x6143dc403d8022)))) (q (q (q (w 0x11c2c48744808f 0x14c4f182b700d6 0x48201ec025007a 0x1f5c0c0823b1106) (w 0x11e00488e10ec6 0x94c157408f8632 0xcd412f82691732 0x17cc04782f503fe)) (q (w 0x18c42ec8647145a 0x3fa023c0470512 0x11ec11d8147111a 0x1a72047c4290012) (w 0x23e04782b50972 0x2415983530475 0x1aa048c03d011e 0xf4048808f008e))) (q (q (w 0x142c06188d0807b 0x12e4004817701d2 0x19640c18016808f 0x183404b8714811f) (w 0x12741b1838908aa 0x12e420b80090f6a 0x902048c39f0c72 0x4b418c8799068a)) (q (w 0x9413c81830e06 0x20a42934093807a 0xf601e80930133 0x24e65281830e29) (w 0x1c52061c26f0bc1 0x1e6435281ff0aee 0x1c0c389812d0aa6 0x99c13c84170306))))) (q (q (q (q (w 0x924210823f0972 0x10941f881430622 0x440a280c902ee 0x5540238009011e) (w 0x9401e84270316 0x12e4133841703c6 0xf601e84270316 0xfc4023c0f71359)) (q (w 0x12e428e822d0197 0x5dc23d818b02aa 0x4fc1f8864081a3 0xf40bb851d008e) (w 0x201a076c03d05aa 0x12e407640f78632 0x51c065851c81db 0x3b415a818704a2))) (q (q (w 0x32e01e817701a2 0x342c27282f3081d 0x1574252851d1a1a 0x1ac431888ff0d92) (w 0xea068c1770b62 0x12dc0a380ed80da 0x3fe00c851d01fb 0x26cc012800901a2)) (q (w 0x62c0c38177007a 0x3fa068c0cb056a 0xf406580250012 0xad40c5818702ee) (w 0x13942be897e81ff 0x1574252851d121e 0x940bb80d101fe 0x1512068c0cb007a)))) (q (q (q (w 0x43a07fc90f19de 0x26c0f28065043e 0x25607f809d012a 0x21b204dc07b1831) (w 0x264047809b042e 0x1d6407780950916 0x1ac41ce88ff0252 0x8b41aa8bff0da6)) (q (w 0x1474272831f0a02 0x240bb847b0972 0x344065803d004a 0x6425c851c812b) (w 0x5dc06580d1012a 0x4fa04ac03d004a 0x6436e83870c82 0xf401281770a3a))) (q (q (w 0x25423d822d04ce 0x9204ac4b9004b 0xad40c3818b01fa 0x240bb803d012a) (w 0x31c193815a804b 0x12e434e808c807b 0x1abc0f781ac811b 0x5dc036808d0252)) (q (w 0x6b2036c4b90012 0xc9c03682430d3a 0x12e4012800902ee 0x2363d8876680db) (w 0x6b407482970205 0x240bb806d011a 0xfc2036c4b9004a 0x147408980bf007e)))))) (q (q (q (q (q (w 0x8ec05d80bd0162 0x5dc0748883093a 0x12e423d822d004a 0xc1c4488cae807f) (w 0x4440d180630572 0x11ec116803f0356 0x1b425c80250012 0x8b401f81a880db)) (q (w 0x12e4004847b00da 0x554022808e807f 0x240bb84b9007e 0x8ec24a851c807f) (w 0x11624e844d0882 0x126c28e815916a5 0xc241888045016e 0x5dc012813119d6))) (q (q (w 0xfc0c3818b056a 0x11e42d7861880db 0x2dc03685150476 0xc2418880450156) (w 0x5dc012813119d6 0xfc0c3818b056a 0x1b60c08658808b 0x12dc0a3851701d9)) (q (w 0x62c090806d008a 0x5dc01f82b5030e 0x32411d403f8012 0x116008814b0a3a) (w 0x11428a8b8507e1 0x940bb813500ca 0x11625c803f0022 0x120a036c2130f41)))) (q (q (q (w 0x57402c89f11092 0x109c0a2818b0192 0x5dc1f8851d082e 0x5f418240598022) (w 0x61c0aa80c5031a 0x99c023805900a6 0xa940c54047807e 0x12cc2898147030e)) (q (w 0x440bb80470972 0x109c0aa4047807e 0x94023813513a6 0x15f407d4047807e) (w 0x9fc036830e80b3 0x236035806d8b56 0xe5c1cf8acb019e 0x62c25c803f004a))) (q (q (w 0x9c40484095808e 0x1ac0368241019e 0x9e4245818b001a 0x18e404a811b14d2) (w 0x9428a8011008e 0x3bc67f406d807e 0xc44194800f00da 0x46c1f9803d02c2)) (q (w 0x5dc28a8639012a 0x9409a80470022 0x3e0c584b9007e 0x1d6406780ef0119) (w 0x80c28e8019070e 0x5dc0c584b9001e 0x11c00680110012 0x2601f8025026a))))) (q (q (q (q (w 0x8c44bf81f71801 0x23540b0400d89ca 0x2bc1578269001a 0x11403281210302) (w 0x940bb81350012 0xfba004c047007e 0x31419280350562 0x2601f800900a6)) (q (w 0x240bb84e308a1 0x114c307836e801b 0x4610582ae801f 0xaba00cc993055d) (w 0x25f415740258b9e 0xf631482ae806b 0xda01fcbfb055d 0x1160ed8b810342))) (q (q (w 0x15a2023c1791a75 0x24c43b687750866 0xd2428e406d8ed6 0x24bc20584a502ce) (w 0x10cc35b8a3d02ee 0x2461f8851c811b 0x19ac0f080270e85 0x1b1c4b640958632)) (q (w 0x26e18b82e08133 0x1a6204ec0e30215 0x29f42928105079a 0x142406780448157) (w 0x8c067841c8163 0x1f6205bc12d0632 0x311420940bf953a 0x1e7405b82ae818f)))) (q (q (q (w 0x1dc15684ee816f 0xb8428485ab00ea 0x1de02382ae80eb 0x32e3ec80c9810e) (w 0x132428440b7816e 0xf340e2837112fe 0x198c2ac858f0b1a 0xeec2e381a70bc2)) (q (w 0x15742d883211522 0x9b413786c90102 0x150431882e10cde 0x1e043ec87bf0d6e) (w 0x7e415840d18fbe 0x34409683190f72 0x1f7205bc537016e 0x2de05b80d18862))) (q (q (w 0x19f2074c04703f9 0x10cc071849303ea 0x104c0db836300aa 0x1efc0f48703084e) (w 0x252076c0b701d2 0x4b40db80550866 0x25607480b701da 0x1f240db8aa30781)) (q (w 0x2dc07480950fba 0x174c1f58058812b 0x18c43cc86db03fe 0xf441b5892e80b3) (w 0xf7c2908699079a 0xd9432883bb080e 0x1adc51e868b0b62 0x10cc3ef87810fb2))))))) (q (q (q (q (q (q (w 0x7c253800e816f 0x21c205888b0722 0x1adc34584d107ba 0x5b4007c8b10866) (w 0x14a400fc047055e 0x2dc09686b112f2 0x14dc04a800900aa 0x3b4064880881db)) (q (w 0x38c41f80b681db 0x1f7205bc00900aa 0x1ac07180b7107e 0x2402a853701da) (w 0x14dc00f40b7812a 0x1c9200fc00900aa 0x3b63eb870306fe 0x7a077c24702ee))) (q (q (w 0x2435889790a52 0x60405b80ef025a 0x167200fc0950306 0x2402a8ca912ca) (w 0x242077c06b0512 0x31c20984a506ea 0x4b4077842705aa 0x1ac071838f01da)) (q (w 0x1540bb8433003e 0x240c0817d0306 0x7e05b83fd012a 0xfbc13c837f0e5d) (w 0x60405b801f0fe6 0x15200fc09502ee 0x8e01180e3036e 0x1212048cbd5055d)))) (q (q (q (w 0xe9c223869b0a46 0x67404282390762 0x1aac2ec864f0102 0x193c06880bf0d62) (w 0x7c29b80970bb2 0x7f41e585d8812b 0x14ac2968592816f 0x34600f8096818f)) (q (w 0xe9c02a85e30d75 0x1c0c5d883ab036e 0x7a4516826d04de 0x1efc2ec854105c2) (w 0x25400f87df0f02 0x26c3a140ef816e 0x2540778023004e 0x23945514023816e))) (q (q (w 0x1f743e48293019e 0x8e04a80b70046 0x2563ec8bd510d9 0x4b418c85bb0f31) (w 0x2294311832c8137 0x114244805d00ca 0x76c12d821f1246 0x17604d8094808b)) (q (w 0x17415780f710d1 0x7c04a812d012e 0x25c022886c80bb 0x5dc02e880904f2) (w 0x8c00f80530012 0x6f45e884ca80bb 0x38c2d58cd104fe 0x1764516805500d6))))) (q (q (q (q (w 0x7c011805d0012 0x6f428188bc80bb 0xac47e406599a2 0x16bc157827f0b52) (w 0xc644a888070c7a 0x60c13c8715025a 0xec02d83d4812b 0xdfc128841106ea)) (q (w 0x109c16a89491176 0x5dc06880ed012a 0x6040c1801f00a6 0x1aa01dc05d0046) (w 0x28b4327805500ca 0x5dc07680090bb2 0xec0c0818300a6 0x7e00f802300ba))) (q (q (w 0x2da42a4898107f1 0xcfc1a0812505b2 0xee3c4816e8047 0x139427b89e30dd9) (w 0x32c023803c80b7 0x2a422c823a807b 0x1a6c339851d0a42 0x278c32f870302f6)) (q (w 0x16c425286c30642 0x1a9c170854103d2 0x1e043ec805b0aba 0x7c09984c10fbe) (w 0x16e23d85370ace 0x278c08f81e10215 0x10c402d405d818a 0xe145800280b7)))) (q (q (q (w 0x135c28485ab0292 0x1e043ec87bf01c6 0x38c41f40658982 0x154032805d03f2) (w 0xf600f803d00b6 0x13cc50580710b29 0xcbc0d78c4880b7 0x77c2a78ad7188e)) (q (w 0x8c58c80630786 0xd4402ecbd50d02 0x4cc011868100b6 0x1cf2011c03d003e) (w 0x19635e84430f46 0x14740fa84a50465 0x8ec17089e302f6 0x1f643df807b0e06))) (q (q (w 0x135c149802680e3 0x10bc227805b00e2 0x15404e80650b2a 0x4cc01e8023016a) (w 0x9f458f4023803e 0x8c1e4803b078e 0x122a011c01f0266 0x6d201ec0230192)) (q (w 0x8ec222806301d6 0x2b44107851d0856 0x3244d9405b89ee 0x3140bb803d00b6) (w 0x24371817d0266 0x13a01ec01f0046 0x105c08685c71556 0x147436485ed0b62)))))) (q (q (q (q (q (w 0x83c31886a70516 0x1e043ec87250b56 0x6040bb85670982 0x15403580e30dc6) (w 0x31427b803d0012 0x8c00f817d0266 0xf403580e3107e 0xf6011800900aa)) (q (w 0x13dc01e83c90075 0x7c011817d018a 0xf6099805c8077 0x17b41b18b5d19a1) (w 0x27403586a70816 0x1cf4217800900aa 0x13dc3798ad1007a 0x7c011817d018a))) (q (q (w 0xbec11b40238076 0x87a01dc13709be 0xa4a01ec92300c2 0x14440e6404f81c6) (w 0x1784339861300ce 0x904136826f0cbe 0x1adc51e86310c8e 0x65c6a2405b8632)) (q (w 0x13d424b824e80bb 0x278c43e406189e6 0x196318864709ee 0x2c408e803d09c1) (w 0x18a453c403d83b6 0x8c032803d055e 0x1ddc1124065803e 0x19e5398169010e)))) (q (q (q (w 0x1064038c8c303f5 0x9a433b857f012b 0x1acc3ef87d90fca 0x8ec5da409b8c62) (w 0x19c0de81c0813b 0x1940048bd5055e 0x13dc1a740658046 0x22bc2bf871480cf)) (q (w 0x60c0338417084e 0xabc31886b3048e 0x7c01180e9008e 0x26a41e3404780ca) (w 0x11c032873904fa 0x228c1574047803e 0x11c318803d0c8e 0x144201ec01f0046))) (q (q (w 0x2f5432382af0632 0x60c0c080ed0c62 0x19401e8177048e 0x1e0400187d8807b) (w 0x52441f85ab0a12 0x11e4f1806e8007 0x112c01d823b002d 0x147424e8379087a)) (q (w 0x242425c86830942 0x38c2328055031e 0xabc00181e9019e 0x11c27b81f90aae) (w 0x130431886470472 0xe01e8023003e 0x840e68001051d 0x9bc2f086130c4e))))) (q (q (q (q (w 0xcdc4aa8a230646 0x1e043df8a790a82 0x17b400185370fbe 0xf431886470d4e) (w 0x119425c87468003 0x13c1498055019e 0xc00084d7004e 0x1eea000c03d003e)) (q (w 0x9c26b400386c2 0x1762010c03d002f 0x4103805503ea 0x184001403b8042) (w 0x294044400384ce 0x1d42d5801d0096 0x1e044aa824b0a12 0xa4c07183fd0fbe))) (q (q (w 0x84001805501c6 0x400f803b0e72 0xe1ca82ae8003 0x43404d8021837a) (w 0x16ac41f85ed0336 0x2403580550d4e 0x1574252818c8077 0xec41f87030e4a)) (q (w 0x5f40c080c509ee 0x2402a80e30306 0x8c000803d00d6 0x236417d403b803e) (w 0x173c10784bf11c2 0x26c11d82af0406 0x5dc26087030e4a 0x122c387805a808f)))) (q (q (q (w 0x1592027c00900aa 0x10bc2a685a90536 0xb9c36b8bbd06c6 0x13c11d8203094a) (w 0x33440de80470502 0x28f42f6819b04fe 0x10c35b86a70b56 0x1bcc07184c10a6e)) (q (w 0x14c27b81810306 0x154035803b0e72 0x7c00081770012 0x23a021c023007a) (w 0x147421380f904f6 0xec02984f70de6 0x8c01e817700d6 0x10c02b80010306))) (q (q (w 0x6c4238401f803e 0x153421785650b52 0x6f45d68333177a 0x28f42f6827f19a2) (w 0x38c35b86a70b56 0x10c00f8047894a 0x2402a806b0076 0x24b2000c03d0002)) (q (w 0x1a8432183630442 0xe9c044401f8d4e 0x2d3420a80490756 0xb2a01dc3fd048a) (w 0x313c2cb403d8bf6 0x16c423a87e28087 0x29a027c0010862 0xa5401b405b82e6)))))))) (q (q (q (q (q (q (q (w 0x3cc0ec8be705c6 0x2b1a032c2af00c3 0x1244c24067852a 0xec04485dd0716) (w 0xee1fe82450ac2 0x19ca024c0610a75 0x2382030c439088e 0x15c22480b90b66)) (q (w 0x2262b082ae80eb 0x150429285fb0a7d 0x1a8404284cf0d32 0x1f8c3ee85530d4e) (w 0x23e21885670f02 0x155c12f88f9055d 0x7c07888e10a82 0x27343f1809b9ada))) (q (q (w 0xaba047c431011e 0x142404380cf0092 0x126000804f011e 0x10c43f1809b0fb1) (w 0x133a024c0010092 0x9bc4aa81a70392 0x1e043f187dd0646 0x150454e83370fbe)) (q (w 0x18c43238a2310a2 0x71419180c2811f 0x1e043df8541066e 0x18c43238a230fbe) (w 0x18c43238081153a 0x124027808f0a12 0xd7c208409b8002 0x1c9425a811b077e)))) (q (q (q (w 0x190c1b987bf01a6 0x26c05f8a9d019e 0x18c4323808f0a12 0x13c00087390092) (w 0x16042a980aa8093 0x1acc3ef87e306d2 0x1adc51e86310d92 0x2a7402a86a70d42)) (q (w 0x18c4323804f0ace 0x169a047c0010092 0x18c1508d0d0b5e 0x1ce431886c90a66) (w 0x2a7404dc1fd18a6 0x18c4323808f139a 0x23e02780010092 0x21c15785330a75))) (q (q (w 0x1f62053c509019e 0x23c21880a70136 0x23e0008049009e 0x1aec09581c909dd) (w 0x1f743df86c719a2 0x26e02780010fc6 0x17b4511808f153a 0x1adc35386470be2)) (q (w 0x12602480550c62 0x2564136826f0c2d 0xff453c857f181a 0x1acc3f287e30fbe) (w 0x4ac31886471446 0x105c521408f8fba 0x1644054c25f055e 0x15fc2a98c0d181e))))) (q (q (q (q (w 0x1f943f1808f139a 0x182047c6310d66 0x14141d384d109ce 0x6c34580810762) (w 0x1f62030c5090d6e 0x14240678061003e 0x1f9435886ab011e 0x43c087e30fba)) (q (w 0x10c423d804f0092 0x1862238506803f 0x1f7c24382c5010a 0x23e093812b0f02) (w 0x9c430b83310e05 0x303c606826d04de 0x4ac04789cd0afe 0x288c3ee87df0d66))) (q (q (w 0x182047c6310c8e 0x1f7c2438081058a 0x9c401d40618f02 0x15fc6078c0d055e) (w 0x36c07080610fb2 0x1f743f2808f0a12 0x1acc02a87810fc6 0x1ac435584310c62)) (q (w 0xee0248001003e 0x15454e8a230135 0x191c2f885ed003e 0xec31886b70d4e) (w 0x119c27b84d6803f 0x126260805a8077 0x13dc47089e30a71 0xf244cf84e1089e)))) (q (q (q (w 0x14d4381405b80ae 0xabc06a80790e4a 0x23842ca8561085e 0x15c02d86810d7a) (w 0xec02a80490fb2 0x1e04027801f023a 0x435b8a3d0fc6 0xe2453980648077)) (q (w 0xb4c4f784a300ea 0x11a40a240498892 0x1f641e48b130bba 0x33c0248739014e) (w 0x9842a0405b8a12 0x18c43238a2300fe 0x141c52187d880c3 0x16dc12f865f082e))) (q (q (w 0x154c34f8c0d0d4a 0x1f9403082af0afe 0x12402a80db00b6 0x288c01d8509019e) (w 0x1ac432386b30d56 0x1f7c00f804f0c62 0x10c400087e30f02 0x13c05a801e8077)) (q (w 0x70c2f140498076 0x16ac2f68323014a 0x15407186a705c2 0x1e043ef804f0092) (w 0xec3df80010fc6 0x1c9202dc5090093 0x33c06987470972 0x1efc00f804f00b6)))))) (q (q (q (q (q (w 0x24dc02a401f8076 0x1efc024801f009f 0xf9200fc4310076 0x219436587dd0632) (w 0x27340bf84a9094e 0x1b6c0be805502ce 0x14a435b8a3d0c62 0xee00486a70d86)) (q (w 0x20dc18c85b100b1 0x1f8c412892512be 0x2435b868b00aa 0x54c000801f0076) (w 0x203a01dc6310d92 0xee000803b02ca 0x232024c169003d 0x209421388f10eba))) (q (q (w 0x54c0048055057e 0x1b24345803b0092 0x7c00086310d6e 0x219c254893c8077) (w 0x13440b680850102 0xeb202cc00900aa 0x13144f4840b0952 0x101c27484e700b2)) (q (w 0xda435b868b147a 0x24b202cc00900aa 0x12a423f893d003a 0x16e0048664803b) (w 0x146a030c5b915e9 0x13a427380610caa 0xc6416d827f0dde 0x191c36486db0be6)))) (q (q (q (w 0x209443286310bb2 0x1543f1882b0f36 0x7c01d80010012 0x1540b6886680cb) (w 0xc7416d40758012 0x7403a407f8632 0x2402a8a7d0766 0x154c42086310d66)) (q (w 0x130c0c486a70d42 0x1f6200ec6b70d16 0x17cc358801d00fe 0xec03280490bb2) (w 0x18428d401d803e 0x1f6c3ec84a90632 0x7427484e700b2 0x1b6c364864700aa))) (q (q (w 0x154c42080490c62 0x2435386a100ca 0x14bc638401d803e 0x18c4364801d00b3) (w 0x1b5c146401d80ca 0x8ac03083670952 0xc6457882db09f2 0x191c0c4843501da)) (q (w 0x17cc31886db0d92 0x1a842a988410bb2 0x17342e340758d4e 0x1f6c25484ff0b22) (w 0x5dc03a84e909ce 0x1acc0c0818300aa 0xff400486310d92 0x12400e80590aa6))))) (q (q (q (q (w 0x1b24032803b00a6 0x1f6a00ec01f0c62 0x29f427c849908be 0x154c31886b300b6) (w 0x1641bf880880b3 0x1e4441082790e5e 0x5dc00e87dd0fe6 0xec029818102fa)) (q (w 0x20da00ec065003e 0x1bc3cc857d1126 0x1b6c3f183190ba6 0x1242d880010c62) (w 0x18c436485b118e2 0x8ec25282028077 0x137c2178443091e 0x1540bb811d02ce))) (q (q (w 0x22f2024c4f70012 0x18c4323805988e6 0x12418c879903fe 0x1adc51e87e3057e) (w 0x7c0be80c50002 0xee00e803b0266 0x10bc10188db09b9 0x13dc2488493094a)) (q (w 0x1540bb836902da 0x1adc51e866f0012 0x1e640ff80588093 0x5a402487d90632) (w 0x31431886470076 0xee00e801f02fa 0x109c0c68a5f041d 0x13dc15f87fd19ca)))) (q (q (q (w 0x1c52024c17d018a 0x218a02cc70310e6 0x1642138203094a 0x1b240bb83b90b62) (w 0x16606280090c62 0x110c2e385af0dbd 0x1c1c2a983190236 0x1b240bb818b0e06)) (q (w 0x4cc2ec85f30c62 0xbc4101405b89ee 0x1642c1805b084e 0x5dc062803b0092) (w 0x7c0be81830002 0x106449e4001803a 0x2c94417401d8836 0xd0c2b6401f837a))) (q (q (w 0x1660e782ae8077 0xaba02dc215055d 0x774157406583b2 0x1fe12e82ae80eb) (w 0xaba047c213055d 0x9d4157409b83a6 0x29e13982ae814b 0xaba055c939055d)) (q (w 0x91432940b1932a 0x2de59482ae816b 0xaba05cc71d055d 0x2d3c15740bf83a2) (w 0x3265f382ae8187 0xaba065c911055d 0x250c15740d197ea 0x3563d682ae81a7))))))) (q (q (q (q (q (q (w 0xaba06dc635055d 0x91410e40e1876a 0x3b634182ae81d3 0xaba077c53d055d) (w 0x9143e940f1832a 0x3e640282ae81ef 0xaba07dc1bb055d 0x2fdc15740fd90ee)) (q (w 0x40e2e282ae81ff 0xaba082c301055d 0x100415740af815e 0x44613582ae821f) (w 0xaba089ccf9055d 0x1041574115850e 0x46622d82ae8083 0xaba01bc037055d))) (q (q (w 0x114157411f8a66 0x4860048054808b 0x1d8a00fc363003d 0x49e00081238862) (w 0x18426a81cb0a35 0x1b2413784f913aa 0x12a44a088ff0c8e 0x1ac43188241094e)) (q (w 0x1d6c2a987db0d72 0x4a618c87730ede 0x43b181270242 0x4b60de807e8257) (w 0x21aa099c4810d7d 0x8c0914137837a 0xc5402841238256 0x73430a846f0c0e)))) (q (q (q (w 0x3742ad85b5021a 0x19b446e8a2d01ca 0x1ac42ec85ab105e 0x25e409940518512) (w 0x48435885ab00a2 0x1d8c144876f0eb6 0x48c09580230a6e 0xf44025837680a3)) (q (w 0x2e6444e81a7049a 0x39406e83150626 0x16ac0908241145a 0x155c13482890bb2) (w 0x8c3b1875b0ede 0x107a025c0510256 0x12c483405183d6 0xb42011c12b0046))) (q (q (w 0x113c2d6404b825a 0x396000876281bb 0x12aa02ec19900b9 0x192c22b401f803e) (w 0x118c45a8437079a 0x9b44a8865f034e 0xc6403089a30a6e 0x1dbc09484ed15e2)) (q (w 0x39400087750eb6 0x191c35888ff0d56 0x49c09086310d92 0x139427c40238046) (w 0x28b400f80d6821b 0x7e35b8a3d0bb2 0x5a06bcc8b10b5 0x1b242af40178046))))) (q (q (q (q (w 0x12b2091c0010c62 0x1b6c030826d04de 0x11f432785f30d92 0x27c2ec86310632) (w 0x43aa87630ede 0x8c091873901a6 0x5e00b811f0ace 0x48407280010251)) (q (w 0x8c0854017802e 0x1a9435580a8813f 0x1ac42a9847d1802 0x43b187750ee6) (w 0x187442d40a9802e 0x154c4ee86c481a7 0xe34086851c8217 0x109c45d838b175e))) (q (q (w 0x1dbc31886b30216 0x39400087730eb6 0x5dc004806b0112 0x5e01180170152) (w 0x5e00b8091013d 0x4044c26909d9 0x5e00b86310c8e 0x1b1204fc3af0ad9)) (q (w 0x9540d940a98aa6 0x131c3e3869e81cb 0x43635c88750aa6 0x241c011807700d5) (w 0x22409380010256 0x47e00086310c8e 0x5dc03b804500a5 0x49c004802300d6)))) (q (q (q (w 0x47c31886470112 0x1dd2011c12b0002 0x277437c811f0de2 0x400b87690046) (w 0xfa00bc2ef0003 0x2011c0010792 0xd4000403f8226 0x1b246278b9e806b)) (q (w 0xa9c5f240458c62 0x4132830f0172 0x1ab42bf803a80ef 0x139463c403b8d72) (w 0x44e14880008113 0x208fc2970001 0xc9c00041238532 0x4a61088000824f))) (q (q (w 0x2095c2190001 0x1a1c000405b80b6 0x4ce09e8000825b 0x209dc13b0001) (w 0xc0c00041398272 0x4fe17f8000827b 0x209ac1350001 0xc1c00041318262)) (q (w 0x51e18580008287 0x20a4c30d0001 0xc3c000414b8612 0x55e14f800082a7) (w 0x2008c0110001 0xa74000408f811e 0x56e17e800082b3 0x23620aec3290001)))))) (q (q (q (q (q (w 0x24fc0004161802e 0x2ae055800082c7 0x20b2c6a30001 0x2d400041678da2) (w 0x5be5ce8000816b 0x81205cc0b90001 0x30c0004017802e 0x6600c80008187)) (q (w 0x20b9caff0001 0x1ebc0004179850a 0x5fe2aa800082f7 0x20c2c7370001) (w 0x343c00041898412 0x6563c680008323 0x20cbc79f0001 0x1a2400040d581aa))) (q (q (w 0x36e06d80008337 0x2070c0e10001 0x3dc00040e981d2 0x67663b800081ef) (w 0x20d0cb010001 0x3e400041a38fce 0x696334800081f3 0x207ec0fd0001)) (q (w 0x1c5c00040ad815a 0x6ae1ff8000834f 0x20d7c8030001 0x41400041b183da) (w 0x6d62118000820b 0x20dbc63b0001 0x2bc00041bb9026 0x70641d8000815f)))) (q (q (q (w 0x2088c1110001 0x22c00041c38e5a 0x71615180008117 0x20e4c2650001) (w 0x1040004115822a 0x72e17680008083 0x20e6c2c30001 0x46400041cf8876)) (q (w 0x74669c80008233 0x2097c12f0001 0x2c407d40018402 0x28c4e485a28163) (w 0x2c2050c0d90142 0x37200cc1c90032 0x17da051c041025a 0x342058c125027a))) (q (q (w 0xb741a340d9814a 0x376224851f0dee 0x3742e086d51239 0x37637b872b0892) (w 0x1fa07dcd6d0115 0x1874082412580ca 0x4160a181530622 0x6460d081b50321)) (q (w 0x253a0d0c3b710d5 0x1f3a0e4c02f0b36 0x1f3a0e9c8550596 0xc440a341d98446) (w 0x1040e08c4283b7 0x7045aa804083bb 0x7861b184ae83bf 0x7220f1c9810185))))) (q (q (q (q (w 0x33c3ac807f000a 0x181404c850900aa 0x1635b868b0bb2 0x78c0e4c8151011) (w 0x2e406141e58866 0x33d40b540c383c6 0xf6516803c82d7 0x310a070c0d101c1)) (q (w 0x4c40d641e981f6 0x57419d41eb826a 0x1120d5c1ab024e 0x8c01dc1ff0076) (w 0xec0dd41ed816e 0xee01181ed000e 0x16c020844b17c9 0x7be188833683db))) (q (q (w 0x18c405e86470296 0x2e402d804117ca 0xd403b40bd8076 0x52a03bc03b017a) (w 0x11403783111742 0x2f9421786a70d86 0x1dc00381bb00b6 0x46a01dc0b90076)) (q (w 0x160c03bc1451682 0x1af402b80190146 0x2f635e85d08173 0xec00c808f0145) (w 0x46e56c85a68147 0x6ee01d86bd0296 0x48c19d840301a1 0xec05180110376)))) (q (q (q (w 0x88c3ba403b8032 0x1bc02240a38ee6 0x34601a814b0622 0x6ee4128223104d) (w 0x1140ec803d0a81 0x17640ff80d104fe 0x211a01ac019006a 0xd40ee403d82f6)) (q (w 0x34601d805b011e 0x9c3a183250671 0x34420181a082f7 0x34602d803b011e) (w 0x1f2209bc1370cc1 0x15409b803d807a 0xf5c0ff80410382 0x46a0eec08f00b6))) (q (q (w 0x10fc07081f182b6 0x176406881dd05ba 0x176201ac03b006a 0xd401e8055026e) (w 0xec06883d703fe 0x256201ac08f00b6 0x1dd43b4876d1802 0xf42018034807b)) (q (w 0x16c0ff803b01a2 0x1d0c54b87c4806b 0xee3e480270fa2 0x1f4201ac0350031) (w 0x45c24f40d183b2 0x119402a84b90702 0x17c428480cf0d8e 0x34405180e18d6e))))))))) (q (q (q (q (q (q (q (q (w 0xd408e813b0082 0x10208bc05b03fe 0x2d3425c83810dce 0x1b1c067846500aa) (w 0x17c4047811d0a12 0x7fc02d80d10d6e 0x7fc01a81170146 0x88c389411780b6)) (q (w 0x138c52641378e2a 0x4dc01981930506 0x1ec06784650972 0x28c36380550a12) (w 0x1adc2f880d102d6 0x4e409d80410067 0x45c01a81ff023a 0x8840e9413780b6))) (q (q (w 0x6ec0b58045047a 0x1a2c43a85d9145a 0x1ae4356811d0d6e 0x7fc02d8117026e) (w 0x21543e84117806a 0x1fc07081bd0f9e 0x2de35c8875016e 0x1acc05b80a90ee5)) (q (w 0x47442d825f0c62 0x2a601a811701ae 0x30205bc06f0fa1 0x2dc0a7814d0dca) (w 0x5c2fc82270452 0xcc0cc804d08c2 0x7bc0d282ab035a 0x47428480a10036)))) (q (q (q (w 0x17f4323813b0266 0x1b0c35b85f10c62 0x45c06b80a90d4e 0x157c01a8139018a) (w 0x43a00bc6310d92 0x6e00b8117007e 0x15424e80bb0009 0x1adc34585f10132)) (q (w 0x4740618509019e 0x142402a84650972 0xd408e80990076 0x1adc34585f1022e) (w 0x157c00b801b0186 0x310a002c6310d92 0x474363802715ce 0x1da00bc0550222))) (q (q (w 0x4ec2c1804108d6 0x6e01a8005027a 0x142400b80cf03bd 0x5e35b85f1023a) (w 0x15b41d58bb10c65 0x6c00b87751802 0x7fc00286b90d5a 0x5ea00bc03f006a)) (q (w 0x18cc2ec80e10c9e 0x4b403f802f1176 0x216c12f83bd0286 0x4440028035023a) (w 0x5c01f810f002e 0x6e3638a80802f 0x5d404181930599 0x1cea00dc0550036))))) (q (q (q (q (w 0x97c0bd40339406 0x6e01986c70036 0x1adc2ec85f10c9e 0x44058804100aa) (w 0x5c01f8005023a 0xd409d81330272 0x193c071817a8067 0x216c12f85d90a12)) (q (w 0x3740198055023a 0xce01a8005007e 0x4e4019856b0e75 0xaf415c4033806a) (w 0x12e43da818f0052 0xa628480cf08ca 0x1da43b682a909a1 0x10421780270052))) (q (q (w 0x1a2c0e085ad0282 0x4f4047811d0d6e 0x17c4363803a804f 0xa602a86b70d16) (w 0x9c01481ff0079 0x5c01f8033000a 0x50a013c035023a 0xbc03f404d8236)) (q (w 0x331c42d402f81b6 0x2b9c06683891ac2 0x134091813f005e 0xec23287b5096a) (w 0x1adc3458509019e 0xcc0138035023a 0x1401f81c1002e 0x16942d789d4804f)))) (q (q (q (w 0x1db415484d1085e 0x1a2c00280270ed2 0xcc31886c90d6e 0x5c01f8035023a) (w 0xa411089ba800b 0xcc35c8875000a 0xd408e8017007e 0x5e09c8052800b)) (q (w 0x48405181cf00dd 0x7fc4488146804f 0x1142ec8a2d004e 0x784249402f80d6) (w 0x1adc0718433147a 0x1ac09080a30376 0xfc017403383fe 0x13640c6402f800a))) (q (q (w 0x61c0aa820f1762 0x43a01ac5830272 0xfc01780350066 0x11dc2ca4033800a) (w 0x62c006815f0b4a 0x7cc052802d07e2 0x68419d8b4d15f6 0x132c3aa812302b6)) (q (w 0x2e40088053038a 0xfc00481770032 0x3601980050222 0x4c4265813d021d) (w 0xcc00680530272 0x3601f80050012 0x3140aa817d015d 0x1014407402d8272)))))) (q (q (q (q (q (w 0x114281810d0e12 0x38c2058cd1037a 0x474016880b03ca 0x1a2c5168875005e) (w 0x2435b85d90d72 0x34002806b0242 0x2f041e9402f807e 0x67400c808f03e2)) (q (w 0x14c0bb86bd09ee 0x14017803f001a 0x1dcc057810a801b 0x71457284ca8067) (w 0x18c451686b30066 0x484004800d0bb2 0xbc01f800500d6 0x9fc09e804a801b))) (q (q (w 0x1acc01980e30996 0x4c42ec8631145a 0xbc00680530272 0x24090806b007e) (w 0x1b43b44005800a 0xd9441b400d8ee6 0xbe0dd816b0d96 0x332465785ff1965)) (q (w 0xec408440138026 0x96201ac8b111e2 0x35201dc13b0266 0x12e00280fb058e) (w 0x72c02c802b02e5 0x12c05182470356 0x7440a981ff0082 0x3ec01f805701aa)))) (q (q (q (w 0xae00283fd0362 0x2407d808f1885 0xfc015804b0032 0x16c41b6402b800a) (w 0x2f94064842f04fe 0x1405e808f03da 0x16616381468097 0xb92025c0090096)) (q (w 0x7440d38a6b036a 0x2f9400880050082 0x1b6015803f011e 0x1b400386fd0329) (w 0xac0258005011e 0x3e2025c019007e 0x3240798113006e 0x10201bc00500ca))) (q (q (w 0x23c00880370322 0x5b40174037800a 0xbe35b8a3d0242 0x52c0e181ff058e) (w 0x1674385406d800a 0x70c036800c80df 0x14015804b006e 0x364037406d807e)) (q (w 0x1b413f817903a2 0x5ac35386c300f6 0x23c01b81c3001a 0xfc01581ff0022) (w 0x16201bc04b000a 0x29c0bc40598012 0x1940e8406d814a 0x1bc03680ab04ae))))) (q (q (q (q (w 0x54c13f860b00f6 0x1a9c3618059001a 0xac02580370346 0x295a006c005007e) (w 0xb92015c0c91926 0x1940168509019e 0x4f408e813b0082 0x140ff80a3001a)) (q (w 0x359c3a84037807e 0xac02082d70176 0x23c00280c901e2 0x12015c00d027a) (w 0x12e047803f03d2 0x16606283250561 0x4c4020806505c9 0xbc28480cf00b2))) (q (q (w 0xdc0dd802b0096 0x4f40ff811d0146 0xae01f8005001a 0xac0ca87a3032d) (w 0xae006808f000a 0x34016802f820a 0xd8c49685a0806f 0x67c02f8135082a)) (q (w 0x12e0de800501f6 0xbc00481031885 0xfc002800d01f6 0xe40c54059806e) (w 0x57400981a9017e 0xfc0028151024e 0x3409a813102ee 0xcc0be80c50286)))) (q (q (q (w 0xac01b8059005e 0x1ae435686310d66 0x240694013807e 0x1fc0e8804b0206) (w 0x21d4015800d01f6 0x1400981590d72 0xce2d88832805f 0x21c401a84bd1039)) (q (w 0x4d406287590392 0x33c09281d10266 0x1a2c015811d0a12 0x56435c88750d6e) (w 0x9fc019802f001a 0xce002803f0026 0x48401681e50d7d 0x9fc01780330012))) (q (q (w 0x1a9c43a86c30026 0x132006c00d0d72 0x14006815708d6 0xb1c0a540058056) (w 0x4640be838e801b 0xcec04d80028027 0x4400281890007 0x15400683fd0026)) (q (w 0x102009c005040e 0x4e002801304f6 0x4c13d81c50081 0x940204013800a) (w 0x3342015c005004b 0x240028107195a 0x28b418880ad0242 0x34035814b0bb2))))))) (q (q (q (q (q (q (w 0x1e009802b000e 0xcec04d83110b0d 0x440a58053024e 0x54c003800d000a) (w 0xac08f8002800f 0x640038011000a 0x1e27588b08007 0xc9405b400d8eda)) (q (w 0x36062800d126e 0x9ec02081310276 0x16c002820700aa 0x92009c003023a) (w 0xc00cc0050276 0x2ec440849c804b 0x1407680410166 0x264405402b8006))) (q (q (w 0x1a2c012802b00aa 0x47400986b70be2 0xfba009c05b0006 0x4ec09880c5000e) (w 0x474002827b0082 0x8466840078242 0x1a2c51680191016 0x1ac00386b70bb2)) (q (w 0x47400280130242 0x102003c05b0006 0xc13d80138f46 0x307a00cc005000e) (w 0x8639080ef0196 0x9628480cf0061 0x1409d80210081 0x754012803c8043)))) (q (q (q (w 0x7fc03a80ef070a 0x474010801300b6 0x1c00c80050006 0x4ec00d80408027) (w 0x15404780110272 0x193c35b85f1023a 0xc00c80130bb2 0x44014803c8023)) (q (w 0xc0ff811d0026 0x132a008c01900b6 0x5c09e80090262 0x1c00880530006) (w 0x4c409a8062800f 0x4406f80fc8023 0xc00280ff0046 0xec0014013800e))) (q (q (w 0x4c003800501fe 0x4e001801303c6 0x81c3bf804f0cb1 0x3fc12c401781fe) (w 0x1409d8133002e 0x660038003023a 0x4740988135002d 0x141038055001a)) (q (w 0x4c0038003023a 0x4d4034400d8032 0x31200bc0050262 0x216c12f8017131a) (w 0x1404c805501da 0x640038003023a 0x3435b868b0be2 0x5c39d401b8026))))) (q (q (q (q (w 0x202c02a84bd01da 0x6c3ba876d0ed2 0x6400686b70d16 0xc08e80050026) (w 0x4e003885a801b 0x61c0aa807310b5 0xc00280ff002e 0x1a4a00cc00d000e)) (q (w 0x4d40b0819b12d6 0xfba00dc11d0262 0x6c06283990076 0x1adc3458121023a) (w 0x1400c803f01fe 0x3600680070006 0x314009825f09a5 0x1c07f8003002e))) (q (q (w 0x3fc00b4013800a 0x14001801300a6 0x140488007001a 0x98a002c5570007) (w 0x1ac1348d451132 0x5c435c800511d2 0x5a400740078006 0x22644b0877313da)) (q (w 0x1ae447482691a8a 0x24294806b0242 0x3600186b112f2 0x7fc00180070aae) (w 0x11401380d0800f 0xc2ab86a70bda 0x1eca003c1ff000e 0x4e003800303b6)))) (q (q (q (w 0x230c41284e903f5 0x23fc606804915aa 0x15fc13480c70d62 0x5e31886b30006) (w 0x5c0868095101d 0x5bc022857f0cee 0x9a402e80c70abe 0x1b2447480130242)) (q (w 0x1c31886b90d66 0xd8c45d40078006 0x5e04380028027 0x66295852d0a31) (w 0xc02b81d101d1 0x3e00788088037 0xc13481cf0481 0x862ec8a2d0242))) (q (q (w 0x21c245842b0365 0x123c1b184a50406 0x72c21781770816 0x5b409086b7147a) (w 0xc002817d018a 0x5b40b4800e8047 0x1a9c3618529010e 0x48400480030046)) (q (w 0x31c2007c537000a 0x1b2400b880f0f8e 0x12007c00f0c62 0xe0c0d940238c82) (w 0x3dc05a835700d2 0x72c27b819d0792 0x1400480030046 0x6a012c00f00ae)))))) (q (q (q (q (q (w 0x8c09c80070116 0x14004802502e2 0x5740a44007801e 0x2c6c268401b8252) (w 0xd8c0b486b70d16 0x844a48160804b 0x102a010c84d084e 0x38c0108433004a)) (q (w 0x3c003812100d6 0x58a010c023000a 0x1cbc0ae879305d2 0x109c0c0800111f6) (w 0x24045884d02c2 0x62c1178a82804b 0x33c2528427028a 0x102c246808d07e2))) (q (q (w 0x3c0bb836306ea 0x48421986b7147a 0x75c19d4027800a 0x16fc013816f0a9e) (w 0x22c000815d024e 0x8c01080250012 0x44002800f000e 0x3c010808b0046)) (q (w 0x1c2008c0050012 0x19dc2bf8ad507c2 0x1b6c359882704d2 0x1764312805d0c62) (w 0x2435386c30a52 0x11dc093815e8053 0x9c1f885bd0b7e 0x14007817706ea)))) (q (q (q (w 0xac0f585be8057 0x4401480e5004e 0x22c01180070006 0x840028009001e) (w 0x341268cd08023 0x442ec8a2d00d6 0x1400381210006 0xc0128028801b)) (q (w 0x109c009808c8043 0x18426d40138242 0x1c7c60685d509ce 0x79c0098269057e) (w 0x419d831100f2 0x4c40c481530036 0x193c629806303a2 0x18c436d86c90d66))) (q (q (w 0x4842ec862500ba 0xc01080090116 0x4e454808c8003 0x4a00dc6770085) (w 0x4134801b082e 0x3c011800d0042 0xc00886310d66 0x600380050242)) (q (w 0x115c27883e112fd 0x129c2ad84b10bd2 0x171c19083230952 0x16c413485110aba) (w 0x1764327876f0eb6 0x431886c90d66 0x600281210006 0x1e00080170361))))) (q (q (q (q (w 0x3600185310009 0x9fc51e89f310c1 0x20c49d85c90d6e 0x1d8400280090242) (w 0x3e000800d0e36 0x4600180090aad 0x24ec33685af02fd 0x3c008800d0ed6)) (q (w 0xdd41f8400d8002 0x5dc023851d0826 0x109c03580530242 0x341fe81b10316) (w 0xbaa007c0050002 0x3c6728011838e 0x1403581210006 0x400683fd0362))) (q (q (w 0x3394080835a801f 0x3c38d893b003e 0xc002812100d6 0x400683fd0362) (w 0x3e27d81cc801b 0x407380eb036d 0x19c0284013801a 0x4a4009816705be)) (q (w 0x40ab812f0256 0x1f42454013801a 0x83c1e482030476 0x4e4007819d0d7a) (w 0x340bb800309ee 0x3e000800500a6 0x3c04b8d170005 0x1ef435340178002)))) (q (q (q (w 0x5c00fc1c70aa6 0x14c009806b0006 0x73a00bc0050002 0x17b412080630262) (w 0x1a9c13483f718a6 0x4c03580090e26 0x404b81770242 0x4400681830006)) (q (w 0x1ac001800f002e 0x1402980130242 0x7c3b9400f8002 0x4c035800f120e) (w 0x4001800500a6 0x2a445ef83da801f 0x40c2401183f6 0x80c0a2809c8027))) (q (q (w 0x10bc22181b9094a 0x14c0bb81210396 0x5e0018001000a 0x230c0fd824d013d) (w 0x9a467a881119a2 0x1ac435580871012 0x23a402e86a70bda 0x18c435980190d72)) (q (w 0x1ac09080e3002e 0xdfc001800f000a 0x34002817700a6 0xf6410740178002) (w 0x6fc20b81fb0a3a 0x24c66886770afe 0x6400b837d04d2 0x1acc2f688e900ba)))))))) (q (q (q (q (w 0x5dc31886a70d72 0x3c001800d0002 0x36002812100d6 0x80c20b82690035) (w 0x72c21781b9094a 0x18c435980e302ee 0x4029806b001a 0xc0028121001e)) (q (w 0x9fc0e284ca801b 0x24071800d0b56 0x4002806b0242 0x230c00882408013) (w 0x1aac35986c50aa6 0x9a435886310e12 0x1d6c3b787751802 0x3c00080030012))) (q (q (w 0x4e40d581ae8007 0x1e00380028013 0x4c0ff80090079 0xff40028053025e) (w 0x3c00180010362 0xe0058001800e 0x2002c34b0001 0x1e140004007802a)) (q (w 0x2e3fb80008013 0x2006c86f0001 0x2243a4400f85ee 0x45440081cb11de) (w 0x8b2008c0050002 0x1c3f7890901ea 0x102a001c0010006 0x38c1b48487003a)))) (q (q (w 0xb2404080850006 0x443f981151002 0x2c3b386b111fe 0x592001c0010012) (w 0x1fcc00187c30bfe 0x1ac435588ff0022 0x1fac00681151002 0x14000800f0ffa)) (q (w 0xc4ec80008007 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h28 h31 h32 h55 h56 h59 h60 h61 h62 h79 h95 h96 h112 h113 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4094,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,Z1960,Z3462⟩,⟨(R u7 Z315 7),Z1236,Z2174,Z3732⟩,⟨Z572,Z1481,(R Z2380 u126 126),Z3901⟩,⟨(R u32 Z783 32),Z1790,(R u62 (R u56 Z2767 56) 62),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1075,(R u112 Z2039 112),Z3539⟩,⟨(R u1 Z420 1),Z1277,(R (R Z2221 u111 111) u123 123),Z3787⟩,⟨Z622,(R u62 (R u32 Z1513 32) 62),Z2511,Z3922⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z4008⟩⟩,⟨⟨Z186,(R u82 Z1121 82),Z2094,Z3594⟩,⟨(R Z483 u2 2),(R u82 Z1331 82),Z2276,Z3835⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨Z924,Z1882,(R (R Z3017 u124 124) u126 126),Z4036⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1184 32),(R u34 Z2131 34),Z3649⟩,⟨Z530,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3876⟩,⟨Z721,(R u98 (R Z1745 u66 66) 98),(R (R Z2695 u120 120) u124 124),(R Z3964 u79 79)⟩,⟨Z964,(R u34 Z1916 34),Z3321,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R Z1979 u55 55),Z3489⟩,⟨(R u7 Z323 7),Z1248,Z2181,Z3738⟩,⟨Z600,(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3906⟩,⟨(R u32 Z791 32),Z1795,(R (R Z2801 u120 120) u126 126),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),(R u112 Z2052 112),Z3559⟩,⟨(R u1 Z426 1),Z1286,(R u60 Z2231 60),Z3801⟩,⟨Z632,Z1534,(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨(R u82 Z901 82),Z1850,(R (R Z2961 u123 123) u125 125),Z4018⟩⟩,⟨⟨Z194,(R u7 Z1132 7),Z2102,Z3615⟩,⟨Z498,Z1341,Z2285,Z3858⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3948⟩,⟨Z937,Z1892,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4040⟩⟩,⟨⟨Z281,(R u56 (R u32 Z1191 32) 56),(R u98 Z2148 98),Z3670⟩,⟨Z542,Z1428,(R u62 Z2337 62),Z3881⟩,⟨(R u7 Z726 7),Z1763,(R (R Z2721 u55 55) u61 61),(R Z3969 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3328,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4109,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1058,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3496⟩,⟨Z398,Z1262,(R Z2195 u59 59),Z3750⟩,⟨Z612,Z1500,(R u112 Z2472 112),Z3911⟩,⟨(R u112 Z818 112),(R u34 Z1801 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3997⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4144,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1107 82),Z2065,Z3574⟩,⟨(R u65 Z441 65),(R Z1311 u28 28),(R Z2245 u48 48),Z3823⟩,⟨Z650,(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨(R u82 Z907 82),Z1866,(R u62 (R u60 Z2966 60) 62),Z4023⟩⟩,⟨⟨(R u1 Z211 1),Z1156,Z2112,Z3620⟩,⟨Z515,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3862⟩,⟨Z703,(R u98 Z1731 98),Z2647,Z3953⟩,⟨Z949,Z1900,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4045⟩⟩,⟨⟨(R Z296 u66 66),(R u56 (R u32 Z1202 32) 56),(R u98 Z2157 98),Z3691⟩,⟨Z554,Z1453,(R Z2351 u48 48),Z3885⟩,⟨(R u7 Z733 7),Z1770,Z2736,(R Z3974 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3337,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4117,Z88,Z88⟩,Z1069,(R u56 Z2014 56),Z3521⟩,⟨(R Z403 u71 71),Z1268,Z2211,Z3773⟩,⟨Z616,(R u62 (R u32 Z1504 32) 62),(R u128 (R u112 Z2480 112) 128),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2912,Z4004⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,(R u82 Z1114 82),Z2088,Z3579⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R u112 Z2256 112),Z3829⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2597,Z3937⟩,⟨(R u82 Z914 82),Z1875,(R u62 (R u60 Z2978 60) 62),Z4028⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2117,Z3639⟩,⟨Z524,Z1381,Z2311,Z3868⟩,⟨Z717,(R u98 Z1737 98),(R u60 (R u56 Z2664 56) 60),Z3958⟩,⟨Z960,Z1905,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4053⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1232 u96 96) u120 120),Z2166,Z3719⟩,⟨(R Z561 u79 79),(R (R Z1471 u31 31) u61 61),Z2362,(R Z3897 u79 79)⟩,⟨Z778,Z1780,(R (R Z2751 u113 113) u125 125),Z3981⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z3412,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,Z1963,Z3465⟩,⟨(R u7 Z317 7),Z1239,Z2175,Z3733⟩,⟨Z578,Z1490,(R u63 Z2394 63),Z3902⟩,⟨(R u32 Z785 32),Z1791,(R u62 (R u56 Z2768 56) 62),Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z2041,Z3540⟩,⟨(R u1 Z421 1),Z1280,(R (R Z2222 u111 111) u123 123),Z3789⟩,⟨Z628,(R u62 (R u32 Z1515 32) 62),Z2512,Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z4011⟩⟩,⟨⟨(R Z189 u66 66),Z1126,Z2096,Z3596⟩,⟨Z486,(R u82 Z1332 82),Z2278,Z3837⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z926,Z1886,(R u60 Z3085 60),Z4037⟩⟩,⟨⟨(R Z244 u71 71),(R u56 Z1186 56),(R u34 Z2134 34),Z3651⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3877⟩,⟨Z722,Z1746,(R Z2696 u120 120),(R Z3965 u79 79)⟩,⟨Z966,(R u34 Z1917 34),Z3324,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1051,Z1985,Z3491⟩,⟨Z353,Z1251,Z2183,Z3739⟩,⟨Z606,(R (R Z1497 u95 95) u125 125),(R u63 Z2401 63),Z3907⟩,⟨(R u32 Z794 32),Z1796,(R (R Z2805 u120 120) u126 126),Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u112 Z2055 112),Z3560⟩,⟨(R u65 Z434 65),Z1288,(R u60 Z2233 60),Z3803⟩,⟨Z633,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨(R u82 Z902 82),Z1852,(R (R Z2962 u113 113) u123 123),Z4020⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u7 Z1135 7),Z2103,Z3616⟩,⟨(R Z509 u66 66),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2287,Z3859⟩,⟨Z675,(R u98 (R u65 Z1694 65) 98),(R (R Z2644 u113 113) u123 123),Z3949⟩,⟨Z938,Z1893,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4042⟩⟩,⟨⟨Z287,(R u56 Z1192 56),(R u98 Z2151 98),Z3680⟩,⟨Z546,(R (R Z1442 u96 96) u124 124),(R u62 Z2339 62),Z3882⟩,⟨Z728,Z1764,(R (R Z2722 u55 55) u61 61),(R Z3970 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3331,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3498⟩,⟨(R Z400 u71 71),Z1264,(R Z2196 u59 59),Z3756⟩,⟨Z613,(R u32 Z1501 32),(R u128 (R u112 Z2473 112) 128),Z3912⟩,⟨(R u112 Z821 112),(R u34 Z1810 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3998⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u82 Z1108 82),Z2076,Z3575⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),(R u112 Z2250 112),Z3826⟩,⟨Z651,(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R u82 Z909 82),Z1867,(R u60 Z2968 60),Z4024⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1176 u71 71) u95 95),Z2114,Z3632⟩,⟨Z518,Z1369,(R Z2302 u61 61),Z3863⟩,⟨Z706,(R u98 Z1732 98),(R u60 (R u56 Z2652 56) 60),Z3954⟩,⟨Z950,Z1901,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨(R Z298 u66 66),Z1211,(R u98 Z2160 98),Z3706⟩,⟨Z558,Z1455,(R u112 Z2356 112),Z3886⟩,⟨(R u7 Z735 7),Z1777,(R (R (R Z2747 u113 113) u119 119) u125 125),(R Z3975 u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z3339,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1070,(R u56 Z2017 56),Z3524⟩,⟨(R Z404 u71 71),Z1271,(R (R Z2217 u111 111) u123 123),Z3774⟩,⟨Z617,(R u62 Z1507 62),(R u128 (R u112 Z2481 112) 128),(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2932,Z4005⟩⟩,⟨⟨⟨Z176,Z4159,Z176,Z176⟩,(R u82 Z1115 82),Z2089,Z3589⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),Z2258,Z3830⟩,⟨Z663,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2604,(R Z3940 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,Z3001,Z4029⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3641⟩,⟨Z525,(R Z1388 u95 95),Z2320,Z3873⟩,⟨Z718,(R u98 Z1739 98),(R u60 (R u56 Z2665 56) 60),(R Z3961 u79 79)⟩,⟨Z961,(R u34 Z1906 34),Z3317,Z4054⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1233 u96 96) u120 120),Z2170,Z3722⟩,⟨(R Z563 u79 79),(R (R Z1473 u31 31) u61 61),Z2364,Z3898⟩,⟨Z779,Z1781,(R (R (R Z2752 u113 113) u119 119) u125 125),Z3982⟩,⟨(R u82 Z1012 82),Z1955,Z3445,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4098,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,(R u7 Z1965 7),Z3467⟩,⟨(R u7 Z318 7),Z1242,Z2177,Z3735⟩,⟨Z594,(R Z1494 u95 95),(R u63 Z2396 63),Z3904⟩,⟨Z788,Z1792,Z2789,Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),(R u112 Z2042 112),Z3543⟩,⟨(R u1 Z423 1),Z1282,Z2223,Z3791⟩,⟨Z630,(R u62 (R u32 Z1516 32) 62),Z2513,Z3924⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R (R (R Z2959 u113 113) u123 123) u125 125),Z4012⟩⟩,⟨⟨(R Z190 u66 66),Z1129,Z2097,Z3613⟩,⟨Z488,(R u82 Z1334 82),Z2281,Z3841⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1669 1) 34),Z2630,Z3945⟩,⟨Z934,Z1887,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4038⟩⟩,⟨⟨Z275,(R u32 Z1187 32),(R u34 Z2135 34),Z3661⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),Z2329,Z3879⟩,⟨Z723,Z1751,(R (R Z2699 u120 120) u124 124),(R Z3967 u79 79)⟩,⟨Z967,(R u34 Z1922 34),Z3325,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4107,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R (R Z2005 u111 111) u119 119),Z3493⟩,⟨Z392,Z1259,(R Z2191 u59 59),Z3741⟩,⟨Z607,(R Z1498 u125 125),(R u63 Z2402 63),Z3908⟩,⟨Z814,Z1799,(R u56 Z2872 56),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),(R Z2060 u120 120),Z3570⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),(R u60 Z2239 60),Z3806⟩,⟨Z634,(R (R Z1549 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨(R u82 Z903 82),Z1854,(R (R (R Z2964 u113 113) u123 123) u125 125),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u7 Z1141 7),Z2106,Z3617⟩,⟨(R Z510 u66 66),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2297 u61 61),Z3860⟩,⟨Z692,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3950⟩,⟨Z940,Z1894,(R u62 Z3194 62),Z4043⟩⟩,⟨⟨Z288,(R u56 (R u32 Z1197 32) 56),(R u98 Z2152 98),Z3684⟩,⟨Z547,(R (R Z1446 u96 96) u124 124),(R u62 Z2348 62),Z3883⟩,⟨(R u7 Z729 7),Z1768,(R (R Z2724 u55 55) u61 61),(R Z3971 u79 79)⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3333,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3500⟩,⟨(R Z401 u71 71),Z1265,Z2198,Z3763⟩,⟨Z614,(R u32 Z1502 32),(R u128 (R u112 Z2475 112) 128),Z3913⟩,⟨Z830,(R u34 Z1811 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4002⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u82 Z1109 82),Z2077,Z3577⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2253,Z3827⟩,⟨Z652,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨(R u82 Z910 82),Z1872,(R u60 Z2969 60),Z4026⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1177 u95 95) u119 119),Z2115,Z3633⟩,⟨Z519,Z1370,Z2307,Z3864⟩,⟨Z707,(R u98 Z1735 98),(R u56 Z2654 56),Z3955⟩,⟨Z951,Z1903,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨(R u7 Z302 7),Z1214,(R u98 Z2161 98),Z3716⟩,⟨(R Z559 u79 79),(R (R Z1469 u31 31) u61 61),(R u112 Z2357 112),Z3895⟩,⟨(R Z747 u31 31),Z1778,(R (R (R Z2748 u113 113) u119 119) u125 125),(R Z3976 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3341,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1072,(R u56 Z2021 56),Z3525⟩,⟨Z405,Z1273,(R (R Z2219 u111 111) u123 123),Z3784⟩,⟨Z618,(R u62 Z1509 62),(R u112 (R Z2483 u111 111) 112),Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z4006⟩⟩,⟨⟨Z184,(R u82 Z1119 82),Z2091,Z3591⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),(R u112 Z2262 112),Z3832⟩,⟨Z664,Z1659,(R (R Z2615 u55 55) u59 59),Z3941⟩,⟨Z917,Z1880,(R (R Z3012 u124 124) u126 126),Z4031⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2122 34),Z3642⟩,⟨Z528,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3874⟩,⟨Z719,(R u98 Z1740 98),Z2683,(R Z3962 u79 79)⟩,⟨Z962,(R u34 Z1910 34),Z3318,Z4055⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1234 u96 96) u120 120),Z2171,Z3724⟩,⟨(R Z564 u79 79),Z1478,(R u112 Z2368 112),Z3899⟩,⟨(R u32 Z780 32),Z1782,Z2753,Z3983⟩,⟨Z1021,Z1958,Z3451,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u7 Z1971 7),Z3488⟩,⟨(R u7 Z320 7),Z1247,Z2179,Z3737⟩,⟨Z599,(R (R Z1495 u95 95) u125 125),(R u63 Z2398 63),Z3905⟩,⟨(R u32 Z789 32),Z1794,(R (R Z2800 u120 120) u126 126),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R u112 Z2046 112),Z3553⟩,⟨(R u1 Z424 1),Z1285,(R u60 Z2226 60),Z3792⟩,⟨Z631,Z1532,Z2541,Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4017⟩⟩,⟨⟨(R Z191 u66 66),Z1130,Z2100,Z3614⟩,⟨Z497,Z1337,Z2283,Z3854⟩,⟨(R Z670 u79 79),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3947⟩,⟨Z935,Z1888,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4039⟩⟩,⟨⟨Z276,(R u56 Z1189 56),(R u98 Z2145 98),Z3665⟩,⟨Z541,Z1423,(R u62 Z2335 62),Z3880⟩,⟨Z725,Z1754,Z2700,(R Z3968 u79 79)⟩,⟨Z970,(R u98 Z1932 98),Z3327,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R (R Z2006 u71 71) u111 111),Z3495⟩,⟨Z395,Z1260,(R Z2193 u59 59),Z3745⟩,⟨Z611,(R (R Z1499 u95 95) u125 125),(R Z2404 u48 48),Z3910⟩,⟨(R u112 Z816 112),(R u34 Z1800 34),(R u56 Z2878 56),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z2064,Z3572⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R u60 Z2243 60),Z3809⟩,⟨Z643,(R (R Z1550 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨(R u82 Z906 82),Z1860,Z2965,Z4022⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1151 u31 31) u55 55),Z2109,Z3619⟩,⟨Z512,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2299 u61 61),Z3861⟩,⟨Z695,(R u98 Z1730 98),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3951⟩,⟨Z948,Z1898,(R u62 Z3195 62),Z4044⟩⟩,⟨⟨Z289,(R u56 (R u32 Z1200 32) 56),(R u98 Z2154 98),Z3686⟩,⟨Z548,Z1447,(R u62 Z2349 62),Z3884⟩,⟨Z731,Z1769,(R (R Z2726 u55 55) u61 61),(R Z3973 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3335,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4116,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1065,Z2011,Z3517⟩,⟨(R Z402 u71 71),Z1267,Z2200,Z3765⟩,⟨Z615,(R u32 Z1503 32),(R u128 (R u112 Z2478 112) 128),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4003⟩⟩,⟨⟨⟨Z174,Z4153,Z174,Z174⟩,(R u82 Z1113 82),Z2086,Z3578⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),(R u112 Z2254 112),Z3828⟩,⟨Z653,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2594,Z3935⟩,⟨(R u82 Z912 82),Z1874,(R u62 (R u60 Z2977 60) 62),Z4027⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1178 u71 71) u119 119),Z2116,Z3635⟩,⟨Z522,Z1375,Z2309,Z3866⟩,⟨Z715,(R u98 Z1736 98),(R u60 Z2656 60),Z3956⟩,⟨Z952,Z1904,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4052⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1230 u96 96) u120 120),(R u98 Z2163 98),Z3718⟩,⟨(R Z560 u79 79),(R (R Z1470 u31 31) u61 61),(R u112 Z2359 112),Z3896⟩,⟨Z777,Z1779,(R (R Z2750 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z3385,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4121,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1074,(R Z2033 u48 48),Z3536⟩,⟨Z406,Z1274,(R Z2220 u123 123),Z3786⟩,⟨Z621,(R u62 Z1510 62),Z2499,Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z4007⟩⟩,⟨⟨Z185,(R u82 Z1120 82),Z2093,Z3593⟩,⟨Z455,(R u82 Z1329 82),(R u112 Z2267 112),Z3833⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3942⟩,⟨Z922,Z1881,(R (R Z3013 u124 124) u126 126),Z4034⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u34 Z2128 34),Z3644⟩,⟨Z529,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3875⟩,⟨Z720,(R u98 Z1742 98),(R (R Z2694 u120 120) u124 124),(R Z3963 u79 79)⟩,⟨Z963,(R u34 Z1911 34),Z3319,Z4057⟩⟩,⟨⟨(R u7 Z314 7),Z1235,Z2172,Z3725⟩,⟨Z565,Z1479,(R u112 Z2370 112),Z3900⟩,⟨Z782,Z1789,(R u62 (R u56 Z2755 56) 62),Z3984⟩,⟨Z1023,Z1959,Z3460,Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
