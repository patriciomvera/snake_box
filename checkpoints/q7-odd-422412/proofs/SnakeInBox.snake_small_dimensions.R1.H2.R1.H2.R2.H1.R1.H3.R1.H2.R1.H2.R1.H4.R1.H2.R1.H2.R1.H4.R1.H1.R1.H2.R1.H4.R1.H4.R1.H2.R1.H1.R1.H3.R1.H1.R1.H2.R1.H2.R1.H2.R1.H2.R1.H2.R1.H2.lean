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
private def s2577099 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288719399) (lf 12617996332616565440534) (lf 3424633)) (node (lf 5436088337) (lf 102816283967642) (lf 106993846205060452603936802) (lf 15369207836)) (node (lf 50031738740763) (lf 7047028807) (lf 16376553682) (lf 15704965226)) (node (lf 1324114368157466630) (lf 114363102478534) (lf 3473723) (lf 1324114368157466630))) (node (node (lf 4765048839) (lf 97318457409704) (lf 14564368537) (lf 3539327)) (node (lf 10403094675) (lf 499761) (lf 1612345298024710182) (lf 15435874334)) (node (lf 103914386186389) (lf 50033081278475) (lf 206715971502168) (lf 14631329882)) (node (lf 11879653513) (lf 1728595) (lf 3293511) (lf 11879653513))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 120960977617050) (lf 126453501706256)) (node (lf 1237015) (lf 1745091) (lf 58830516477995) (lf 14630469667)) (node (lf 10551960966121102983190) (lf 8634004080183119200394) (lf 3482023) (lf 133054732320846)) (node (lf 96218878664843) (lf 120410953375891) (lf 3440987) (lf 96218878664843))) (node (node (lf 95117487743115) (lf 12282282134) (lf 14832738461) (lf 1876120)) (node (lf 119307280507017) (lf 118211393167559) (lf 130307833233612) (lf 117659421818926)) (node (lf 1400995) (lf 14027432077) (lf 3227941) (lf 16242221170)) (node (lf 7315267629) (lf 14832836821) (lf 3359083) (lf 7315267629)))) (node (node (node (lf 1597575) (lf 96768768688294) (lf 118761685926086) (lf 3375485)) (node (lf 936836693155217544) (lf 499771) (lf 827491) (lf 286750)) (node (lf 120407060603019) (lf 14564270279) (lf 2007157) (lf 113262180548666)) (node (lf 100616656707719) (lf 1712209) (lf 3408193) (lf 100616656707719))) (node (node (lf 11208417415) (lf 1466419) (lf 51133398278219) (lf 9663963152)) (node (lf 12013723795) (lf 175925887369248) (lf 127558852591782) (lf 11678277678)) (node (lf 6936696433977169445004) (lf 99740291233316286277107722) (lf 208914994790492) (lf 15435874371)) (node (lf 1400875) (lf 63228026216531) (lf 3359055) (lf 1400875))) (node (node (lf 614411) (lf 8929061900174174208146) (lf 6241869909) (lf 1245214)) (node (lf 100615582834835) (lf 1745101) (lf 1630361895557480490) (lf 1876131)) (node (lf 2214830097) (lf 5436448843) (lf 3244303) (lf 126458199326806)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 3342685) (lf 129205167055019))) (node (node (lf 918828891648401546) (lf 33539064422427) (lf 6376087583) (lf 10469228572)) (node (lf 972865490711134356) (lf 118210990497927) (lf 7315529777) (lf 126455514972206)) (node (lf 1417379) (lf 8707854109071898132620) (lf 3162407) (lf 1417379)) (node (lf 11611234445) (lf 16443416725) (lf 3375473) (lf 11611234445)))) (node (node (node (lf 1335443) (lf 1450033) (lf 1777753) (lf 3473789)) (node (lf 7674638256168252833928) (lf 499757) (lf 1908965) (lf 12482723870)) (node (lf 837755303000948874) (lf 15638077641) (lf 134706483601589) (lf 15369453626)) (node (lf 127005338427527) (lf 12396576851988690042896) (lf 3547567) (lf 127005338427527))) (node (node (lf 92918464454791) (lf 102816619602099) (lf 12765570287955625001034) (lf 102264245534736)) (node (lf 14161436819) (lf 680003) (lf 7047274569) (lf 12483584058)) (node (lf 8117414155484147122316) (lf 129207314784459) (lf 3129438) (lf 16241279043)) (node (lf 32438747488267) (lf 102158438020455122562727954) (lf 3293521) (lf 32438747488267))) (node (node (lf 10403029131) (lf 12685058197) (lf 6241755165) (lf 1491096)) (node (lf 118209782161559) (lf 1630279) (lf 129758144315562) (lf 15704809578)) (node (lf 10805813393) (lf 7315529805) (lf 3408159) (lf 15369715802)) (node (lf 8633859947400709554314) (lf 5973385299) (lf 3260771) (lf 8633859947400709554314))) (node (node (lf 5301985297) (lf 1414162721943142426) (lf 14832836817) (lf 12215091228)) (node (lf 1269787) (lf 127007486173319) (lf 202317387923504) (lf 1491011)) (node (lf 1876137) (lf 5436465227) (lf 3359023) (lf 1876137)) (node (lf 15906250925) (lf 48934106587207) (lf 3482023) (lf 15906250925)))) (node (node (node (lf 188423) (lf 401453) (lf 119311441764505) (lf 3408255)) (node (lf 5570224147) (lf 103916332548268) (lf 57731273482311) (lf 14362001438)) (node (lf 981886983751221386) (lf 8560262142083443769480) (lf 7852597337) (lf 13826023502)) (node (lf 8486322021408760414342) (lf 14027448465) (lf 3293509) (lf 8486322021408760414342))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 121510733439179) (lf 117657408552976)) (node (lf 99516339658901) (lf 1728707) (lf 1049465172316979368) (lf 13825064995)) (node (lf 52229017165851) (lf 120410416439435) (lf 3227907) (lf 13825253454)) (node (lf 90067113590792198824411146) (lf 133605361361107) (lf 3424599) (lf 90067113590792198824411146))) (node (node (lf 13624369291) (lf 100617260679318) (lf 14832853149) (lf 13825671246)) (node (lf 963853893275631750) (lf 47834057990151) (lf 893035) (lf 102266258800686)) (node (lf 352291) (lf 15906480331) (lf 3244321) (lf 15435874405)) (node (lf 3288703019) (lf 14564368595) (lf 3408231) (lf 3288703019))) (node (node (lf 5301854215) (lf 846779546229620890) (lf 1777825) (lf 113260167282716)) (node (lf 32437673615379) (lf 8486466154191170060422) (lf 1666395641519816754) (lf 14631223386)) (node (lf 1026919682631073954) (lf 6375989323) (lf 3277107) (lf 1026919682631073954)) (node (lf 8707709976289488486540) (lf 47834326425623) (lf 3424627) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 119311441748167) (lf 3449251)) (node (lf 114908697043081) (lf 1548349) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 102814874558611) (lf 5973352521) (lf 16376553650) (lf 16241836146)) (node (lf 100617059377319) (lf 13960339658) (lf 3522875) (lf 100617059377319))) (node (node (lf 10134560903) (lf 97318457409680) (lf 14564270233) (lf 10201726992)) (node (lf 12013707411) (lf 499745) (lf 128108608413863) (lf 15704342558)) (node (lf 121506572230797) (lf 58829979607051) (lf 7852630109) (lf 1876035)) (node (lf 15637815465) (lf 50033618231379) (lf 3162443) (lf 15637815465))) (node (node (lf 1138699) (lf 133603213598867) (lf 120960977551514) (lf 128652524994576)) (node (lf 47830836371475) (lf 1679561) (lf 1630362445917470794) (lf 14631067738)) (node (lf 1318945) (lf 8634058123378647646346) (lf 3514795) (lf 119861129461846)) (node (lf 129204361732267) (lf 133605092909203) (lf 3473755) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 100617260679318) (lf 995415378645057692) (lf 15436284006)) (node (lf 119307280490633) (lf 127007486189767) (lf 130307833233580) (lf 119858445107246)) (node (lf 1466531) (lf 15906611405) (lf 3260709) (lf 128658296356966)) (node (lf 7315365933) (lf 16443449557) (lf 3391851) (lf 7315365933)))) (node (node (node (lf 1204363) (lf 11812593834) (lf 118761685926038) (lf 3391869)) (node (lf 936845489248239752) (lf 4094124077) (lf 860261) (lf 1335326)) (node (lf 120409073885339) (lf 15638012103) (lf 958579) (lf 117660227125306)) (node (lf 127005875314855) (lf 5436465229) (lf 3440961) (lf 127005875314855))) (node (node (lf 13355901063) (lf 63225878437907) (lf 51133398278171) (lf 10939924496)) (node (lf 14161207443) (lf 1597507) (lf 15503769766) (lf 1490979)) (node (lf 8117288054694580748428) (lf 120410416455883) (lf 208914994790460) (lf 15436636262)) (node (lf 32438747504683) (lf 50033618214931) (lf 3457359) (lf 32438747504683))) (node (node (lf 2885902347) (lf 12685058227) (lf 6241869901) (lf 1245219)) (node (lf 118207768879251) (lf 1876173) (lf 130307900137643) (lf 15435874339)) (node (lf 1297054836638056464) (lf 6241755211) (lf 3211543) (lf 128657222615126)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 3318163) (lf 129204361715851))) (node (node (lf 918828892453707914) (lf 1414163272303001642) (lf 6376054863) (lf 10469269532)) (node (lf 972861642219094152) (lf 127007083520135) (lf 7047094321) (lf 128654538260526)) (node (lf 1482915) (lf 1695823) (lf 3162411) (lf 1482915)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3408241) (lf 15906218155)))) (node (node (node (lf 1597587) (lf 3288719405) (lf 5973401685) (lf 3539325)) (node (lf 1204243) (lf 499741) (lf 1941733) (lf 548894)) (node (lf 981870491076804746) (lf 15638143177) (lf 134706416615636) (lf 126456320278586)) (node (lf 127005875298439) (lf 14027448525) (lf 3178821) (lf 127005875298439))) (node (node (lf 110510650499207) (lf 100617462112403) (lf 12765570287955625000986) (lf 9664225296)) (node (lf 7748434236364146507923) (lf 811075) (lf 860233) (lf 1597475)) (node (lf 8117414157133615890572) (lf 120410282221707) (lf 3162371) (lf 16241942642)) (node (lf 58827831894059) (lf 120410953392339) (lf 3342675) (lf 58827831894059))) (node (node (lf 11476770955) (lf 16443220149) (lf 12839352759550854397980) (lf 12483493946)) (node (lf 118209782145171) (lf 47834058006599) (lf 129758144315562) (lf 16241279011)) (node (lf 10805780625) (lf 7315628109) (lf 3490079) (lf 126458467762266)) (node (lf 8633913990596238000266) (lf 6241820755) (lf 3309923) (lf 8633913990596238000266))) (node (node (lf 3154370571) (lf 103916399648939) (lf 1810649) (lf 102265050841116)) (node (lf 32437673631771) (lf 127008023044231) (lf 202317119488048) (lf 1597622)) (node (lf 1482925) (lf 52232238784583) (lf 3457327) (lf 1482925)) (node (lf 12684992653) (lf 48934106587159) (lf 3539313) (lf 12684992653)))) (node (node (node (lf 319495) (lf 401425) (lf 14564384969) (lf 3441023)) (node (lf 3422773267) (lf 103916332548252) (lf 1612345848116297798) (lf 14630469662)) (node (lf 1286173) (lf 1663051) (lf 958569) (lf 14362001475)) (node (lf 11879653543) (lf 14027432081) (lf 3342661) (lf 11879653543))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 121510733373595) (lf 119856431841296)) (node (lf 117108525703317) (lf 11953940565911115726914) (lf 128108407095464) (lf 13825761358)) (node (lf 2214846487) (lf 129206509461643) (lf 3293443) (lf 15369617486)) (node (lf 90068884478223274941366282) (lf 120410819158163) (lf 3490135) (lf 90068884478223274941366282))) (node (node (lf 13624500363) (lf 12282380454) (lf 121510733455517) (lf 14362542166)) (node (lf 963870386017198226) (lf 98530627489893313900199942) (lf 893005) (lf 11677491246)) (node (lf 417827) (lf 13758980237) (lf 3293473) (lf 15436914790)) (node (lf 4094009387) (lf 14832804051) (lf 3424615) (lf 4094009387))) (node (node (lf 5301985311) (lf 103366643826858) (lf 1712289) (lf 117658213859356)) (node (lf 50029859659795) (lf 1646665) (lf 1666395641519685682) (lf 1491045)) (node (lf 1368103) (lf 12322848423588720623686) (lf 3309875) (lf 1368103)) (node (lf 1433647) (lf 12617996333166656897094) (lf 3539315) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 119311441748119) (lf 3187075)) (node (lf 114910844559497) (lf 4094124077) (lf 106994141370980030466244642) (lf 128653330300956)) (node (lf 120407060603027) (lf 7047094345) (lf 134156727763122) (lf 12482797626)) (node (lf 96218610196615) (lf 13960339654) (lf 3350935) (lf 96218610196615))) (node (node (lf 11208302727) (lf 97318457376912) (lf 977398781112287384) (lf 85771570872336)) (node (lf 14161191059) (lf 4094042145) (lf 15571148998) (lf 16241279006)) (node (lf 121508719730843) (lf 99739700883462732043010058) (lf 7852630077) (lf 1597541)) (node (lf 15637749897) (lf 63227757764691) (lf 3244363) (lf 15637749897))) (node (node (lf 221195) (lf 6863008549520194945170) (lf 120410617757850) (lf 133050571571216)) (node (lf 47830836371463) (lf 1745097) (lf 1630362445917470762) (lf 1876003)) (node (lf 2214846493) (lf 8634058124478159274122) (lf 3547567) (lf 14362124374)) (node (lf 129205167038635) (lf 133605361344659) (lf 3490139) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 1531963) (lf 6376087639) (lf 15704719466)) (node (lf 720660063086346376) (lf 113812943986823) (lf 130307430383788) (lf 11677769774)) (node (lf 160535408902178) (lf 14832738445) (lf 3309861) (lf 133056342933606)) (node (lf 11879686315) (lf 16443482325) (lf 3457387) (lf 11879686315)))) (node (node (node (lf 1335435) (lf 11812593830) (lf 118761685827734) (lf 3416479)) (node (lf 936845490254913676) (lf 4094124061) (lf 893029) (lf 11677319198)) (node (lf 120409073868947) (lf 13490512009) (lf 7852679253) (lf 119859250413626)) (node (lf 100617059360903) (lf 5436465225) (lf 3473729) (lf 100617059360903))) (node (node (lf 13356032135) (lf 1378133375235407890) (lf 51133398212635) (lf 95667175669776)) (node (lf 12013756563) (lf 581699) (lf 1908841) (lf 1491107)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 208914994659388) (lf 15704342595)) (node (lf 58827026571307) (lf 63227757748243) (lf 3490127) (lf 58827026571307))) (node (node (lf 5033385995) (lf 12148170901) (lf 6241869853) (lf 1335448)) (node (lf 100615582834823) (lf 1876181) (lf 15839617226) (lf 15436374118)) (node (lf 88521223381137) (lf 7315497035) (lf 3490077) (lf 133055269191766)) (node (lf 129205167022219) (lf 8929206034056095482002) (lf 3514795) (lf 129205167022219))) (node (node (lf 3154370577) (lf 1414163272303001626) (lf 6376054815) (lf 10940022812)) (node (lf 972865490711134344) (lf 127008023109831) (lf 202317388120144) (lf 133052584837166)) (node (lf 1417385) (lf 44535523139655) (lf 3244331) (lf 1417385)) (node (lf 12685025453) (lf 1761367) (lf 3441009) (lf 12685025453)))) (node (node (node (lf 873787397950750854) (lf 3288719377) (lf 5973401673) (lf 3359103)) (node (lf 1543675923) (lf 103916399665309) (lf 2007269) (lf 1597470)) (node (lf 981886983818403986) (lf 14564270217) (lf 134706416615604) (lf 128655343566906)) (node (lf 6715398561535624495238) (lf 114912858316945) (lf 3195205) (lf 6715398561535624495238))) (node (node (lf 92919001325703) (lf 133602945179827) (lf 12765570287955624935450) (lf 13087408144)) (node (lf 86321931657363) (lf 1630403) (lf 128108608430249) (lf 1335363)) (node (lf 18144022454295) (lf 129206375243915) (lf 3187075) (lf 117661569302606)) (node (lf 58827026554891) (lf 133605092925651) (lf 3359063) (lf 58827026554891))) (node (node (lf 13624254603) (lf 1098981675319574676) (lf 14832853205) (lf 1245251)) (node (lf 118209782145159) (lf 56630687899719) (lf 15772237994) (lf 16241680498)) (node (lf 1335331) (lf 14027432139) (lf 3522847) (lf 128657491050586)) (node (lf 8633913991695749628042) (lf 6241853525) (lf 3342691) (lf 8633913991695749628042))) (node (node (lf 5301854219) (lf 103916399583387) (lf 1810641) (lf 10469531676)) (node (lf 50029859676187) (lf 7896134315035445444742) (lf 1990771) (lf 13825917006)) (node (lf 1876141) (lf 5436465223) (lf 3522863) (lf 1876141)) (node (lf 15906349229) (lf 52232775721031) (lf 3359091) (lf 15906349229)))) (node (node (node (lf 581639) (lf 97318524526737) (lf 14564384921) (lf 3473791)) (node (lf 5570256915) (lf 103916332482716) (lf 1612345848116297766) (lf 827422)) (node (lf 51129505521691) (lf 50033081294923) (lf 958553) (lf 14362894422)) (node (lf 11342766217) (lf 14027399313) (lf 3162439) (lf 11342766217))) (node (node (lf 110512261177481) (lf 102816619585683) (lf 120410684874907) (lf 9664503824)) (node (lf 954862087250813074) (lf 1646787) (lf 1925227) (lf 14362001443)) (node (lf 6375612447) (lf 129207314768011) (lf 3326211) (lf 126457662455886)) (node (lf 90068884532266470469812234) (lf 133604958691475) (lf 3359067) (lf 90068884532266470469812234))) (node (node (lf 909820593553113227) (lf 12282380438) (lf 121510733389981) (lf 14630977626)) (node (lf 963870386017198214) (lf 98531217785703672605851654) (lf 892973) (lf 13087653934)) (node (lf 811043) (lf 14832771277) (lf 3326241) (lf 15705350250)) (node (lf 7315234859) (lf 16443416787) (lf 3457383) (lf 7315234859))) (node (node (lf 9961593105863934033926) (lf 103366643826842) (lf 120960776274080) (lf 119857237147676)) (node (lf 32437673615371) (lf 5436416071) (lf 1666395090623021106) (lf 1876150)) (node (lf 56628003266567) (lf 114912858300615) (lf 3359035) (lf 56628003266567)) (node (lf 26941189349415) (lf 12617996333166656897046) (lf 3252619) (lf 26941189349415))))) (node (node (node (node (lf 1335431) (lf 96768768688294) (lf 118211661586583) (lf 3219847)) (node (lf 792721505079361672) (lf 4094124061) (lf 1876069) (lf 133051376877596)) (node (lf 102814874558603) (lf 14027399367) (lf 16309174450) (lf 13087752250)) (node (lf 127005338443943) (lf 13893189830) (lf 3375425) (lf 127005338443943))) (node (node (lf 13355786375) (lf 97318323159184) (lf 1794139) (lf 9663922192)) (node (lf 10403111059) (lf 401441) (lf 15571148966) (lf 11677319203)) (node (lf 121506572181645) (lf 99740291179273090748661770) (lf 7315628093) (lf 1876163)) (node (lf 1044931881915957384) (lf 63228026200147) (lf 3342667) (lf 1044931881915957384))) (node (node (lf 352267) (lf 8929043885775664726162) (lf 1810525) (lf 10470227996)) (node (lf 1252047976952643590) (lf 1876169) (lf 1630362445917274154) (lf 1335397)) (node (lf 2214846481) (lf 1679437) (lf 3383707) (lf 15369683030)) (node (lf 102816082649227) (lf 8043744303020015894674) (lf 3244381) (lf 102816082649227))) (node (node (lf 112711552868493) (lf 33539064487963) (lf 6376087631) (lf 16241590386)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 7315726385) (lf 15369355310)) (node (lf 1384611) (lf 15906480269) (lf 3326245) (lf 133056611369066)) (node (lf 12684992683) (lf 14832803989) (lf 3285391) (lf 12684992683)))) (node (node (node (lf 1597579) (lf 11745444006) (lf 118211594469526) (lf 3441021)) (node (lf 936845490254913672) (lf 4094009373) (lf 958565) (lf 1490974)) (node (lf 120409073868939) (lf 14564335817) (lf 958549) (lf 12483076154)) (node (lf 127005875364007) (lf 5436465169) (lf 3522881) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 1378164161560985618) (lf 52232909905995) (lf 12214992912)) (node (lf 14161240211) (lf 614467) (lf 860263) (lf 12482723875)) (node (lf 8117414157133615939724) (lf 113813212455051) (lf 208914457788476) (lf 15705071722)) (node (lf 58827831877675) (lf 102158438002440724053245970) (lf 3244369) (lf 58827831877675))) (node (node (lf 5033517067) (lf 16443154611) (lf 6241820701) (lf 11678187566)) (node (lf 118207768879239) (lf 1026937276964864194) (lf 15839617194) (lf 15704342563)) (node (lf 10805813401) (lf 6241787981) (lf 3359007) (lf 14630559834)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3162467) (lf 6862972516324592599178))) (node (node (lf 5301854225) (lf 1414163272302936090) (lf 6375989279) (lf 95667980976156)) (node (lf 972865490711117960) (lf 118211393151111) (lf 202317388120112) (lf 12483739706)) (node (lf 1482921) (lf 52232238784587) (lf 3309867) (lf 1482921)) (node (lf 11879686285) (lf 52232775721043) (lf 3457393) (lf 11879686285)))) (node (node (node (lf 1105927) (lf 401455) (lf 14564384981) (lf 3383707)) (node (lf 3422740499) (lf 103916399599773) (lf 1892455) (lf 13825064990)) (node (lf 981886983818403978) (lf 15638012041) (lf 134705476960436) (lf 133053390143546)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3227973) (lf 8486285992611741450374))) (node (node (lf 110511187370119) (lf 102816485367955) (lf 12765570287405265141786) (lf 113259361976336)) (node (lf 99516071190675) (lf 1663171) (lf 128108541542600) (lf 1597603)) (node (lf 2214846491) (lf 129207314800843) (lf 3195139) (lf 119860592590926)) (node (lf 58827831861259) (lf 118211795902611) (lf 3408215) (lf 58827831861259))) (node (node (lf 11476885643) (lf 100617327796375) (lf 14832853197) (lf 1597592)) (node (lf 819738705199775878) (lf 56630687948871) (lf 1941613) (lf 12215238702)) (node (lf 319523) (lf 14832738507) (lf 3178785) (lf 133055537627226)) (node (lf 1417261) (lf 7852499029) (lf 3359079) (lf 1417261))) (node (node (lf 3154370567) (lf 102816351084699) (lf 1777873) (lf 13087506460)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 1666395641519816786) (lf 14362787926)) (node (lf 1876149) (lf 5302214727) (lf 3162419) (lf 1876149)) (node (lf 15906218125) (lf 52232641470535) (lf 3391859) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 119311441666201) (lf 3506559)) (node (lf 5570453523) (lf 103915929829532) (lf 1612345848116068390) (lf 1875998)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 860249) (lf 14630469699)) (node (lf 15637749927) (lf 941365585509941392) (lf 3211591) (lf 15637749927))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 120960977617098) (lf 15369109520)) (node (lf 954862087519248530) (lf 1679555) (lf 59930565173323) (lf 14362632278)) (node (lf 2080595991) (lf 8043708269824413548682) (lf 3350935) (lf 128656685744206)) (node (lf 102816082665643) (lf 133605361377491) (lf 3391835) (lf 102816082665643))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 14832803997) (lf 1245285)) (node (lf 963870385950048390) (lf 98531217821732469624815622) (lf 130307900154029) (lf 113261375242286)) (node (lf 1368227) (lf 15906513101) (lf 3178789) (lf 16241279077)) (node (lf 4094042157) (lf 14295916693) (lf 3506535) (lf 4094042157))) (node (node (lf 1187857) (lf 103366643761306) (lf 63229100089443) (lf 10469810204)) (node (lf 50029859659787) (lf 5973286983) (lf 134706483585203) (lf 15436529766)) (node (lf 1324083581831888902) (lf 114363102478534) (lf 3391803) (lf 1324083581831888902)) (node (lf 3288719403) (lf 12617996333166656798742) (lf 3375481) (lf 3288719403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b23b4c3bf0811 0x102a3b5c21b042e 0x127227fc25d09fe 0xb3a3b6c15702ba) (w 0xc1c1c1476f861e 0x1dac2794771870e 0x1dd630b85d68ee7 0x161a2a7c6170a9d)) (q (w 0x4040a047778c2e 0x1dee1ca83828ef3 0x9f22c7c5450b1d 0x180c300477d81e2) (w 0x180430185ec8eff 0x180620f82ce8bdb 0x14823c0c6170ae1 0x4043894783895e))) (q (q (w 0x185429847858ea6 0x1dd42ff47878a8e 0x1e2625787830936 0x15922bec6170af9) (w 0xaec0b285990b96 0x1e363c385fe8f17 0x12843c7c5410bb9 0x1e363c687828f23)) (q (w 0x10fa2b8c7770ae1 0x101c1c34793866e 0x1e5e0cf84ba8f2b 0x1dba3ccc3bf087d) (w 0x1e761c2879b86aa 0x17a23cfc3550709 0x1e8e30a87a18c2e 0x1e96257853109e6)))) (q (q (q (w 0x3243d3c24104b9 0x1eae12085068f53 0x133a2aac5450aa9 0x72410747ad8352) (w 0x9fa3d8c18d0f5f 0x8fc12e47b38352 0x1ede1c483848f6b 0x14c23dcc23f04f5)) (q (w 0x154c2a187bb8c3e 0x1efe16883848f7b 0x1a423e0c2d107f5 0x9723e1c68d0392) (w 0x33c20647c58182 0x1e763ce83868f8f 0x1dca3e4c339070d 0x147c2794773895e))) (q (q (w 0x1f360c884a88f97 0x1f3e0b182430029 0x15da3e8c3990709 0x8bc2af85778c0a) (w 0x9402047d382ca 0xc1c187840c8fab 0x175e3d085d6861f 0xa0c3be47d789da)) (q (w 0x1f662fe85968efb 0x171e22982bb0b8e 0x523edc18f094d 0x16aa3eec71d0d7e) (w 0x17342d647df8be2 0x182c30685888b5b 0x119434d47e18552 0x41408480148fc7))))) (q (q (q (q (w 0x1f9e30b85bc8fcb 0x1c323f4c60d0afd 0x1f9638386b10fca 0x1b0e39086c30029) (w 0x1f940858103020e 0x1fae3f386088fcb 0x1fb638386b10029 0xdfa3f7c397059d)) (q (w 0x115c3f747f185da 0x186e30d85308fdf 0x15ca300c4190c01 0x2c08a47f38a82) (w 0xe4c1674115822e 0x1a5c2368734822f 0x3c00981108feb 0x11bc23586988fef))) (q (q (w 0x1b2400a47f58fea 0x10fa3fcc2cf0d93 0x9b23fdc2b70572 0x123426147fd8452) (w 0x180c2dc47ff8912 0x200630b85b48b73 0x1ab637986ad0029 0x15cc401c5f10c39)) (q (w 0x15142ba45738a62 0x7060e0820a8aeb 0x182a402c18f04c5 0x150c2a948078c1a) (w 0x1d1c35f81788a87 0x1afe2c982ba8aa7 0x14fe0b2853f0acd 0x9ea2b3c4950a05)))) (q (q (q (w 0x102a404c27d00ae 0x58c131480b8782 0xae4207480d82be 0x724268480f856a) (w 0x204e05680149023 0x16a240ac18f0419 0x18342df48178c2e 0xe1240dc5b71033)) (q (w 0xb841c2481d85da 0x1a3423686e0903f 0xbe615a82f89043 0x208e34f846d0e8d) (w 0x209636f846f0d19 0x1d0a3f1c7e30d31 0x1f8e3f1846d08d2 0x10fa413c3930705))) (q (q (w 0x11b438e48298672 0x63c107482b8d2a 0x20be1d48752905b 0x14c415487770c29) (w 0x19ba418c2930eef 0x12bc24f48338526 0x1aa436e8014906b 0x203c4068014906f)) (q (w 0x1c6435d8014901b 0x20e623f86a28d77 0x93405f483b8d4a 0x20f624a8500817f) (w 0x102a41fc1c70415 0x210e20c8841876e 0x187a0cbc15f032d 0x8f412e461f8b9a)))))) (q (q (q (q (q (w 0x15042f748458192 0x124c1af84e4908f 0x212e30b85e09093 0xbc41c2484d8bfe) (w 0xa340d9826e909f 0x17e630185f890a3 0x1782429c053010d 0x17d22f0c4ef0f42)) (q (w 0xbbc1c245f58c2e 0x215e2fa85e890ab 0x14ca42cc1bf0415 0x42af885b8c0a) (w 0x6b40da885d82ca 0x217e30685f6836b 0x1762430c5f50bfd 0xfa2ecc5f70c1a))) (q (q (w 0x8a412c4315862a 0x14d429980008bef 0x14d618382f88a67 0xe12431c8070bd5) (w 0x142c27d48658056 0xe1c29a838290cf 0x21a60f281d28a6b 0x160a435c05b0501)) (q (w 0x15f430445458a8a 0x15c02c84d490db 0x21c619b838690df 0x16322d4c7a10b51) (w 0xb410645418a82 0x21ce0e4820a8f43 0x11022a0c5410bdd 0x17c42f245ef821a)))) (q (q (q (w 0x82a2c0c5810bcb 0x21de0f3887583da 0x9ba43cc19b0415 0x178a2c0c4c70b02) (w 0x151413545e38c1a 0xadc15c844490f7 0x168e30285a290fb 0x11123f7c4550fdd)) (q (w 0xa04358487f866e 0x14ba358c01502c2 0x11ec1c2488189b2 0x221617183849107) (w 0x102c1708417059d 0xb842064887881e 0xefc22248898836 0x223626c84f09117))) (q (q (w 0xe1a2edc6030bb5 0x115c221460385da 0x224622b82ce911f 0x103a449c457087d) (w 0xb3a44ac029005a 0x15c105489787c2 0x226e0b982269133 0xb3a44ec4170819)) (q (w 0x103a44fc4170836 0xf6c16748a185de 0x224622a88909147 0x88e112816d0445) (w 0x89620484390701 0xe0a452c37d0811 0x179426348a780b2 0x22ae0ca84a69153))))) (q (q (q (q (w 0xe1a08bc397022d 0x193400a48ad856a 0xadc456464d8cae 0x151c304852e915b) (w 0x442d85928a8f 0x94c28b485b8576 0x59e0b38014915f 0xa02458c23f04c5)) (q (w 0x15f42f448b3847e 0x1b7c23586e0916b 0x1b8423286e288d7 0x22e61df840a916f) (w 0x14023e3c6010f8d 0xee422088bb87ca 0x22fe19b837e917b 0x230620783090815))) (q (q (w 0x1daa461c06d0c5d 0x1102462c2110416 0x141a463c44506ae 0x8cc12e48c9847e) (w 0x233630685509197 0x10c4467c8190c31 0xc8442d48d18a62 0x1641a0431d863a)) (q (w 0x16f2469c441087e 0x16f621885478a8e 0x10246ac4d90985 0x16fa46bc027061a) (w 0x1f642d748cd919a 0xf443ecc3910576 0xe8c42d48d98606 0x108416748db8756)))) (q (q (q (w 0x3d421a48dd8846 0x94c13d48df863e 0x3cc0a048e1849e 0x21e643c820e91c7) (w 0xe0a472c6190a61 0x149c15448e78636 0xe241cc876b09e2 0x10dc219831b0706)) (q (w 0x18342c385e90b7e 0x14c430a86190c2e 0x1dea293c0f10752 0x15940b245bf8656) (w 0x23a6148878a8acb 0x1412475c23f0a05 0xa0c13f48ed8452 0x23c60e688b291df))) (q (q (w 0x19ba0cdc19b032d 0x14ac22682830262 0x187c2dd48f38a52 0x1ef43bc461f8a62) (w 0x23d60c482608f7b 0x182e305860d0c31 0x23de29486198a62 0x193a2cdc59b0575)) (q (w 0x182429548f981d2 0x23f601684a691f7 0x13940b684bb094a 0x200c2ee48ff8592) (w 0x1776257849b0a62 0x1352401c0d10c9d 0xb2437384e503d6 0x187630e85309203))))))) (q (q (q (q (q (q (w 0x177437445f18be2 0x1f5e3eb849a8bbb 0x14ba481c5cd0b75 0x1f3a482c5310c16) (w 0x15143104907839a 0x52138c53104e2 0x102c17b80a90676 0x182429449098812)) (q (w 0x19bc30a844d0c2e 0x7d40fb81310a62 0xcec00a84e5015a 0x135c36e86e70d52) (w 0x183630688e49217 0x15402c861911e5 0x1b8c45b890b067e 0x141c16484d70dba))) (q (q (w 0x14041f283e90a12 0xcf4409844091e7 0xf8c1f2890911e6 0x1b7435485010a0e) (w 0x17b427648139202 0xac20548f38f06 0x1e8c29849018812 0x24260a9847c8f47)) (q (w 0x182e298860b0a55 0x1b5c11f86d90512 0xf8c48088b71217 0x135c28085070a12) (w 0x115421f490d9026 0x11ac485490f921a 0x141c28483e31202 0x243448783370a02)))) (q (q (q (w 0x73a409c81309ae 0x9ec36c490b84ee 0x129c12b8194921b 0x5b4272490f8976) (w 0x23fc164840b121e 0x141c1f186a90dce 0x52487c8130a02 0xbd40ca833b0482)) (q (w 0x12ec26a84a5094e 0x243c272816d03d6 0x1b9c47f82c90dba 0x204e40985070d52) (w 0x23fe48082f70811 0x982487c4110811 0x244e01689118056 0x1a3248ac24f0a2d))) (q (q (w 0x65a48bc26d0202 0x96c12e89198052 0x9740b789189237 0x15c485491984b6) (w 0x140448a85069217 0x204e3738813122b 0x243614182891219 0x193a48ec35f0705)) (q (w 0x54c327491f883a 0x13bc491c76b1243 0x14c430a86170bd2 0x247c492c47d0c2b) (w 0x1b8c1c186df08ce 0x249e37484af077e 0xaec2e786050b25 0xe3428784850b27))))) (q (q (q (q (w 0x177c27687830936 0x185c2e685e90bfe 0x12bc1fd85b50b76 0x12143eb45b585ae) (w 0x18b42e5838f0ba6 0xaec32781530b32 0x104420a841308fa 0x1b7c23582d70b6a)) (q (w 0xd7c49386e10706 0x1b6c1a3835906c6 0x12f427a86e50d4e 0x12bc40983a109ae) (w 0x53c32745b58dd2 0x16f22efc66f0b77 0x20cc26a844d0636 0x7ac327814f0cde))) (q (q (w 0xed445b847d09ca 0xf641ed83b90dc6 0x16d437386dd059e 0x185e26b88130742) (w 0xe243ebc7a309d9 0x22dc30b84d7095e 0x16d416783b9076a 0x1ba440986dd0dce)) (q (w 0x185e257849a8b6b 0x972493c1530c59 0xc6c26a49298156 0x2c0e784d49257) (w 0xb3c1e3835909be 0x13544858442925b 0xb3c1ac836309be 0x165c15d490b8772)))) (q (q (q (w 0x5419d82f48b2f 0x135425284a7005a 0x24be0b681eb0976 0x1294253802d05e9) (w 0x12aa499c4ad1263 0x1e5c255493585e2 0x18342bf4797894a 0x404306c26f0aff)) (q (w 0x73436c868d0512 0xd6423384d50352 0xbcc16786df002a 0x1aa41da83c305da) (w 0x24de40986dd0dce 0x145c49cc25304f9 0x24b405780b10a06 0x204c36e86a9078e))) (q (q (w 0x1b9c3cb8937084e 0x24bc272492d8b6a 0x1aa449682c9077a 0x1e5c49b88130dba) (w 0x23f2496c5b50dce 0x15c0b780150976 0x140c26a84430a2e 0xb3c485835906c6)) (q (w 0x24b437183b9078a 0x1b7437386a90f2e 0xe0a2dac5b51026 0xcb41c148138676) (w 0x24b616781171217 0x12e2449c3311125 0x40421a44b9833e 0x16662cc82ba925f)))))) (q (q (q (q (q (w 0x2452413c32d104d 0x17342e249378dce 0x24ee08784448b8b 0x1ba22d5c5f10b55) (w 0x2ec1f545f18f1a 0x24f620b88fe87d7 0x245a49fc6dd08d6 0x1b5c11f86d90512)) (q (w 0x14c431085910b06 0x16c19f45838452 0x14a22c8c4cf099a 0x141a48bc4db0896) (w 0x15fc13649418b06 0x200e40186d68aff 0xe241c7892708f9 0x16ae2d5837a924f))) (q (q (w 0xb5c2d589270c9d 0x1e4c18d86df0dd2 0x24dc28083e5087e 0x16ae37089410dc6) (w 0x24dc2d583e30a01 0x11543c988fe8b57 0x1b8c2d58943882e 0x16ae36e89371282)) (q (w 0x250645b84550f25 0x1b8c4a2c4690d19 0x250436e8943128f 0x16ae49b85ab127e) (w 0x233e29888cf0865 0x24c249bc2d706f5 0x73c480816d0976 0x11040568277002a)))) (q (q (q (w 0x22aa49fc05b067e 0x73c120816d0976 0x24fc17887cf002a 0xb241f183e50f2e) (w 0x22ae02d85070a02 0x9ce13981e7039d 0x1b7437386a91155 0x133c26686e7122a)) (q (w 0x10222d5c5b50b56 0x160c37146a985da 0x1b9c16783dd0a06 0x160e45b85ab0dba) (w 0x2fa3eac19d0fa9 0x58c12440bf8146 0x6560af81948493 0xf1a289c4950a25))) (q (q (w 0xad417a43c78572 0x91e0b1824685eb 0x73a1e5c2b90795 0x5840e941cf82c2) (w 0x7460b081d083a7 0xf2219fc2b7067d 0xae41e643c98572 0x6660af8198879b)) (q (w 0x145217bc2b505ed 0x58c1224515892a 0x145e24a8516848b 0xd0a0eac16103a9) (w 0xadc1a04343856e 0xd1615b83448683 0x12da3cdc2b70f35 0x124425d44b78922))))) (q (q (q (q (w 0x139624984e48977 0x138a270c49309c1 0x58443444e38926 0x22ae1f288ae90d3) (w 0x6ea139c16304e5 0xab416f41bb82b2 0xca6157832885bf 0xc92193c2af064d)) (q (w 0x5640de4325855e 0x8be0ad822e837b 0x5fa116c15b0459 0xac41d8417f82ae) (w 0xebe15883ae8763 0x6020dcc1590371 0xab416e418182ae 0xb6e15682da85bb))) (q (q (w 0x1202241c15d0905 0x574242448182ba 0x210e0658842890b 0x23d23bcc4690ef1) (w 0x56c3e948af819a 0x1f4e15888d882b7 0x6d2443c80f110d 0xabc18e41b582b2)) (q (w 0x236615888da863b 0x229dc53b0001 0x14dc000453d8a7a 0x629c80008a6f) (w 0x59229cc55f02c9 0x158c0b2455f8ac2 0xaee2ca82ba82cb 0x1532298c6210a61)))) (q (q (q (w 0x18142e7454d8b9a 0x158e302859c8ac3 0x15aa2b4c6050ad1 0x181c29b456b8c0a) (w 0xaee30382ba8a6f 0x157a000c5fd0001 0x17f42cb455f8bfa 0x165e2f385d08b2b)) (q (w 0x156a0b2c5e702c9 0x172c2d0455b8b96 0x16862e585b08b3b 0x166229dc5cb0a75) (w 0x16142ae45998b96 0x14f62c2853c8abb 0x520afc15f0029 0x55400a416b82d6))) (q (q (w 0x5860b0801482ab 0x520b1c1630029 0x1ad400a416982d2 0x16c636380148b0b) (w 0x522e5c68b0029 0x1b5400a45cd8d9a 0x174633680148b9f 0x522f3c6d10029)) (q (w 0x1c0bc40158c56 0x360068178800f 0x5e2008c01102f1 0xacc24141798d6e) (w 0x120615984808907 0x120a242c2b30909 0x122424044838912 0x121624484848903)))))))) (q (q (q (q (q (q (q (w 0x22aa2fec7270d91 0x1acc0aa4605892a 0x1616155858482ab 0x5e22d8c7250b61) (w 0x1a542e541798e4e 0x173639585cc8b97 0x17422e7c7330b9d 0x1cbc2f345d18cee)) (q (w 0x5631a80148bcf 0xb3c1da83b90b05 0x160e37386dd0b56 0x181e20a84130b31) (w 0x16e42e9862187f6 0x1b942ee861b090a 0xe8425e84f50db6 0xb5c2d58583068e))) (q (q (w 0x22dc370892d0dbe 0xb2437486e70dba 0x209c36f45dd8b06 0xe6c3b9462b88ce) (w 0x93405e466d8712 0x3c4337814f0262 0x10dc139847d089a 0xd6c19a83570862)) (q (w 0xe8426684cf0636 0x936281862b0592 0x932139c2d106fd 0x1874423866d123e) (w 0x18ac37488e51032 0x13fc36b424d8786 0x16d448f824d1006 0x1b8c2ee85830b56)))) (q (q (q (w 0x10dc09f8400849b 0x239430d88190b72 0x93419884cc866b 0x1e5a126c5830b6a) (w 0xef419f816105e2 0x13fe02d82cf0772 0xf1a2c1c1930489 0x1776058816305e6)) (q (w 0x129c057802d02bd 0x94c25d81cf04fa 0x140c28b816f02e6 0xb2419887970bba) (w 0x16ac37386dd09fe 0x16d426684cf00b6 0xc7c49b424d849a 0x18ae26c84ec89ff))) (q (q (w 0x1a2e12686eb095e 0x201c27782a10a55 0x1ace30e88e5108e 0x142425784d9128a) (w 0x1bac37186e90a02 0x211c34546b5849a 0x24941c486e90c3a 0xf6445b84d9095e)) (q (w 0x1ba435a83db076a 0x1b9c167824d0dd6 0x2084359468b8dba 0x58c26c8901095e) (w 0x234c28483e30672 0x141c28080ad087e 0x1a2c1dc88bd08aa 0x1ba436e86e7059e))))) (q (q (q (q (w 0x65a345c24d0dd6 0x1c0b146b5804a 0xcbc1c146b7801a 0x18b403786de8d8f) (w 0xc0c3c546c98d1a 0x9f40f381d08d9b 0x2c05786d18502 0x1c963c385868dab)) (q (w 0x2064296877d0865 0x1df63c388e50c12 0x131a455c7a309e1 0x150427848db84d2) (w 0x23d612e86d68a83 0x200c492c17b04c1 0x166c17e849f0dae 0x864058853f078e))) (q (q (w 0x143c27684ef0a06 0x1acc2f4878f0a12 0x1b6c37287870c3a 0x20da24fc4af0d4e) (w 0xe141c182ef065e 0x22dc36f83c30726 0x245426c849f08ce 0x1bac37486e70dc6)) (q (w 0x1a2c1a382c9049a 0x19b423587a2893f 0xcac1c149378726 0x11f420883fa927f) (w 0xb5c3dd86151206 0x24dc49f86df08d6 0xe841df84af0dc2 0x127c22b891509b2)))) (q (q (q (w 0x1ba4373868b0592 0x22ea24fc24d0dd6 0xf74283461587b6 0x179430e468b8a06) (w 0x1b8a45dc6eb11aa 0x11ac23383b511a6 0x22da49bc6dd0dbe 0x1aca4a0c3b9076a)) (q (w 0x14044988509095a 0x250e37584d90dba 0x250c4a4c8030815 0x1a324a5c24d093e) (w 0xc7c3cb82d1066a 0xee41da86e30dc2 0x127c36f86e70742 0x250a4a6c24d0dd6))) (q (q (w 0x9344a6894b082e 0x1b7437382cf093e 0x252e41989049287 0xe644a6c76b09e1) (w 0x17a4473894f8712 0x14fa4a8c4d90f0e 0x142429589538522 0x1b9424185010baa)) (q (w 0x1e1c30484f50d4e 0x25544a888ba92ab 0x254637584d9092e 0x53c3b588330551) (w 0x25560a1864f02a6 0x17a44a7895788fa 0xf6c1ec87870b0e 0xb3c24f894312a2)))))) (q (q (q (q (q (w 0x1bac26c86dd0dce 0x185449b4943849a 0x208420b86a8926f 0x9344a18941126e) (w 0x1b7437382cf093e 0x14bc3f58434926f 0x2506146844d01ee 0x250e1bd82d10f2d)) (q (w 0x254637387bb0b5a 0x14024acc44d11bd 0x205c4a1495b8742 0xe6c3b584f10bd2) (w 0xd5c1c149438712 0x257e1d0891492bb 0x111c23088330b7a 0x237a4b0c2c90dce))) (q (q (w 0x19bc419844d0a8e 0x258423e85bb0d1a 0x1b9c18f84d91286 0x9343758937093e) (w 0x111c230894a8a8f 0x20cc226890491bf 0x11f44a1c5bb0cde 0x1b7c1c984d911be)) (q (w 0x93437589370a8e 0x237e05883c68a8f 0xaa24a5c19304c1 0x218c29545418a82) (w 0x1e5c1d087c092c3 0x1b843dd8903122a 0x100c3cb49638dce 0x127c48f896292cb)))) (q (q (q (w 0x151c20889370592 0x259e29e85b28a8f 0x24124b4c3a10a09 0x25ae375890589b2) (w 0x1dac455c4d91155 0x93437583890736 0x13c192496d926e 0x120c1c684c3098a)) (q (w 0x14fc2ea85a70b36 0x113c28d821909da 0x20cc297852b0552 0x1a9c36d86e50cde) (w 0x193c0a1814f09b2 0x17a44b1841108fa 0x1e1c2f188070b0e 0x127c24b84f511ca))) (q (q (w 0x1b8c22b83470592 0x1bac4b689370a8e 0xefc48a424d849a 0xb24373824d12c7) (w 0x93649b85470dc6 0x20722a3c355087d 0x22dc23386df0726 0xefc23548b78dc6)) (q (w 0x115c1aa8393087e 0x11ae49f846a92db 0xefc21f832b1049 0x22dc22b896d08d6) (w 0x93624f8937049a 0x11ae3dd85430281 0x20cc24fc6190a59 0x142c22f8447116f))))) (q (q (q (q (w 0x1b7437382cf0dda 0x11543718945049a 0x24de36e86e7059e 0x1a323f5c7eb0865) (w 0x25161d4843301ea 0x16f626c831f0b79 0xa3407b87eb0a59 0x18243f389448fd7)) (q (w 0x13b42d4837a928b 0x217c11484fa8b53 0x16a23bec8e50efa 0x135c27281eb1256) (w 0x1ba425782d70b22 0x18822d4c6df0dba 0x12043cb85d305a2 0x1eec42f890309ee))) (q (q (w 0x14b2310c49711ca 0x142c2268293128a 0x188430489169257 0x1b9437385a90f0e) (w 0xea425e84270db6 0xe2412686ed0a16 0x193c05d812c8b53 0x133248bc2a90506)) (q (w 0x10c4294831b09ae 0x161c2c487e7100e 0x51c2938916928b 0x11f41cc862d0d1a) (w 0x1dac495866f0e4a 0xb3c23e85a90732 0x1bb449b86dd0dce 0x1dac1544527849a)))) (q (q (q (w 0x20cc2268921128a 0x149c0a185bb0cde 0x93437683a90a16 0xa4c3f0852c8a4f) (w 0x14aa2d4c50b089a 0x135c27281eb121a 0x1b7427d82290b22 0xe844a4462d884e)) (q (w 0x2394304885f0c5a 0x934376850b0f0e 0x1f860f584e48e4b 0xdf4486c4cd09aa) (w 0x200c47c49178812 0x11f4392891707be 0x24dc36e86e7059e 0x16a2293c5270dc2))) (q (q (w 0x149c2ef81431246 0x1ba2293c24d0dda 0x24c437445a98f2e 0x1c9618f89508bbf) (w 0x12bc4a786e90dbe 0xe243c386b30bd2 0x1bb4285893708fa 0x149c37584d9049a)) (q (w 0x149c37584d91286 0x1f1611487c48a4f 0x149c401c4210c9d 0x149e36e86e7059e) (w 0x235247cc9330a41 0x142c23f8783109a 0xb4416b85a8909b 0x10fc18d837b0b53))))))) (q (q (q (q (q (q (w 0x245e3dd85ad0dce 0xbc36b80cd01cd 0x1baa490c109106e 0x14ac26b84d9099a) (w 0x248621e89211066 0x193a2d4c6e70b51 0xdec18d84431242 0x245c1ef83bb0b52)) (q (w 0x1e1c3dd86090b5a 0x1b9c16786df073e 0x16a61c4850b0dba 0x22ec3cb847f0dd1) (w 0xc6c45dc37d0dd6 0x1bb4373843f0f26 0x43c124825a922f 0xfc41b816f033a))) (q (q (w 0x248607480ef019a 0x1b9c18d83371175 0x248432748bb8dda 0xeec45d84430dae) (w 0x16a41cc891707be 0x1bb436e86e7059e 0x1b8c49b847d049a 0x16441b45a98a4e)) (q (w 0x240421f8441014e 0x20c245dc3b30816 0x50c2dd866f1246 0x248621e8382922f) (w 0x182e37584d90c15 0x22ec37089170b51 0x24dc36e86e7059e 0xb3c40185270dc6)))) (q (q (q (w 0x2082293c6dd0dce 0x20822d4c9471176 0xb3c29385a9082e 0x149e49b86dd0dce) (w 0x1e2a2d4c44d0fd5 0x1b823f5c4dd09b6 0xcdc48648038752 0x248e1d0840a9177)) (q (w 0x24ae07a844d0865 0x9f2494c0b11251 0x24de07889338452 0x2f22e0c5f90b81) (w 0x250e099812f0142 0x17c430d877f11f1 0xc7c46848f98dba 0xb7e00e82de91a3))) (q (q (w 0x14a24a2c3a10861 0x2ac1e5494989b2 0xdea4a7c40d0812 0xb9c20642df85be) (w 0x25b6068840c92a3 0x25be1a7834b06f5 0x25c6084833d0885 0x30427d822911e9)) (q (w 0xdec024832892e7 0x25ce4b983fc8653 0x16aa4bac2e70811 0x16ae3738915058a) (w 0x3aa4bbc50b1291 0xb0c2724979817e 0x133426a85b503d6 0xb4425684a48b6b))))) (q (q (q (q (w 0x12ac18584a692f7 0x25fe129851692fb 0x260626683570b21 0x91a4c1c2f30819) (w 0x2616140827f0496 0xb3a4c3c2e90819 0x41c13f498985d2 0xf224c6c1cd1317)) (q (w 0x224c4c7c443015e 0x264616484570662 0x20dc05380ad04b9 0x12b425486d70326) (w 0x110428585f10a42 0x186c3bf843f067a 0x136c145852a9327 0x174c2ea86070a7e))) (q (q (w 0xb5c1f884f70902 0x1044327892706f6 0x142c35386db0dca 0x29c05688f4932b) (w 0x17c44c982eb106e 0x17e440385ad132a 0xcf430d88e50f76 0x1b84220843f0636)) (q (w 0x20de29384bd0a16 0x1164337828d093d 0x25ca47ac50b088e 0x17e440385ad132a) (w 0x186c47287bb0b72 0xf2405784430636 0xb1447a88370742 0x142c37089910a4e)))) (q (q (q (w 0x11f241bc4bd0dda 0x188420886e90cda 0x16ec30e884711f2 0x1b943738527068e) (w 0x12f4285836b0db6 0x188637086e30752 0x23942fc88070c59 0xdac31082c30c36)) (q (w 0x1b8437183a90a16 0x142c2d486218cde 0x23d637086e30752 0x13ec21982670a59) (w 0x23942fc8819100e 0x23d422382678c36 0x1b8441b86e30752 0x14aa41bc6ed0a16))) (q (q (w 0x1bb428584d90512 0x20dc37588e5100e 0x25ec1fd48378db2 0x104c1e985f10a42) (w 0x14ac29684db0b8e 0x93417d86db0dca 0x141407887fc91eb 0x129437447fd8882)) (q (w 0xb4416b84ad11f3 0x171c1c5896f09da 0xbec36d86e50a46 0x1e2a4b9c427049a) (w 0x23d426e84db089e 0x1b6c372852b0a5a 0x23d612682fb0d4e 0x8644bdc51b09dd)))))) (q (q (q (q (q (w 0x25cc228859b0a7e 0x23d428787eb0a5e 0x201c2d688470512 0x1eec30e85b90efe) (w 0x1b6c372861b11ca 0x93417d86e10d4e 0x23d636c8837084e 0x25124b9c2890eed)) (q (w 0x16d42d589458636 0x23d437188371327 0x10d24cac8e51032 0x25ac18f84d911b6) (w 0x1b8c36c89950dd6 0x23942f1881911ea 0xcfc00583c691b7 0xdac2da85ab132b))) (q (q (w 0x93447a82c50586 0x6bc2b245ab906e 0x1bac18f84d9098e 0x178c36c86a70b56) (w 0x1b94224859911ca 0x1b8c46d844b0db6 0x20dc12682fb11ea 0x16d6062831c8b57)) (q (w 0x1b5241bc2d707f5 0x236e1e486d58162 0x1acc25684af0bbd 0x142c36e86eb09b2) (w 0x113431045df8dda 0x1b8c1d4877d088e 0xdac29385df1322 0x1bb428585ab0dc2)))) (q (q (q (w 0x1886211864e8bbf 0x1dce183877311f1 0x23d61c4839d0622 0x20c247cc61d108e) (w 0x53c0a9866f0ed6 0x23e423e49978286 0x23e632789970c42 0x111c22c88330a59)) (q (w 0x142c472880711f2 0x253247cc5df0dda 0x249c23e84d9073a 0x1df431684470dd6) (w 0x265c47c86e30752 0x177c16186210c9e 0x1b841b586ed0a16 0x201c30d85f90b56))) (q (q (w 0x177e30e884711ca 0x932316c6210499 0x18b423e48f591ea 0x23e628787ea8c5b) (w 0x2342493c52f0a5a 0x714272494d92be 0x263419f84d50b22 0x1164371894d0dd6)) (q (w 0x111c49382831066 0x1b6c37286e70dba 0x2394403836b0d4e 0xbec16282c30b56) (w 0x18b22d5c5df049a 0x177c47a85ab12aa 0x187442385310b1e 0x142c1d4877c8b57))))) (q (q (q (q (w 0xc4c188847c8bbf 0xe2c26d84ec8c5b 0x13341af847c8efb 0x257e198864f083a) (w 0x11f41c4839d0ee5 0x257c293889f0c5a 0x18742c7884712aa 0x16ac37386dd0a62)) (q (w 0x110c18d82de8c5b 0x1b642b2810b0b3a 0xa4425784b30712 0x1acc23e82891066) (w 0x247c26c89550a56 0x1eec2c788070b5a 0x18b4375853111ca 0x16ac1f686a70dca))) (q (q (w 0x22da16fc6ed0a16 0x142c16f844708b2 0xd5426642df8dda 0xc1c4a7459d86be) (w 0x1c94375462d858a 0x149c336859d0dd2 0x255423e83890c5a 0x187448f858f108e)) (q (w 0xb7c37185ab0a62 0xb14173894e8b3b 0x135c23085908c5b 0x14b429486eb1066) (w 0x111c472880712ee 0x1bb428582df0b3a 0x23d216fc36b0dba 0x245c23e459d8f46)))) (q (q (q (w 0x93420d859d0cdb 0x258a2cec5ab05be 0x1c9612682c50dce 0x253440c89930dd5) (w 0xb1422386e711ca 0x167412687250dc6 0x202216fc5ab05be 0x120427b459d847e)) (q (w 0x1c961a084428b57 0x234c1e4800b015e 0x1e8e11f825a8ee7 0x116e22e845b059d) (w 0x133426a83630fc1 0x157c2b681ba88bb 0x129401681948adb 0xf643cd47e1894e))) (q (q (w 0x137c02b81ce8f37 0x260a45bc4cd09aa 0xd743b748f581aa 0x263c21f476f87c2) (w 0x25360828440922f 0x6e24aac2890551 0x13da4afc5390ad6 0x149a4b1c61b0bf2)) (q (w 0x20da4c7c2c50592 0x141a41bc61f0752 0x101412e4993878a 0x164e2c98482932f) (w 0xb3a4a5c0cd1295 0x64c12d435d86ba 0x266e11f827c9333 0x237e28088df0a05))))))))) (q (q (q (q (q (q (q (q (w 0x14e24cec1f10115 0x9ca4cfc4850ac2 0xfec21889a18636 0xb3a4d1c8010fce) (w 0xb2448b46c78d8e 0xe0a4d2c8bb08ba 0xbb425249a7866e 0x26ae19589169353)) (q (w 0xc9a4d6c1eb039d 0x26aa2d1c6bf0b46 0x1342d149ab8592 0x168e19b89a4809b) (w 0x269616282e1129d 0x110a4d7c2e306fd 0x248619b87931242 0x167a4d8c50b0a59))) (q (q (w 0x86429f42bb8576 0x268e1d489a28b3f 0x23c24d9c357112d 0x34c20548f1821e) (w 0xcb43bd49b58786 0x26de201837e8ef7 0x228a4dcc3090f39 0x99c36c48a386ae)) (q (w 0x8a427e42678bbe 0x26ee17883868bbf 0x253249ac1931269 0xbc425449bd878a) (w 0x2ac35449bf8326 0x1e5a4e0c2ed081a 0xb3a4e1c4a50626 0x221416749c586be)))) (q (q (q (w 0x27261728384938f 0x10da4e5c3a907f9 0xe1418d82ed1006 0xfec37048038706) (w 0x200c16882ed0856 0x10ae2e28903070a 0x1baa401c3a907f5 0x268c196860912ee)) (q (w 0xbb418486e10a4e 0x263c08b87d10706 0x17c420886dd0dce 0x45c23e84110a16) (w 0x54436e86e7131e 0x1f424d1c2df0dbe 0x268c376824d0612 0x1b9c4c7811708fa))) (q (q (w 0xb7c36f81510dba 0x10ac3dd49a38dc6 0x934376850b0be2 0x263c08b87d10612) (w 0x1b7437382df0dbe 0x11f437189a30822 0x1b74373898f022e 0x10ae16f86df02a2)) (q (w 0x1f442df83090a4d 0x263c08b847d0856 0x1b7c0a886dd0dce 0xf0c204442b85be) (w 0x1f3c13e49a385c2 0xa2436c8103139b 0x17c236cc6dd0506 0x10c426d85250fa6))))) (q (q (q (q (w 0x171427984ef124e 0x1eec10885e90c12 0x1ba404784af0f0e 0xe0c171830d0636) (w 0x1a9c36d86e50fa2 0xb7c36f898f022e 0xbec03f86dd0dce 0x118422c85270dc6)) (q (w 0x10ae0a8842b088e 0x200a292c2c30f2d 0x149629282d10c3e 0x1b8429288dd0c9d) (w 0x1b9c20885f1123e 0xe12292c50b0dba 0xb7c36f898f022e 0x99a2f8c6dd0dce))) (q (q (w 0x269437083a90a16 0x11f422384610a4e 0x263c08b84f50a4a 0x1b7437382df0dbe) (w 0x263c4dc42678dc6 0x1b7437382df0dbe 0x2c36c4525849a 0x245430483c7124e)) (q (w 0x207c2f882e50f0e 0xbec292847d088e 0x1b9413386ed049a 0x263c08b86a70db6) (w 0x1b7437382df0dbe 0x1f0437042678b76 0x247c252841107a6 0x1ba423e834f0b8e)))) (q (q (q (w 0x12cc2dd84f112ee 0x182448184ad095e 0x1e1c3dd86b30bd2 0x45c36d86e50a16) (w 0x1b9c16f86df131e 0x1bac26c811b0dba 0x18842dd847c8a4f 0x248429386ed049a)) (q (w 0x1dac133842708b2 0x1b7c4c781170856 0x99e36e86e705be 0x19bc371844d093d) (w 0x10ae28582671066 0x142c21589a70c15 0x1b7c4c781171066 0x99c36e86e705be))) (q (q (w 0x10ac29286ec8857 0x45c231866c893f 0x1b9c16f86df131e 0x1bb412682c30dba) (w 0x149624f82670856 0x93429282c31175 0xb7c36f842b0dda 0x111c2c789568857)) (q (w 0x127c215896b0a62 0xb7c36f898f022e 0x99c41986dd0dce 0xb7e170840884cf) (w 0x10fa215c22904b5 0x2574167449f936e 0x149e11585328a4b 0x13922ddc35b00d1)))))) (q (q (q (q (q (w 0x57a2f8c51702e6 0x1032305c0290156 0x71c13f461f85de 0x136426887008c43) (w 0x1074206466d89ae 0x1b6614986708d4f 0xa0236ec1c90e01 0x6a410546df8392)) (q (w 0x136436e866c8dcb 0x12cc3f5466d8dae 0x1b9e03d86f48dbb 0x1ba614b82950019) (w 0x1bae07d80ff0a75 0x1f06230845f059d 0xa02109c2130ac9 0x1ab23e9c27f0496))) (q (q (w 0x207e37e8011001a 0x1a3a419c4610db1 0x1c40f491f80de 0xf8c1ec8500903f) (w 0x248603786f487c7 0xf1a4abc1c904fd 0x664107495d87b2 0x21a4107496b90f2)) (q (w 0x2bc21f4869841a 0xd0c1c149b78886 0x273e0c384a69373 0xfea4e8c3550685) (w 0xcfa40dc4371036 0x274e26a84cf06b2 0x9f240fc6fd103d 0x68446b49d58486)))) (q (q (q (w 0x264a4ebc089011a 0x276637986ad0f9e 0x276e13f80ad04f5 0x4ac09681f300d1) (w 0x2144436888093bb 0x176c24e486d851a 0x215e42b84ec93bf 0x16922ecc5d909ed)) (q (w 0x182c206455f8abe 0xf8422049e18812 0x2a40b143e1859e 0x110c1ed835c93c7) (w 0xe1c1c18307088a 0x1404127824486bb 0x27441c249e58a0e 0x1e6c20649d1870e))) (q (q (w 0xbbc4508387070a 0x102c18482f68f37 0x27a61e089e7881e 0x141a4f5c3bf0a0d) (w 0x27b61df8501049e 0xefc4f682450a0d 0x27c60e3898493df 0xf82431c8631101)) (q (w 0x84410543e1918e 0x27d60c6886893e7 0x11124fbc18f04c1 0x9f438549f9880e) (w 0x83a4fdc2830512 0x25aa4fec16102be 0xe141c182ed00b6 0x12ac0cf819493ff))))) (q (q (q (q (w 0x6cc1014195894a 0x22841ec840c9403 0x26b42664a0385de 0xbb425549ad89aa) (w 0x5bc124825c940b 0x2172503c261032e 0x11fc27b417d82fa 0xab415d82da9413)) (q (w 0x282e42f84fa8577 0x1d6a506c5750405 0x80a507c4911352 0x7dc02e45718ae2) (w 0x7d4272405d83d6 0x284e11488669423 0x103c20582e707c1 0x111c4404a15901e))) (q (q (w 0xf241ed8442942f 0x218c446493b9276 0x28660bd842a90c7 0x15d42a2820304d6) (w 0x28761ed83c89437 0xbe250fc0ab0a09 0xe641c14a218612 0x133c1ac84d49447)) (q (w 0x1c403d862686b3 0x1a5c0368636944b 0x28a60458a27944a 0x9fa447c331111d) (w 0x28461ac84cf1422 0xa2443dc87b0a61 0x6e429d856e9457 0x3400385ce8373)))) (q (q (q (w 0x57c1034a2d8ec2 0x5e4006800702c2 0x9d613a820a840f 0x2164103c011040d) (w 0xf6c1e54a2f8d3e 0x1c00685ca9463 0x28ce34f80110d3e 0x28d60c680cd04c5)) (q (w 0x111243bc87704fd 0x25f417a4a378162 0x28ee1ed83c69473 0x21a201bc03701cd) (w 0x21da51ec20f0386 0x6341064877837e 0x29062ea8482947f 0xc7c1bd4a438a7e))) (q (q (w 0x11144638340948b 0x29260c68262948f 0x1d021dbc3b7059d 0x142c3b34a4b8a16) (w 0x293e2858644949b 0x1bfa528c2d70de9 0xd840354a5388fe 0x832043c087011e)) (q (w 0x6441074a55830a 0x296652a8a3294af 0x13524e9c1c913a5 0xa43d74a5b8392) (w 0x25a6284896894bb 0x297e16182c508c5 0x35a530c4d90d45 0x832531c40b1202))))))) (q (q (q (q (q (q (w 0x29640b04a658322 0x82c34a81bf038e 0x87c0c2820494b3 0xe6c1ce82ce830b) (w 0x299e014820c840b 0x7c40b68173145d 0x21d643a827a945f 0x13b40ef834f0d99)) (q (w 0x77e277852b0a52 0x1b36267805b0999 0x85c534c4af09dd 0x29b604b822c94d7) (w 0x442537c5630a71 0xd3c3c54a7180b2 0x23942f184c48f17 0x29d618f843494e7))) (q (q (w 0x126a53bc10b0881 0x1417b45d98bb2 0x1f5a53cc3cb129e 0x6cc26247d789b2) (w 0xc4c18484a494f7 0x104c20a804c94fb 0x1f9c1fd84310866 0x113429486091002)) (q (w 0x1a6c3f181310cd2 0x1a7434983c5015e 0x172a026c3a10d32 0x94c0264a7f9026) (w 0x29446f85090a2e 0xd7c48a8a7f078a 0x133426b836306ce 0x1a7c1648347065a)))) (q (q (q (w 0x4c2026c36b097a 0x3dc13586690506 0x1a4447282710fd2 0x6a4483805700a6) (w 0x1f8c2e5833b09aa 0xee41ef83bd0d36 0x1a2c11486150d2a 0x7d4098866891bf)) (q (w 0x135c272894103ee 0x29fe25d87e09283 0x832540c16d0386 0x73c0c384a70346) (w 0x25042678a811466 0x1f3c12080ad0d22 0x243418d833b0b96 0x14441f4869b0fc6))) (q (q (w 0x1a2c46f85010f26 0xb8c02682cf0c2a 0x1a7c34a82ed05e2 0x904347404d85a2) (w 0xb242ee891491bf 0x16c34f8a83867e 0x912542c695009a 0x14042888a8784c2)) (q (w 0x2a1419882cf0772 0x172c175802d0056 0x16c34f869511be 0xcc445e82ce91bf) (w 0xbac541869f0d2a 0x1a5446f87cf04ee 0x237e02d804d0d3e 0x2a0e17a8005078d))))) (q (q (q (q (w 0x2a1617983c30b95 0x2a2616783311505 0xbac2c883c50b95 0x1a2c5428a890586) (w 0x132c02d88df0a0e 0x1646026869f0d2a 0x26541e2833d0b95 0x26560458a2491bf)) (q (w 0xb9c17588df1229 0xd64026869f058a 0x285417a48df8b22 0x285600280ad0152) (w 0x1394498816d0975 0xee450a85cb05e6 0x1a2c267804d067a 0x16441ac88df059e))) (q (q (w 0x1f8250ac6950d3e 0x25043488a2f047e 0x18542678a330976 0x1a7c1ac82cf0d16) (w 0x5b427249418d2a 0x140428883e91282 0xc02c82f5076a 0x285434d833f08ce)) (q (w 0x133c1ac88df059e 0x1a7c34a831b0b22 0x24322c8c04d0d2e 0x8d412e48df8592) (w 0x25060b784bb0fc2 0x129c0d181a51329 0x28cc28182450316 0x245420389410a2e)))) (q (q (q (w 0x1a3446f82cf06be 0x72c0e6805305ea 0x1a7c34a80030016 0x13340f5804d0d2e) (w 0x24524a0c59109aa 0x164434f8a8511be 0x237c5418914932b 0x13434f8941132a)) (q (w 0xb2427249418b22 0x104c20a8594942b 0x200419483fb0b4a 0xe3c27685e9102e) (w 0x68c1d0808b0c4e 0xd9c1af84bb122a 0x9c50a82cf068e 0x1fd449882f5095a))) (q (q (w 0x1a4c34f86950d32 0x1a5c16884bd0d3a 0x13340f584d7009a 0x2504213859109aa) (w 0x222c02b89948653 0x164426a89410652 0x289c108808a8653 0x14c34685730406)) (q (w 0x164426a81a90396 0x1343fa830d060e 0xca44be817b05ce 0x2940758648809b) (w 0x1342e589150c16 0xc24175830d12fa 0x1a7c34a8329058a 0x3ae161890c809b)))))) (q (q (q (q (q (w 0x67c175c05b0976 0xca602684a50956 0x8e42e58191039d 0x15ce28085030162) (w 0x2454305825d0d1d 0x5cc2b98511049e 0x134255869f0d2a 0x160c2e5424f8652)) (q (w 0x145a2b9c0b10a23 0x15cc2c1c5030d16 0x93c51981c50652 0x13425284ab033e) (w 0x1412081948ae7 0x141a288c4ab0a22 0x70c0e285110ae6 0x67c194824f1466))) (q (q (w 0x93e02684a50956 0x5cc0c78a2f0489 0x144419d8a288653 0x1a3412784d5009a) (w 0x144411f868e8a23 0xc5c28b85030652 0x67c25d82c50622 0x5cc02684a50956)) (q (w 0xd6427281f703e2 0x1e5a194c24f099e 0x1a7c0588915058a 0x17c2026c329009a) (w 0xd6402685030d16 0xa72026c24f099e 0x1872127c29b02e6 0x12ea14dc47f0f22)))) (q (q (q (w 0xb241cf429d8622 0x20343ee4329858a 0x96c05482488a23 0x45c1c1457384c2) (w 0x16960e5820a8b23 0x832346c04d0d49 0x1dc23c8c1a3033e 0x278a400c2c30686)) (q (w 0x203613e827f038e 0x3ba40bc05500d5 0x248431749318172 0x182e15c860a9243) (w 0x12e22ddc0550b75 0xadc4d944b98922 0x228e15c88a29283 0x1ada497c469125d))) (q (q (w 0x11944e546b78022 0x26ce06a8a48932b 0x13fa2eec2b90bb9 0x11a449544ff88ce) (w 0x256623389589257 0x234a3e3c0090f8d 0x20f448a49cb8ff6 0x20de2338836942b)) (q (w 0x6e24ffc00313fd 0x12343f541b982b2 0x206e232881a8fd7 0x23e236ec48b0db9) (w 0x55c0be48f9891a 0x1dce3fd877282fb 0xcd21f0c87d07c1 0x1406e433588de))))) (q (q (q (q (w 0x16c19f40db81b6 0x1ada06ec4cd099e 0x119440146b782f2 0x200e00589f088cb) (w 0x1f2468c46711a1 0xd0a000c0010a92 0x98203ec0590876 0x140884549831a)) (q (w 0xcdc51149f18006 0x129447e82f4944b 0x23f623f849c85eb 0x5fa514c33706b9) (w 0x93c12a417f8042 0x292617b840c945f 0x20064e8880105f1 0x2a16253897d0975))) (q (q (w 0x133c266805b039d 0x133c1ac84e49513 0x2a3625787649517 0x27f2547c4af0ec5) (w 0x12aa548c00d0022 0xcec29a4a399472 0x142c3a64a938006 0x2a5e18f84c8952b)) (q (w 0x9f254cc0a70225 0x289c3644a9b814e 0x2a76068825c8d93 0x13da54fc23f0b05) (w 0x118444f4aa18752 0x2a9628587609547 0x2a94008850b1459 0x1ade11886b6954f)))) (q (q (q (w 0x34554c01102bd 0x76c4af4aab82f2 0x9fc02c8112955b 0x28dc13e4aaf93b6) (w 0xefc2804a37821a 0x2ace1df89009563 0x220255ac10b0885 0x14143524ab78526)) (q (w 0x9fc14b86b69573 0x266448d4abb8502 0xa412e49998d6e 0x97255ec23f0f46) (w 0x2afe01481890d6e 0x103c4078309112d 0xbcc25448978816 0x2b0e21d8aae9583))) (q (q (w 0x19221c0c2e50701 0x217c27c4ac581a2 0x2a2c0f884ce958f 0x2b2e0d18a849593) (w 0x972566c1830419 0x63c12d4acf81a6 0x2b4e02d838295a3 0x974130818b0d6d)) (q (w 0x2b5e30c89b095ab 0x25a621989690a59 0x1eec3c385c50c12 0x2b6e16b869695b3) (w 0x1a8a56ec7c30415 0x10542904adf809a 0x13b2570c7eb0dba 0x1dd4423861706e6)))))))) (q (q (q (q (q (q (q (w 0x12bc29586090c22 0x24e447543738a16 0x15c02d888a9273 0x115422b89c695c7) (w 0x2394403892695cb 0x3400385e695cf 0x582574c75d0022 0x1aea575c011000e)) (q (w 0x1cec008800d000e 0x2bbe079867c95db 0x2bba2c0c1b30b01 0x6641064aef8202) (w 0x3dc080866895e3 0x119c234869695e7 0x2bde07a867295eb 0x173257cc00d0029))) (q (q (w 0x1d6c0068011000e 0x28b60088a2c95f7 0x131a57ec06d0d45 0x2bf43214aff8636) (w 0x2836506853095fb 0x2c06322806d0d49 0xefc46388970881 0xc2c1898768912f)) (q (w 0x2c0c30a82ce9607 0xefc22088c710fa 0x2c1608b88a6918f 0xaa2583c0cd13c5) (w 0x2afc1304b09842e 0x9b402581ba9617 0x287c12e4b0d84d6 0xd9c2724a1f8482)))) (q (q (q (w 0x32c067816086cf 0x2c4626e84ee961f 0x91253dc4d914f5 0x6841104b138016) (w 0x285258ac08d0112 0x141258bc2b90582 0x2a42054b19847e 0x22aa58ec0b11637)) (q (w 0x7c40464b1f871e 0x5ec5424b2183ee 0x6a40e7820302da 0x20404686389647) (w 0x4ba592c1430712 0x1b434c4b27888e 0xe0c1cc8b298c72 0xc6c3c383790e6a))) (q (q (w 0x246648c858286f3 0xde61bc85e914d5 0x135c25f84cd0e95 0x8fc48c44bf8636) (w 0x142c4cf49198e16 0x11f42238ae6933f 0xaa41c483030286 0x14c4423858f09e6)) (q (w 0x1faa573c4110c3a 0x14ac27983d50606 0x163440388470a5a 0x16fc31c4b2b8b12) (w 0x1f8c3fa81471176 0x2cac1548b2d8d32 0x1d1438d8ae70a3a 0x267a595c74b0d7a))))) (q (q (q (q (w 0x211c3c184ef09ba 0x12bc2c5858d0efe 0x267c4238b108b17 0x2cb4257878d0c3a) (w 0x1d14595858b0552 0x162e257874b0d7a 0x2c460e48ac90415 0x2b9a595c2890e16)) (q (w 0x1af43a2871b165a 0x2cbe06687dc95cf 0x714076835911b9 0x3341308b0b004a) (w 0x196c422814f0fba 0x1c2c33d898d0dee 0x162c14182890526 0x162e3a5871d0e8e))) (q (q (w 0x7143ee88af1331 0x21143a384cf0d9a 0x2cc60668b0a9333 0x2cce3f185a30fe9) (w 0xe6417f837b0e69 0x12fc274847d0fd6 0x1f7c223841107aa 0x187456b878d0d66)) (q (w 0x1c6c4cf81531666 0x121427a865b0e96 0x86c31c859f0baa 0x1d1435e84af0432) (w 0x1b843a58b2b0b16 0x6f225fc58b042e 0x23ac54a41bd808e 0x4e434c44e98a12)))) (q (q (q (w 0x1424281822904da 0x4e614489550a56 0x160c49c8b050fe9 0x23ac11f860b07ba) (w 0x1c2c3d187b51192 0x1e1c40386f70272 0x17a42f5858f0a8a 0x1c743a384ef0be6)) (q (w 0x1f743d0838487bb 0x24fc39a458b907e 0x166446e895d071a 0x287c223834f08fa) (w 0x1424287852f0a02 0x1c6c47286b3100e 0xe2438e87470e8a 0x2340f481d28f43))) (q (q (w 0x1fd451183390416 0x54c1c487a10fc6 0x82c0d484c683a7 0x7a6511884b0636) (w 0x1f5c27687f50bd2 0x21142c5499f89b2 0xe243d081d30fea 0x196c2b28153133e)) (q (w 0x86431c82a10dee 0x1d141ee82110436 0x136425784bd0d7a 0x1bdc0d9891883a7) (w 0xde42f4884b098e 0x125c0e986e114d6 0x12fc26c847f0e9a 0xe0c0d48afe86f3)))))) (q (q (q (q (q (w 0x15c47044bf8416 0x6f60de82028b17 0x33454581cb13c5 0x27dc32d81d704b6) (w 0x1d1437b853f031e 0x1d2c3a4871d0d7a 0x1e861bc84810baa 0x246626786cd1645)) (q (w 0x143c259834f0b31 0x14ac29784ef09e2 0x201c423891909ae 0x161c2c4858d0f02) (w 0x267e1c187f49233 0x16c36685311092 0x6ac54581cf1436 0x1b8437b853f03ae))) (q (q (w 0x1d1438582890f42 0x12042ea874b0d7a 0xcf426a47a186f2 0x2b540e68b2e95ff) (w 0x14fc42281d71516 0x1d1c3a286f70cb6 0x17543a587490d7a 0x1d1e3d083790902)) (q (w 0x160c30581cd11c1 0x8fc46487b50f46 0x135c36647a191d6 0x1af43a2859e960b) (w 0x1d1c1bc84810baa 0x2c8e27a85728e8f 0xd3c1eb850b0b25 0x220429584ef060a)))) (q (q (q (w 0x2902182c4d9111a 0xf5e295859f0a16 0x1c6c14484d9060a 0x201c1bc86bd0e8a) (w 0x1d1c2c688470b12 0x1d1438d83048b27 0x211c2c4880706f2 0x290a520c7470b1a)) (q (w 0x13641eb4b2f8a16 0xde435e87451482 0xf5e3a38589100e 0xf4c3f2893309f5) (w 0x142c1a7859b0892 0xb42ea848312ee 0x12cc25384a50a7e 0x136444684ef095a))) (q (q (w 0xa4433d82a109f7 0x1c2c1eb82830526 0x17d440388470b26 0x1c6c2c385890b1a) (w 0xde43a486bd0e8a 0x4e43c343d78e8e 0x2a542f985e90a8a 0x1d1438d852b060a)) (q (w 0x1d1c26c828906f2 0x2804370430587ae 0x12b425387db02f6 0x18442ba884709de) (w 0x1d2437b83050c26 0xc163a384d906f2 0x1b84106818f0ded 0xc142c9c211042e))))) (q (q (q (q (w 0xc1638583790e92 0x18243c3813d0d31 0xaa437b84e90a56 0x1d1c26c83d7060a) (w 0x4f61bc87490b26 0xf5e35e8745165d 0x1f6c499c18f1595 0x1d2437b8a01902a)) (q (w 0xde41eb4a4186f2 0x4b405d83c887af 0x120c0858a7709ea 0x53c42285d50fc6) (w 0x111c37b865b0a7e 0x136435e87450a52 0xa4c33d83d70f0e 0xa441bc87470506))) (q (q (w 0x1f721ebc305027a 0x276c13f87e3021e 0x5ec01682030352 0x13bc25684a7094a) (w 0x1e1c1eb8611108e 0x4f414187490f02 0x1d1c26c8379060a 0x9fa1ebca410dc2)) (q (w 0x166c0d484490fca 0x5ec016834f0406 0x129c25285290aea 0x12cc597853f0bf6) (w 0x223427784fb095a 0x1b841eb85e90c12 0x1d1438d84d91482 0x19ec13287490d7a)))) (q (q (q (w 0x4f414182910526 0xc161bc8747060a 0x606101801b0301 0x4f609e82a10609) (w 0xc1625387911509 0x12b44f18b0509dd 0x129c130825b0056 0x1643ee43798956)) (q (w 0x13e027895e87af 0x127227dc1c710e9 0x15f43ba826b1432 0x17ee26781a9027a) (w 0x140c1148b2d1455 0x2b9c3c18509152a 0x17ec2c385ff12aa 0x1d2425784cf0352))) (q (q (w 0x2c443858b2b1402 0x13bc54a89608bf7 0x2cac2fd84d707ba 0xf765008749095e) (w 0xc6c223843f0e85 0x23544bb83a1085e 0x212c2fa88071412 0x2a542f485eb0d66)) (q (w 0x13640e984ef0e9a 0x12bc09e83dd0e96 0x1f8a1eeca010e92 0x13140d4827f0216) (w 0x1312217c84b0f0e 0x13e26c88d5009e 0x196a1eec3dd0ded 0x5ec12d8261160e))))))) (q (q (q (q (q (q (w 0x133c36681a90406 0x17ee3c0871d09ae 0x1d1e13289190ac9 0x1c2c50889db07ad) (w 0x2a2c0eb81f50e8e 0x80c0d484d5099e 0x1d241bc817b0326 0x1c6c2c6884714d6)) (q (w 0x1b8438e86bd0e8a 0xf5e59284f086f3 0x4e629581391529 0x133c54581f707ad) (w 0x286c42381a91592 0x1e1c09c86130c22 0x4e615485fb0afa 0x1c2c3d08b330f0d))) (q (q (w 0x1e042fd83790272 0x2cb429841398dc2 0x26640d4870b1436 0x14aa1bcc6e1099e) (w 0x17ee27783d78a36 0xaa432d837909ae 0x4e42c385e90c12 0x1c2c4cc865a8273)) (q (w 0x13c21bcc1390512 0x17a41e984b30f16 0x1e1c47b86b312c6 0x1d341bc84d71666) (w 0xa4438584e90f42 0x1d1438d81390512 0x1bdc1ee813d0d7a 0x2041c841398e96)))) (q (q (q (w 0x13bc1a4836f0966 0x211c2d082a9111a 0x184c30885650b1e 0x136435e87450a56) (w 0xa4c217867a8103 0x6b427480810506 0x235453d84c50e16 0x136409e884b0f0e)) (q (w 0xd2626c83d68103 0x29dc11f823d0791 0x11243a187e513f6 0x111c1a78599079e) (w 0x1c2c33d84e90a52 0xa2414982910aca 0x1d2425381930692 0x13bc53584ad0966))) (q (q (w 0x2042f48609111a 0x1b8435e87450e36 0x1bdc09c84d907ba 0x14e42b481808103) (w 0x229c43583828273 0xd262c980808303 0x12bc30b817f0939 0x1f8c51287f482ff)) (q (w 0x15a40bf878f0c3a 0x4f435e87450a72 0x86c31c82170432 0xd243a4874b0102) (w 0x18240f4873482ff 0x2a54359852b06e6 0x136414481d30e9a 0x85c3708211027a))))) (q (q (q (q (w 0x12bc040821b0c72 0x1b84500874902fe 0x13a0e9c081042e 0x136429586091096) (w 0x1af43a284e90542 0x1c2c10b8219027a 0x1bdc0bf808103a6 0x2062f284c4809f)) (q (w 0x133209ec337136d 0x5fe19b88bb123a 0x74e25589111471 0x21ca0f4c18f0855) (w 0xce430543498422 0xdce07e853286df 0x1f8a1bcc4d914e5 0x27421ebc7f5066e))) (q (q (w 0x1a2c1e343dd805a 0x20644b4442f8a0e 0xe4c49f44e9900e 0x164e1c988dc8ad3) (w 0x2322d0c03b0f81 0x3e41b9436586ca 0x184e26c84ee86e7 0x21ea35ec3730a71)) (q (w 0x158424046e18366 0x1dc039853a8e17 0x1d360d4882c8e8f 0x56a3c0c1b304d5) (w 0x1e2e137826b0136 0x13223f2c47f09f9 0x212e23f88e50bc6 0x25ca435c24b04b5)))) (q (q (q (w 0xee43c94875842e 0x9044c9487b822e 0x24761508a689233 0x131a4b0c1830ae5) (w 0x38404448e791ce 0x2666285868692d3 0x27ee14a8297103d 0x21624c5c1c71315)) (q (w 0x79c14f4859843a 0x99a50cc27d0502 0x8440bd8201041a 0x137e26f84d08403) (w 0x19e250dc21d0415 0x1ec39f4a398526 0x29ce0e284de9483 0x2b32373c6e70d1d))) (q (q (w 0x85c3bb4a95843e 0x5e40068aea9597 0x28b63b08a2c959b 0x1cb2573c15f04b5) (w 0x2bae158871f11a2 0x2c16384807b0d21 0x15fa583c07b0e11 0x62c2b94b258452)) (q (w 0x25cc0ff860c8ae7 0x216a595c1010512 0xad42524b2d81f6 0x2cd603280889667) (w 0x2cde00180050225 0x2be20e2c1c5099d 0x46257cc0070022 0x1bba59cc003000a)))))) (q (q (q (q (q (w 0xec0444b3b8202 0x2cfe032812a967b 0x2b9a5a0c0bb0255 0x6741304ae782c6) (w 0x31e2a580c69687 0x12822a5c0c90b95 0xa545194b4585ae 0x136439f4b47852e)) (q (w 0x2d2e05d80ee9693 0x3400380110ba1 0x2d3e032808c969b 0x4aa35ac19d0d69) (w 0x52a0f9c29903e6 0x2d0c076407180e2 0x2d461d2885a9687 0xc8e07f8323086d))) (q (q (w 0x1a8a5a9c24102c5 0x2d5e39f8b5580f6 0x2a725acc0f310a1 0x1b0a4bcc0d112f2) (w 0x1d44008800d000e 0x2be631f8af88023 0x14ba5adc06d0c7d 0x1b742784b5d9692)) (q (w 0x270c3544b5f89e6 0xa741c24b6185da 0x2d964e1840c96c7 0x1b431d81010c61) (w 0x283c5b24b678282 0x1e0c3414b6585da 0xdbc3f84b699332 0x1e5c14e86a90c5a)))) (q (q (q (w 0xbb450789a91386 0x2d921b7ca85092e 0x5bc2b947f1892e 0x2d9624884a48ae7) (w 0x2aa25b5c2ed0819 0x2aa60068179000e 0x180c3cec2b70f39 0xefc5b0460385da)) (q (w 0x1e763ce838696c3 0x2fa465c0c91195 0x2a7420580e907be 0x2c450340bf81a2) (w 0x10342058261005a 0x65a5b6c0d1153a 0x13645344b6f805a 0x293626c8a4c96e3))) (q (q (w 0x2dce47187790cf9 0x2c9a5bac4d911ed 0x58426a4b2780be 0x2d363408b4c96ef) (w 0x2de615b833915cd 0x138c270835f1641 0x3b45a1803e86bf 0x2dee02c853489c3)) (q (w 0xd9a03ec35700f9 0x124446341f783ee 0x70610e81c086cf 0xc8a463c4671489) (w 0x2a454d432388d2 0x24e61188938948b 0x2ab24afc15912bd 0x5745974a9b82b2))))) (q (q (q (q (w 0x2b0e561827e955b 0x2bc254fc16f153d 0x119c53a4af182da 0x29d62478aac88cf) (w 0xf241ed82c90e49 0x25dc3214725948e 0x2cbe0f58acc955b 0x1a825bec17b04b1)) (q (w 0x9045384adb95b6 0x29c62838441087e 0x1d4a5bfc06d0d41 0x2e061ff899505ae) (w 0x2a2a436c0f710d9 0x17b43c14b8383ea 0x8f40b145ed94d2 0x2e1e0c78a84970b))) (q (q (w 0xaea5c4c50f0b35 0x131a010c49d0042 0x227c47f42bb885a 0x2582216c3bf1126) (w 0x1fac0ef496182de 0x1fc40cf836e83bf 0x9b21b7c9a9140a 0x21b23f8c28d01e6)) (q (w 0x1a8c334869b089a 0x25d4167486d8d22 0x1c5c5ac876692eb 0x185450a49a98d0e) (w 0x2b3a538c3bf14e2 0x29c0b04b59847a 0x82a5c5c27d1012 0x2a2a5c6c38300b6)))) (q (w 0x34c4054b8f82c2 0x80e10b82029017 0x2e460b4816b053d 0x2e4e11f89390b05) (w 0x13441c181f11091 0x21260e5833b0416 0x11fc16883a10bb1 0x5cac4af0a16))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933850118),(3,1026919682631073927),(6,1026919682631073931),(8,981883686357368922),(10,657604719695413264),(16,487301631484064890391735115939970007236679),(27,65289410570967669760229511),(38,133606435250206),(39,1753174),(46,1067464173972308107),(56,10625680396668002091036),(62,128657693171867),(64,1914089222441812010),(67,53199082463666751790989448),(95,7969961814378463592601),(99,1765458334472880134),(109,117659959230615),(110,1062978719307120844),(117,15772238025),(138,119859250954395),(139,1026937277300465858),(156,747746615026334872448526532642),(158,1058466873409659027),(170,80273610948643),(173,513465336524537874),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,220458792615970),(179,873791246241448070),(180,873793445264703622),(181,873797843311214726),(188,107214464712872),(190,255045873673460613462607675402),(191,15772377295),(192,936862534497353867),(194,788223404620783751),(202,1040440377788973190),(203,1035923583082487942),(204,1035927981128999046),(205,1035925232752582790),(218,32342455320769489149247494),(220,163425616307353245215308726278),(221,10994736874783114616842),(222,747805852612901954708832616486),(224,96218878451851),(226,129758144192685),(231,837765199746654346),(232,1053937981860438154),(233,1040449175492681894),(234,1053944579064422538),(239,63145794013751172652914733379995844642),(244,127005875363891),(249,544750745893543643508466991252),(251,1941645),(256,6308634663),(257,166029410254886),(258,1026937277300359313),(259,8412526042313250930856),(265,1819509228327788578),(273,11879694480),(274,66801232180508277658476742),(278,168229171781650),(279,168232929878034),(290,837769598330101906),(291,1089971177462849682),(292,1089973376486105234),(294,133604085973038),(295,12685099164),(307,11677712430),(312,423370803921633306),(313,114363102478407),(314,851283145722814619),(333,4243233078744483151910),(334,15638077608),(349,109411771653780155100643355),(365,12027664488512367419398),(366,12027736546106405347334),(367,972895731106570441),(373,1058474017013694603),(378,1044962121505947848),(379,1035941177416278150),(380,1035945575462789254),(386,15503581350),(391,118211527385238),(394,977373487780929670),(398,2028466290842674116885172300431366),(401,12765628834200420605963),(402,12175256455500821782538),(403,12175328513094859710474),(404,117112015798416),(410,27506272499040244306853919),(415,981897982156300426),(416,1053955576194228362),(417,1053962173263995018),(418,1053962173398212746),(420,129205167054897),(428,15772262570),(430,8412701699742960730266),(431,130307832676497),(434,8154397742013869195409),(435,1094502817254269082),(439,133056410869967),(441,117570471193471488694116358),(444,58830449524778),(448,936862535504175239),(471,12470512451469814947858),(472,12470512453668838203410),(475,68916704768357243050016915),(483,981902380739747986),(484,1089988771796639890),(485,1089990970819895442),(486,1089990970954113170),(491,129206979223647),(494,8634058125025498710151),(496,8412701705241055789210),(497,16309231829),(501,73752592536779443454320793),(533,12282282035),(534,4929207435027467371293703472218306),(535,1094494570581213330),(557,8412710713539151020189),(558,15772393674),(562,12618090910408166268998),(563,12765628834750780792858),(565,423355959239458838),(576,194620672491619),(577,194621209362531),(578,194621209395299),(591,66499000730108219992170698),(603,15638249672),(604,128108541313191),(605,15638003880),(607,109415461453000495118254187),(623,1058458625931321514),(624,534850550014494001255939178630),(625,15906717868),(626,15906472108),(628,1032515441575013017177448480794),(637,842270998598623371),(639,100949254004974105169363023),(648,6752183951195412414550),(649,16443654356),(650,16443654324),(651,16443408564),(658,68916926133791926685073602),(659,963152109616575732607795412998),(664,3539038),(665,14351864145614343323654),(666,1035945575932575878),(667,14499438098204019736582),(668,213311967035426),(669,14942159955973048975366),(670,15089733908562725388294),(671,224856839127074),(672,486432744248049696),(673,3514655),(674,3547451),(675,990912328639324365),(676,100617059221639),(677,6752197464743073595422),(678,3514653),(679,3383583),(681,963869287847886934),(682,3547423),(685,3318049),(686,3350817),(687,181975885643810),(688,3187043),(689,3187015),(690,222108060057634),(691,16309330098),(692,14698537165),(693,3186987),(694,32040223775792190040850442),(696,1445681871819456550),(697,1089998115900416169),(698,3547439),(699,3186995),(702,3383611),(703,423371354281492506),(704,32644945066126123295170586),(705,16308928690),(706,80273610948675),(709,1103484725190942859),(711,3547457),(712,1026937277166207170),(713,8412692693643553161369),(714,14647165200672710262850),(715,3285347),(716,14942313105852063088706),(717,15052993570294320398402),(718,1094478076094898315),(719,224856839168034),(720,68916926052699092221567113),(721,1090000317138518223),(722,129204428857483),(724,4280068013498871275549),(725,111838699131638170830815314),(726,3514703),(728,80273610948709),(730,136128068501605072126751667825461470355474),(732,3449175),(733,111611974123661),(734,32342234076958386819817532),(735,120410416455825),(736,3039579),(738,3514715),(739,247616118703174372530829410332),(741,80273610948638),(742,1035908187906162790),(743,1089951383434608754),(744,702641815480746012),(747,3023207),(748,35063091988392191936053318),(749,3449191),(750,69823509818040105039192202),(751,1666430276136091730),(752,199568609050672),(753,3416427),(754,3481963),(755,1053922586415644778),(758,522476937315811376),(759,990912328639144083),(760,134706080940236),(762,3383667),(763,100616455241779),(764,3449203),(765,1711570175788548144),(766,125903880405126),(768,8412692696941886718105),(769,8523422702080295076047),(770,16443482301),(771,14942313108601580388418),(773,116009685147786),(774,423371354281426970),(777,202317321011248),(778,16309264597),(779,196819494387782),(780,3121246),(781,3440734),(782,3473502),(783,972895730904776839),(784,846779546028163211),(789,202317321011280),(790,8929264583050610270409),(806,83572682735750),(822,909829941280743470),(837,16309199026),(838,129208119345182),(851,118210788794518),(852,1040450275608510671),(854,100065357152390),(856,58639469985834371799629882),(857,63778923020382),(858,126455515504777),(859,8412557571359201657000),(861,927821796849270862),(862,247607957310013674136317157382),(863,14315123807345938333762),(865,981864992377716826),(867,68916594074383651178037387),(868,13825851536),(870,15839617163),(872,8633918497494601515146),(874,1053958323832209555),(876,12215091261),(878,490950089381527586),(879,1058448728716075162),(880,3948026603128125538351),(882,11812593707),(883,13825916975),(884,8412566580756741333131),(885,122407096840658888262115334),(901,213862125977699),(914,599233709255209296722970951818),(931,14942159963120948469778),(934,127005875363883),(948,1094495120471548102),(949,11678122033),(950,196819561537571),(951,1026942225639678146),(952,13893189833),(953,599233709292125307270466224332),(954,3383655),(955,51681073430560),(956,10551947470165694996502),(957,129206509478033),(958,202317119479885),(959,3449209),(960,11585037196439035723823),(961,206715971493976),(962,8486484160886587252763),(963,3383390),(964,522474188201197638),(965,94904883147790148037869610),(966,63778587394136),(967,3481959),(968,15637799081),(969,1058466873409683663),(970,968389932254576791),(971,127008895467718),(972,1094495670428688586),(973,1026938926433222791),(974,1026940026280861894),(975,113813212455110),(976,133606434889911),(977,133603213631654),(978,56631157719088),(979,133602944925843),(980,133602944950419),(981,133604757135507),(982,15839617067),(983,129205167055014),(984,1058448729051619463),(985,103366643630123),(986,133603213631638),(987,13893156945),(988,1094478076094898346),(989,3506270),(990,3468397745861227175958),(991,13960339527),(992,1026942224498704541),(993,1058439924568932382),(994,12281339927),(995,8412683683694915035271),(996,120410416398475),(997,202316112855088),(998,1044962120431952007),(999,8965991420966902775942),(1000,13893157009),(1001,102816485294234),(1002,109962371203209),(1003,58830852178000),(1004,247613398288011824690650169360),(1005,127558852468911),(1006,963850593868234838),(1007,3481935),(1008,1044962119358202024),(1009,14631485535),(1010,13651108587333000773682),(1011,3383643),(1012,3416379),(1013,490938543704129570),(1014,837749804301860922),(1015,8412710713539755106498),(1016,1414162721943052317),(1017,3481903),(1018,14362984543),(1019,107214867234971),(1020,64080595611984007657504902),(1021,14765744323),(1022,777500098112323837167787278395),(1023,199018786103370),(1024,70730646931632093517660294),(1025,8929066404873044705419),(1026,1040432131183337622),(1027,3416445),(1028,103366643826827),(1029,986407080079843475),(1030,58639839069350577686372486),(1031,14430003350),(1032,1062978718233223343),(1033,129206576603275),(1034,127005875372207),(1035,918845935957803149),(1036,3416411),(1037,27506309415048039130251290),(1038,127008023118031),(1039,100067639132328),(1040,117659421892654),(1041,15369683039),(1042,113261375381550),(1043,15772278989),(1044,990912328639307915),(1045,14362894431),(1046,127005875364010),(1047,8486484121853924925523),(1048,51680267993117),(1049,121509793677373),(1050,196819494158374),(1051,4243215057748501389391),(1052,1053905541636317214),(1053,1089999759597133854),(1054,16309330130),(1055,102816149790859),(1056,972895731307430035),(1057,118211795427475),(1058,102816619372691),(1059,3481969),(1060,129206509232267),(1061,4243233078744483184682),(1062,517972787932627018),(1063,127007553347719),(1064,11585037195888474431514),(1065,6494024117452704669832),(1066,118211460325511),(1067,203966655561808),(1068,102816082665617),(1069,2028448957264014187361744988487686),(1070,30225580658760535538483206),(1071,3416435),(1072,3088755),(1073,481935743032721456),(1074,114363102060679),(1075,203417369329714),(1076,1053944579131490442),(1077,103916131229862),(1078,8634058113479887675422),(1079,15771852939),(1080,129207314800838),(1081,129205167063215),(1082,51681006313504),(1083,102816082665626),(1084,11745444009),(1085,601709891897303383005116096706),(1086,14698438810),(1087,1058466323049865370),(1088,208914390679612),(1089,13893157025),(1090,127007553347785),(1091,8412683686994054316182),(1092,118211393167510),(1093,1094495120404332698),(1094,202317320814640),(1095,129207314784410),(1096,1026942225773822146),(1097,129207314825421),(1098,118211594215559),(1099,8966144560948835467414),(1100,96768768565387),(1101,99517681959056),(1102,118211795796118),(1103,1026940026482163906),(1104,968389382498336903),(1105,1026942225236975816),(1106,7969961829225159319755),(1107,114363102093451),(1108,1914089222441615402),(1109,58830180974640),(1110,1695939),(1111,100616656593031),(1112,1094477526070509718),(1113,1094477526070542490),(1114,3023163),(1115,8670893063630258290843),(1116,1094495120471548054),(1117,129207314800844),(1118,133605361361050),(1119,1058466322915647686),(1120,118211594494102),(1121,100065222189087),(1122,11409686577),(1123,12322906976431257542726),(1124,133604757168311),(1125,100617461899411),(1126,2842911),(1127,423388948615282714),(1128,481935743771099215),(1129,70730278001252019864174786),(1130,199018786078794),(1131,109412682498185),(1132,2028466291749516060052333485178886),(1133,73148646126798443791212718),(1134,1026940025743884441),(1135,15772328138),(1136,134702725243050),(1137,86441664356061815668711446),(1138,3407966),(1139,13356379571894910541866),(1140,30226244885683271100768290),(1141,134156727574711),(1142,134156727762995),(1143,102815746965565),(1144,8966176086144348250251),(1145,4280131071041889566800),(1146,1040450275608289415),(1147,63778922938460),(1148,526981084618440738),(1149,226507180834876),(1150,13208386729564038815782),(1151,69521204589670402503540930),(1152,118761685926023),(1153,3514711),(1154,58830181072956),(1155,73450914385104509913620614),(1156,990910679237206161),(1157,129206576603341),(1158,15772254410),(1159,118211594469465),(1160,109413689245831),(1161,13356163207),(1162,133605965332690),(1163,8929215044004330766538),(1164,133605361115283),(1165,1035928531555958952),(1166,202317388111933),(1167,12214460433),(1168,113261912653855),(1169,118761685434451),(1170,12282150951),(1171,114851642626575266073772066),(1172,14161469587),(1173,1558295504352436253),(1174,8670996651920655450306),(1175,12765561280205473407007),(1176,7969808679346547925128),(1177,1049465719052705967),(1178,127007486042247),(1179,103366642786331),(1180,1094477526070632602),(1181,599229175598864247485581377675),(1182,69521167687175055829696706),(1183,120410483581133),(1184,1026942225639629000),(1185,544757697290793403921059741836),(1186,12766097270135124099163),(1187,119858445148206),(1188,208914994782300),(1189,127005875183751),(1190,990912328638898323),(1191,8929206035155875692742),(1192,1040450275608436886),(1193,224856839266338),(1194,175925820260384),(1195,1058449279075868826),(1196,12765628834200219279389),(1197,16376553555),(1198,981904030141407378),(1199,3689610048812018393098),(1200,1089973376687399081),(1201,522480785271013458),(1202,8523422702080295067848),(1203,12507189738243388162054),(1204,65591900280288359054712972),(1205,1035927981598785670),(1206,972895730301067417),(1207,12322848430735546228806),(1208,1058466873409249419),(1209,51681006321696),(1210,571997214891525551191091675330),(1211,208914927673436),(1212,65289927314005407328051336),(1213,202317992132656),(1214,15503794342),(1215,16443408573),(1216,8707921670214006718658),(1217,1040450275608019079),(1218,8929066404872709161106),(1219,972895730502123655),(1220,68916704772860842610278535),(1221,846779546028187787),(1222,1058449279075721355),(1223,14295613486),(1224,1090000317138518221),(1225,133605361074323),(1226,12618090910408166268950),(1227,977399330800853170),(1228,133051376902172),(1229,1094478076094898330),(1230,8744693534778308264072),(1231,117661704470623),(1232,114363101438023),(1233,8966090515553747280019),(1234,8929206035155875651785),(1235,129207314809039),(1236,777499493317219479498038566943),(1237,8929215044004330725581),(1238,1058456975590146186),(1239,1040445877025063113),(1240,208914927550524),(1241,968374537145409671),(1242,1094493471136735379),(1243,120960977551507),(1244,8634058125577939419274),(1245,127007486197895),(1246,1094495670428213395),(1247,1044962121035997319),(1248,1040450275608486035),(1249,127008895606982),(1250,8744783628215627874498),(1251,69823878752919930499858626),(1252,114363102470279),(1253,8634067138824709456076),(1254,73449401725068866288173190),(1255,127558852403369),(1256,1053962173465280650),(1257,8670951612624504479882),(1258,1094478076094660755),(1259,7674741838960152158348),(1260,8966104010957788364934),(1261,103366643761299),(1262,544755278406032920444406988938),(1263,1896072624640639014),(1264,7969961822627082592394),(1265,873796744135131270),(1266,1094490170655686802),(1267,8486470663288824971398),(1268,69521315270132641979064454),(1269,133605361377458),(1270,133605361377461),(1271,8966104026351219949714),(1272,102265051635847),(1273,11745443889),(1274,8633913996643820191879),(1275,127005875363990),(1276,8080642289268698595479),(1277,851283146125410461),(1278,873794544776331398),(1279,7933036814229268979851),(1280,15503646895),(1281,968391031765778567),(1282,127008023109798),(1283,599232499111764944048062873734),(1284,13651113095330943262802),(1285,1878064824006098994),(1286,423364756406353958),(1287,125908511481958),(1288,129205167014042),(1289,203421664567378),(1290,16309190866),(1291,208922041212988),(1292,842272098311438490),(1293,96218878656657),(1294,1089992620221554834),(1295,134156727541907),(1296,1035947225669755014),(1297,13893189777),(1298,129207314800785),(1299,13825605679),(1300,8670996655768946098330),(1301,51681006338090),(1302,1089970077414260850),(1303,9002848877018701070484),(1304,1089992620489990290),(1305,98967590600734),(1306,824256600088977543),(1307,986399381686542483),(1308,113260167282749),(1309,995415378779332754),(1310,837765749569536138),(1311,100617126535303),(1312,1053955569616281631),(1313,4206317070949995085858),(1314,103366643605651),(1315,8634062630277010899082),(1316,69521204589668203077222534),(1317,133054732345422),(1318,133056611393645),(1319,133050571595792),(1320,927841585709375559),(1321,1035927977571737699),(1322,96768768680071),(1323,127005338452103),(1324,6899893028269067485214),(1325,129206173786287),(1326,1058448728514551943),(1327,121510666248348),(1328,15704367134),(1329,7969961829223346929810),(1330,127005405601927),(1331,96768768532615),(1332,202317388111920),(1333,202317388111919),(1334,168229171781655),(1335,179776862388258),(1336,8966104026351219957916),(1337,1058458625931436205),(1338,64328276140076),(1339,990912328639144093),(1340,4908912642396202648349303235002568),(1341,1630361895557357615),(1342,15503925449),(1343,1040441477300601000),(1344,8671010156120789852331),(1345,65894353330339971014918343),(1346,15503524006),(1347,6862999541770311876754),(1348,1062978717159375020),(1349,15771992234),(1350,133056342933609),(1351,128658296356969),(1352,68915929865478614002499718),(1353,1058472370632253579),(1354,100617059377297),(1355,13355924648408021327914),(1356,981870491076845706),(1357,3689623566208104488970),(1358,118209782366361),(1359,133603213631657),(1360,13651113095330339184727),(1361,8412710712440646025373),(1362,16242221173),(1363,1089970077414260853),(1364,1026919682631073959),(1365,8412526040113757872262),(1366,14020579417504619397136),(1367,8043694750228364476572),(1368,134156727836887),(1369,1094495120471548039),(1370,990912328102273181),(1371,208914390679581),(1372,1098993769745629214),(1373,68915671624569631903293594),(1374,133603213631623),(1375,8412557571358731853959),(1376,1044962121572728967),(1377,8154375214670621786268),(1378,118209782145054),(1379,1878064824006230066),(1380,15772033194),(1381,51681073422368),(1382,1026919682631098536),(1383,118209782366355),(1384,127005875388591),(1385,114363102224523),(1386,8523422685585472848022),(1387,63228227584060),(1388,73448811005867911578877978),(1389,1035941169831927838),(1390,8670762444389066588190),(1391,133606165790750),(1392,113643307179340436815233058),(1393,1094495120404078731),(1394,69823878793458374527279298),(1395,873798942822842502),(1396,1053941280395296874),(1397,1053962165746786371),(1398,927840490828922958),(1399,981870484633411611),(1400,8486322025807343886470),(1401,85768014356507),(1402,13825204315),(1403,6862891406993494630427),(1404,810742502202146832),(1405,1035926881885814886),(1406,128652524994607),(1407,129207314497675),(1408,133050571571247),(1409,1094502817254269129),(1410,113262180384815),(1411,927843781712404511),(1412,175925887361056),(1413,8412557571358731714695),(1414,777516413555760094553181634604),(1415,7932973744041330139274),(1416,15772115119),(1417,837769598330101899),(1418,7674629255567074533516),(1419,1990851),(1420,1099011913835569335),(1421,972895731106341011),(1422,118761685672083),(1423,481936842477142033),(1424,1067467472507240593),(1425,837770148085809267),(1426,806196014372839450),(1427,56825417187140971892138077),(1428,117657408553007),(1429,3468397745862233817119),(1430,136128068440738034159215693611858126782470),(1431,1067478468093370536),(1432,8412557571358731739271),(1433,15571148995),(1434,7674768860558251925640),(1435,119857237680263),(1436,119859250946183),(1437,837769592356200475),(1438,7674750846159474008204),(1439,66498483964537087903039633),(1440,66498779112442267255906444),(1441,7969817691493806317718),(1442,13208332681419566997542),(1443,851283145185796126),(1444,128656685768782),(1445,7969952794534623781000),(1446,810742502202245148),(1447,7674768869354546372753),(1448,156546505898354161178027518096747805097990),(1449,8965991418767879520390),(1450,128649974636591),(1451,128656685744175),(1452,118210050842771),(1453,125903745441823),(1454,14020579451587936239676),(1455,13577181984603823800354),(1456,8966158076695788839119),(1457,128106997792936),(1458,15504023750),(1459,5801308944721869864786460504481814),(1460,13873041540993713373212),(1461,1040450275608486038),(1462,599232500218713710257996415129),(1463,1035937327380496551),(1464,202317321003056),(1465,708167594684214036332414230550),(1466,63778855829596),(1467,8670879548430645018758),(1468,8080606261020361638022),(1469,8486466158036507517062),(1470,100617260548135),(1471,126450682683409),(1472,6937153602757642903437406078885910),(1473,130307900022954),(1474,7158178974346951868550),(1475,127005875364008),(1476,15053070140284078719042),(1477,58639839069352228094664838),(1478,936862533759131787),(1479,8670843507538998149254),(1480,7158187966700585042054),(1481,133603213631642),(1482,950368930500534375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9a5cbc0d10a21 0x11744db4b99962e 0x17c0464b9b866e 0x2e7e12b820e973b) (w 0x5825d0c9e30501 0x2e8e13f827d047a 0xaa25d2c1070cd1 0x72c57f45718ae2)) (q (w 0x2e5e5cb864c95ff 0xc56074831501c9 0xf2c16283d91491 0x1f961d487e49493) (w 0x1692524ca4913cd 0x9ba5d3c1cb1592 0x18845d141b7836e 0x281e4948a068c43))) (q (q (w 0x2dda5d4c1d902b5 0x2bc2834b778ff6 0x11fc54b4bab815a 0x2d461d68b50975b) (w 0x222e19c888b0a69 0x1e025d7c3b9022d 0x161c131857d0452 0x6cc2b882a902f6)) (q (w 0x1a8c236874a8afb 0x29ec26c85e08f03 0x1a6c23787368bc3 0x21ec4d34a7b95ea) (w 0x29a445a826e90f7 0x6cc10b84d90512 0x15f40668648916b 0x8822bec21708da)))) (q (q (q (w 0x22bc047808903de 0x5243138649005e 0x22f408b857d0286 0x19a41438a290f02) (w 0x2084411800913e2 0x13c23687f50d22 0x45c4e482ce8afb 0x22d407888bd0ad2)) (q (w 0x15f422c887b0f02 0x1a4441180090d42 0x2084027846d0fea 0x26b22bec7f5126a) (w 0x178243dc003066e 0x1a8423f8217095e 0x24d43c0846d0d4a 0x11b4348857d10f6))) (q (q (w 0x15f641087f5009e 0x21c22f0c3d90791 0x15f40c688691222 0x17622bec7f50006) (w 0x17b41f7c3ef07ea 0x1a9441d850b07eb 0x85c26c84af157a 0x1e04027846d0d42)) (q (w 0xfd243dc8210afa 0x11fc28584d9095e 0x2af423686a50d42 0x634106804f0422) (w 0x15f43c0893510f6 0xe4c45d43f58fea 0x1fd40bf83f48afb 0x21ee20b851687eb))))) (q (q (q (q (w 0xfd455989ed1562 0x1a7c237873a916b 0x10341d989889223 0x2626004889f1202) (w 0x292c26c82170bd9 0x17b6324846f0e7e 0x27b6350846f0e79 0x196257ac205144d)) (q (w 0x10442f64bb188de 0x98401686a7081a 0x15244f680d5104a 0x103423b83848bdb) (w 0x354177c2ef1767 0x3542f683f5176b 0x19222f6c8b507ea 0xa4c33948b59762))) (q (q (w 0x64c17984aa9763 0x134a2f6c3f50bda 0x124c48881cf066e 0xcc445b44d382ea) (w 0xc2698989111e 0x134e1fa80d50bda 0x22de4c488bb1221 0x97455f827709bd)) (q (w 0x2a2a26fc2cb01aa 0x137c539826304ee 0x134c45b888f0662 0x15241fa80d50bda) (w 0x9221fac3f501aa 0x5bc0b6825f15aa 0x1f8a269c4910976 0x11a435044df87ea)))) (q (q (q (w 0x3543cd45ed8ea6 0x137e1fa8a7b09be 0x1e6e34f84690ea1 0x22821fac3f509be) (w 0x137e0028a030796 0x264a445cb7b1115 0x11b444585cb13c6 0x223e1fa882b009e)) (q (w 0xfd44458b5304b9 0xa02445c88f1056 0x222c3fa488f838e 0x22de22a8a149117) (w 0x24641fa8b79087e 0x11bc35d4989877e 0x42445e49938b96 0xefc4648a1514e2))) (q (q (w 0xfd448c89891326 0x11a4361488b9116 0x11a432449898b96 0x1f8c0688a038cba) (w 0xf0c2834a719116 0xed43634a738482 0x26243cd8889101e 0x222c3f18a7114e6)) (q (w 0x8d443d46c787ea 0x1b1c28385010816 0x1b1e44587e314e2 0xe4c08b83b5110d) (w 0x29c4407879b0d8e 0x222c53d888b0fc6 0x1f7423685ca8d8f 0x1d2423686a090f7)))))) (q (q (q (q (q (w 0xfdc2fa8a088e93 0xfbc3c187890bfe 0x12bc352883b0a16 0x1d24363804f08da) (w 0x1f8c36385a30f02 0x43c49d43ef8fea 0xedc44343f78016 0x243a1dbc8890026)) (q (w 0x282429082d10742 0x1dd42fa877f0c2e 0x12bc23f86090c1e 0xfd4068864c8b47) (w 0x14461fa83ed0a22 0xfba2fac8a5087d 0x21343ae45118a22 0xcac1db875b0ec2))) (q (q (w 0x11cc4db460f8636 0x202c4f384110c1e 0xfd428880d30782 0x280a288c3ef0d8e) (w 0x2c7412e460f883a 0x1d261f780d30c1e 0x1dd63aa84690d45 0x14441fa87491311)) (q (w 0x7ac15f84e48a23 0xcdc26a84cd02c2 0x22ec4f341eb9326 0x7ac06983c11126) (w 0xafe28883ef07ea 0x26240698827076d 0x144415f8a7b0f36 0x89a15fc3ef07ea)))) (q (q (q (w 0x288c105811702ea 0x1e5450388790706 0x110c1d9810f00ae 0xfbc36383f51052) (w 0x89e15f8339001e 0x2a941dbc5a312ed 0x14463ad87610eba 0x11d445389f906fd)) (q (w 0x89c15f833907de 0x222428882ce8b47 0x111c22b84550b46 0x3c1f786c7044e) (w 0xccc21f4227857e 0x1d2623787408b47 0x1e56351846f0e7d 0x22d23a4c7490d49))) (q (q (w 0x89c1f7879b81a2 0x28244308782904f 0x1762430c4110a16 0x103416884af0a16) (w 0x209c4f383a110c2 0x1d2423f83ef07ea 0x89c4f687950d8e 0x111c28583b6844f)) (q (w 0xcf44378442876f 0x117415f82270bb3 0x89e15f8227067a 0xfba413c41b1349) (w 0x2db2307c2270c1e 0xaa41418a0304fe 0x11f44538ad30286 0x17cc2c7821714f6))))) (q (q (q (q (w 0x17ce2f6894714d6 0x11ec50180d109c1 0xfd42f988618732 0x29a22f9ca7b104e) (w 0x5ec10888350bae 0xe14107820b05a2 0x183c2f9886115a6 0x29ec41382bf07ea)) (q (w 0x13642f686c707de 0x1a922ebc2270eea 0x175a2f9c75708d2 0x17cc2f683ef076e) (w 0xede11387750d8e 0x13341c9805d09c9 0x17619d881310de 0xafc1138a7b076e))) (q (q (w 0x21344d08788844f 0x1d843ae8aa508fe 0xad415b837e857f 0x2a9426c88f2876f) (w 0x10221f7c4af0eba 0x26222ebc2b9056a 0x28222f6c00f0026 0x27a22f9c4d910ae)) (q (w 0x229c221460f81a6 0x63c41046c78672 0x2b414482630b02 0x110434880f1014e) (w 0x1e0418d82270bde 0x1dd63f189b707ae 0x13643ba83bb138d 0x26dc1eb832b0f02)))) (q (q (q (w 0x13c363846d10f6 0x208c41587e307ea 0x1f8c57282270fea 0x89c3fa88231056) (w 0x1e265b289c28eeb 0x208617689e11409 0x20763ba881d044d 0x213600780131325)) (q (w 0x10322d1c5a31395 0x1e6e40e87750f36 0x54c27187d51339 0x110c0288a2706d2) (w 0x101c167833304c2 0x2804412879b05ce 0x202c4c985a30766 0x24443ba822708f2))) (q (q (w 0x138e40e83f5109a 0x1e6e23e841d1169 0x138e40e877509c6 0x11e440585d91325) (w 0x1e6c40e877507ea 0x138e40e877509c6 0x12b4423821709dd 0x28042528611104a)) (q (w 0x89c3ca84d912ee 0x102421c845d0e92 0x227c16782e70ed2 0x138c223845708aa) (w 0x89c1fa8911109a 0x207453d881d0eea 0x272c19e843e89c7 0xecc57a88248c23))))))) (q (q (q (q (q (q (w 0x244411385a31402 0x11dc4058993109a 0xfd453d87f509c6 0x11dc40589930bb2) (w 0x29ec3fa84e307ea 0x45a3a4c4e308ea 0xdbc3a447758766 0xfdc3484795844e)) (q (w 0x26dc295887b0512 0x1e5c2f5837d100e 0xfd43c084d9111a 0x1f8c1cb82270712) (w 0xe64313821b1046 0x1a9428584e30e92 0xe4c45d804f08da 0x1e543f184e30e92))) (q (q (w 0x175c3f78a3086fb 0x125c50789c10d52 0x11c62718471044e 0x1f8c41588230fdd) (w 0xdf43a484e308e2 0x125c5078b6106fb 0x1aa2238c749044e 0x17b408b889f076a)) (q (w 0x125c1fa8a0f08e2 0x138c3a48393044e 0x246443d422786fa 0x45c3f783b91052) (w 0x89c3f1882b1046 0x138c1fa874906fa 0x1a3c23786f4844f 0x151c469437d844e)))) (q (q (q (w 0x1844053899287eb 0x240420588930882 0xcac44f446f8fea 0xfbc3ad4471856e) (w 0x11c415f875a87df 0xdf424f836f0822 0x22fc2018792857f 0x179a15fc37d057e)) (q (w 0xdfc2e685cf172a 0x127e36389b7087e 0x110420580a714c5 0xf0432644e3844e) (w 0x29c088454789c6 0x1ab2088c4410816 0x151c0a781110782 0x9ea2f5c265044e))) (q (q (w 0x278c0538b0f1722 0x1fec220840b0222 0x10f40b186b08223 0x17ac0a781110782) (w 0x208423e849f0a8e 0xafc1be86c710aa 0x2e6c0f542bf8ff6 0xdf43638855057e)) (q (w 0x1a3c23686f683d7 0x7ae0f582bf844e 0x227c45d836f07dd 0x12bc2f943ef8822) (w 0x1d84552875d0eb6 0x17d41d083b3022e 0x1fec1f7857d06de 0xdf40f583930712))))) (q (q (q (q (w 0xfbe19c83f683d7 0x1be20f5c1eb057d 0x89e113868f08d2 0xb2450a41eb83d6) (w 0xfde0f583bf1396 0x11f4271814f0221 0x20f41fb84711566 0xefc220843f00b2)) (q (w 0x11c42fa411183d6 0x20f421f811107ea 0xafc0f587fb077e 0x224c44f846e8223) (w 0x1fec1df883d0f26 0x267a1fac11103d6 0x208c1eb8793175e 0x1fec08883f50fea))) (q (q (w 0x1442088c22703d6 0xdbc17082cf1176 0x111c23985d7044a 0x4441be845508ae) (w 0xefc45b811083d7 0x11d408841eb83d6 0x44611382bf03d6 0x185450a88a308b9)) (q (w 0xb241dc89ca83d7 0x89e0b48b8e844b 0xafe0af81671509 0x191a1bec1ef00d5) (w 0x71c4b543d78526 0xfde440875487eb 0x44440388190866 0x51c0a2862488af)))) (q (q (q (w 0x304491845688d3 0x1a6c0a2867c88af 0x119c134888088db 0x17942e28609098e) (w 0x136430e87bb0f0e 0xa241fb42698222 0x4445928ad888df 0xd8c30a846288e3)) (q (w 0x4444b943639302 0x138e1d088d0893f 0x11c2288c28916b9 0xc7c13445478512) (w 0x239440385110d46 0x25d2134c111088e 0x4442de4511907a 0x9a408085468afb))) (q (q (w 0x18642374269888e 0x9a6088844704d2 0x3de14680f708e1 0x111c29784d71301) (w 0x11be08888e5100e 0x44448a89451219 0x9a4144846e88e3 0x11be0a2864684d3)) (q (w 0x18da2a3c31f11a9 0x1f1a2dec697028e 0x32c07345eb85d2 0x3544c345ed816a) (w 0x103401481948be7 0x1d722fac2e712fa 0x138e39d883d09c6 0x2852134cb1704d1)))))) (q (q (q (q (q (w 0x19cc149857d0742 0x2982358c7090e2a 0x201c5ae852f00f6 0x1b1e10b82a90b12) (w 0xa7a237c46f0c91 0x20240c784fb10d6 0x13ec363824c89f7 0x8fc5cc88090506)) (q (w 0x297c32889b511ea 0x11cc22382690d62 0x160c2c58b98849b 0x8fc55e8b9311d6) (w 0x93447f83c30ca2 0x111c13486b114be 0x2d72126c46f08e6 0x11aa27dc1110c32))) (q (q (w 0x115e08888e508ae 0x115c07a89050d09 0x111c41981110d1e 0x115c11f8a9c88af) (w 0x1ac41268463083a 0x2ada126c44704d2 0x4440a286a30c32 0x2344284895a88af)) (q (w 0x115c33c868516ea 0x1854223824d0222 0x115e1ed893c849b 0xfda126c3630499) (w 0xa4c22383f78c32 0xd8c088824d0cfa 0x19e44958696849b 0x162e58d8a6286c7)))) (q (q (q (w 0x1e8a30cc98b1399 0x35445846b1831e 0x40c0b046c78326 0x1bde3dc899b00ae) (w 0x14a23a4c0071521 0x1794304854714ea 0x10c414885c30fce 0x44426c831f0afa)) (q (w 0x118455185108a53 0x1c5429483a108be 0x125c22387110e12 0x61c374898a8b87) (w 0x1f04173897d13c2 0x14a43ae46e988e6 0xe8437a86e90a53 0x111c35884730a22))) (q (q (w 0x1446230845f092e 0x144455185f50f81 0x125c22386f50a52 0x144622f8a150742) (w 0x1b1c47586050ded 0x9a412685c30a22 0xbcc0c884aa8a23 0x40c0b0827a8a53)) (q (w 0x170e4c586190f9e 0x17d608381030d75 0x1be2302c7510dd1 0x1bdc37c46198be6) (w 0x18ec01e83188d63 0x441c4838f096a 0xa0c14a829710c6 0x1b8c10b86190d62))))) (q (q (q (q (w 0x2a8c3e082e70c0a 0x1c343aa8751088e 0x93413485110e6e 0x1c244688714807b) (w 0x234438044b5888e 0x111c2e18abd0dea 0x185450a83a1096a 0x23e225ac269049a)) (q (w 0xbec297852d0d9e 0x2bac3e0880711a2 0xa0c27188e509f6 0x185450a83a1088e) (w 0x29ac39e44e38222 0x23445aa44fb9692 0x99c3c385e909f6 0xe842718447096a))) (q (q (w 0x93401e8615142a 0x2af437c403d8222 0xa0c1fb44b58b86 0x1b8a1fbc111088e) (w 0x12d4271c69b00f6 0xf439b870d07ee 0x58201ec24d04d2 0x206423843f7838e)) (q (w 0x1184088871111ca 0xf4126844708be 0x262c4e9447184d2 0x12d40928a10896b) (w 0x49601e81c9049a 0x51c350424d88e2 0x1b9c13344b58c82 0xf43d08111049a)))) (q (q (q (w 0x494271403d88e2 0xf4134870d0e6e 0x19a40a48626807b 0x52608888ce824b) (w 0x49201ecb170079 0x115c53c412588d2 0x18b2126c03d11fe 0x502134c7c11546)) (q (w 0x4441fd41418222 0x10d6088843487f7 0x10c2219c1110865 0x4441ff44318222) (w 0x1006088840087ff 0x10da1fec11107f9 0x4441bd44378222 0x11c6088883086f7))) (q (q (w 0x1e1a271c11111c5 0x4442d445118222 0x181608886b28b53 0x186a298c1110a61) (w 0x44447246198222 0x1ac608887ba8c37 0x9c230ec1110c39 0x44423542718222)) (q (w 0x1ace088896e88d7 0x28aa133c11104cd 0x4443eb46c78222 0xa6e088829a8dc7) (w 0x1e32374c11112c5 0x44447b46f78222 0x1e1e0888ad68f03 0x2b622bfc1110afd)))))))) (q (q (q (q (q (q (q (w 0x44458f478d8222 0xde608883788f2b 0x22aa370c1110dc1 0x44443a479b8222) (w 0x1dde08887768f43 0x212a274c11109d1 0x44450647bb8222 0x80608882008f8f)) (q (w 0x2caa306c1110c19 0x44456547d78222 0x1f9e0888b748fc7 0x2dca3fac1111701) (w 0x4445b3480b8222 0x1e9608887a4903b 0x1ac2088c1110f79 0x224412647bd8b8a))) (q (q (w 0x20861058266849b 0x99a411c90307fd 0x1ec1334825841a 0x1c6403d86949057) (w 0x1cdc1d483629063 0x1de457b43638e6a 0xc6c21848338282 0x212e0368266907b)) (q (w 0x21360e48aaf09a9 0x4aa104c20904cd 0x1164134485780be 0x84440a826684d3) (w 0x2b3a430c2a91612 0x34c42042338466 0x187e06a861e81a7 0x362420c10b1575)))) (q (q (q (w 0x3ba431c0030016 0x1ac044476f8ede 0x156e2ad856490eb 0xa242888609124d) (w 0x19140a386a490f7 0x182415189268c8b 0x1a1c3e082fb0a22 0x1ccc3b086a5028a)) (q (w 0x111c36987310ebe 0x222e2888586910f 0x27dc09981ed1629 0x228e04480e101c6) (w 0x229634381450d49 0x1c0c0a1847d1146 0xe343a048a3910e 0x13bc52688f9065a))) (q (q (w 0x1bdc28885e909e6 0x237420886d30e62 0x22ae25787330ec2 0xda445588a30ec9) (w 0x221c0a1847d11ba 0x2292451c7330ec2 0x237445188a580ca 0x1d840a1888708fa)) (q (w 0x229446e48a38e66 0x228c04687330ec2 0x228e443814308fa 0x1c0a452c8070c35) (w 0x28b4099824b04ba 0x224590803901c6 0x1a940a2868712d2 0x50c23e88a303ee))))) (q (q (q (q (w 0x14442f448a3910e 0x1a1c02f8b409157 0x22d60a186a5028a 0x15c26a879b0ecd) (w 0x8141c488b500b2 0x1ccc3b088871146 0x22de144860c916b 0xbc2e780a701d1)) (q (w 0x3ba45dc0bb01de 0x22fe05d812b0106 0x13940fb81f50265 0x1a1c45d88be83eb) (w 0x81445a86a5028a 0x221c0a188a308ee 0x1a1a0fbc7330ec2 0x81435281451176))) (q (q (w 0x99c44c814308ee 0x1d840fb8211042e 0x2d3c34348a38e66 0x11f446e86a5028a) (w 0x221c10881431146 0x228e0fb87330ec2 0x19409580e30121 0x812048c47d11ba)) (q (w 0x1a1c0488477117e 0x84445186a5028a 0x50c399876103ee 0x2463338645110e) (w 0x1dda0fbc385067d 0x23414186458422 0x6cc13848878266 0x22d61498b089147)))) (q (q (q (w 0x291a45dc1c9099d 0x2e7a45fc10d0156 0x8f40af48cf838e 0x238e130825d031a) (w 0x522472c18f0955 0x83442548f38752 0x23de1c4837a9097 0x10da47cc3a9086d)) (q (w 0xd5c19f48cd919a 0x241656989b891ff 0x7760f181dd04dd 0x10ca38ec5d70e39) (w 0xea420044338b82 0x202c419870c8b83 0x187442387ca9017 0x3de22680f68f97))) (q (q (w 0x286a419c44d09d1 0x51433c41c38386 0x2446505861a921f 0x112421b83231659) (w 0xb6416988190896 0xc7c19a861b11a2 0x123c24486e885a7 0x5640ae84c88647)) (q (w 0xc8c15682d29247 0x178c49183a9066a 0x1002169c31f0c36 0x99a191c43706ee) (w 0xcd6108821710e6 0x18721bbc02f011d 0x118459f48a99152 0xd406680e488c3)))))) (q (q (q (q (q (w 0x5bc0b98220806b 0x24f62f2861c9277 0x23ee26c851111f5 0x1ac2123c0b1048d) (w 0xc7c45449458b5a 0x256e18f8436928f 0x1be437a87010752 0x25a6452852e92c7)) (q (w 0x11c00c81af10b9 0x186c3f4846b04de 0x13fe4a284fe90bb 0xe2e1c6838b0b35) (w 0x16a24b7c05b070d 0x208c35845a98a16 0xa244b4482385ae 0x25ce285878092d3))) (q (q (w 0xe0c1c283091281 0x1e8c30588c88613 0x11c24c0c1c712eb 0x16840474987828a) (w 0x1f0401d89308b43 0x118446e847d1313 0x262e1cc87490172 0x297c01d833910e9)) (q (w 0x278c12a487586ae 0xd0c45d824f01d2 0x28ba127c385004e 0x27fc06f42558502) (w 0x2c074825504ae 0x93c02d820f04ab 0x1d2440b8089004e 0x224416783e507ce)))) (q (q (q (w 0xd5c184887509ca 0x262c1cc83851446 0x267648186b09327 0x8ec048499f87f6) (w 0x267c1d083a90166 0x9c07180e102d6 0xd6c3a4846d0112 0x237402785bf065e)) (q (w 0x264c23e8411083a 0xe141688a231316 0x113434240e18732 0x132649e84c88b7f) (w 0x1dee3bd88dd01d1 0x206c1d485070121 0x11f4208841d009e 0x284057877b00fa))) (q (q (w 0x44c2368a99015a 0xe141688a230636 0x206e1cc88a701e2 0xcac49ec8dd08f9) (w 0x119437c443b8876 0x1414048899d1317 0x94c0b588cb015e 0x22409980270496)) (q (w 0x107446e804f00ca 0xe14168841108e6 0xe64511843b114e 0x2cf43e049938172) (w 0x264c23e81238246 0x38421d881b0e92 0x1dea070ca230732 0x48c0898a990142))))) (q (q (q (q (w 0x229c511847d00fa 0x221c36c407d8732 0x1d240b588cb0eee 0xd6c044802701c6) (w 0x229c03e88dd0612 0x3841cc83851446 0x286238867080fb 0x1d240b588cb08c2)) (q (w 0xd6c044802701c6 0xe1451188dd065e 0x38603e80e10732 0xb3c1f283e704a9) (w 0x83c044803b0f82 0xd0c482800300aa 0xe6423e835700fa 0x84407087491446))) (q (q (w 0x22203ec21f043a 0x205c1f283e7049e 0x204c4c4835708c6 0xd5c3a484e500fa) (w 0xe6451180e108fa 0x1f6108821f043a 0x11f422c88751121 0x1f41cc832b11ba)) (q (w 0x19c203eca23043a 0x19f2050c0a1028a 0x15144d4898708ca 0x287c35885311206) (w 0x4cc4ed886d0142 0x7940f6816901c6 0x2c5404482d1004e 0x13c2088211070a)))) (q (q (q (w 0x24ec28b841d0732 0x882050c2670842 0x282070c16902ce 0x23744a0832d06b6) (w 0x1aa050c07d0846 0x22417281ef0f82 0x1ae1cc802f070a 0x19a433e892f0ce5)) (q (w 0x7c40f284ce8227 0xd0c3e0837d162a 0x3ba091c47d06ae 0x48c52f803b016a) (w 0xd0c035822700fa 0xe64050847d06ae 0x11b407a843480d7 0x155440c880b0226))) (q (q (w 0x3a406085310c36 0x2c540f68ac310da 0xb3c22383e7131e 0x237401d847d0f82) (w 0x154197833b0112 0x1f41cc806b00b6 0xdf459e406b8636 0x237423e84591122)) (q (w 0xe64035832b0672 0x1b7c133406b9446 0x2863f1826680fb 0xec2089c1a90d8d) (w 0x48e1ff840107a2 0x2220f2c1030251 0x85c41241f18066 0x277c30c424f8422))))))) (q (q (q (q (q (q (w 0xb961c3871884ab 0x1cfc39e87e50e69 0x2232184c7370e82 0x29842774357842e) (w 0xf9616b85c086fb 0x22021adc35b102d 0x2b1c30d4421914a 0x10ee35286a11076)) (q (w 0xb3a231c3df0791 0xe741cc873b0e32 0x155605681608a2f 0x1b6602b882d16f5) (w 0xd0a3bdc79f070d 0x1b4311479f8586 0x11ac3e2857e902f 0x128e25184b88f8b))) (q (q (w 0x12e6016802b1161 0x160a40dc78f0c39 0x238241dc23f02e6 0x20ec57682531716) (w 0x8fc12e8719157a 0x99a41dc8eb0316 0x161c58482a913e6 0x1a5c0a281410a9e)) (q (w 0xa0407885f50cf2 0x16f2436c0c1047e 0x1962429c14310a6 0x15c442986bb0f52) (w 0x99c35a819b042e 0xa0c43681a91302 0x8fc12e817b157a 0x291435d419b9076)))) (q (q (q (w 0x8fc12e819b1012 0x2b7a0cdc7a3157a 0x85c13345718f36 0x20ee15482111132) (w 0x15c417c48538b0e 0xe6454e8469118a 0x1622234c38908de 0x2e9434d883b1066)) (q (w 0x11a4429854f0282 0x3c42ce8283047e 0x1dc4087810700ae 0x60402c838700b2) (w 0x23220c0c0c1047e 0x11a61c38535080e 0x140c49c84951555 0x79c02d84690316))) (q (q (w 0x8fc3d181811166 0x60611f825d0b3a 0x79e0b082b91191 0x1ed2234c7b9148a) (w 0x2af40cd818112ea 0xe641d988d28303 0x1674234419b840a 0x15c62498b2e88d3)) (q (w 0x16261e283bf01b1 0x145a2a5c0cd0a95 0x1430745178736 0x11860a884608c1f) (w 0x168a3d1c5d713c1 0x20a430845a39052 0x17ae16185ea8c23 0x1aa3dcc00b117d))))) (q (q (q (q (w 0xb1422b406b82a6 0x5e60bc874888af 0x2e7a2b6c1590ad9 0xac45a8474984ee) (w 0x9362eb824c9053 0x115a2f5c2c70bd5 0xc36c42c18582 0x1b660e48a1088af)) (q (w 0x69a189c31309a5 0x43c44741a78046 0x29940d18b6289a7 0xe0a0d1c2f10f9a) (w 0x23da3b8c771138a 0x2b6c41a47cd8636 0x219a419c6990d42 0x214e34d883b8752))) (q (q (w 0x372185c30b0945 0x14409944a389ca 0x4b208ac119022a 0x404384411983e6) (w 0x256a0f9c6970e6e 0x2c4c0e7486d8202 0xf0c1218506839f 0x221e10d87ca90eb)) (q (w 0x17b2447c21b0c4d 0xa245d845ed8c02 0x45608a812c8c03 0x1112458c2d707f5) (w 0x135245fc443143a 0x13322b8c4cd0ae2 0x234e23e86cd11fe 0xcf420589e30a0d)))) (q (q (q (w 0x23863cc83bf1202 0x23de1fd8a510dfd 0x14e23b5c76b0eed 0x23fe154852f03c2) (w 0x9ac02581d90ad9 0x87c519404b84da 0x28c072426b843a 0x1dbc09640a38152)) (q (w 0x1a7c52c8103016a 0x9ac01c808f0d2a 0x2c01c816d010e 0x2ae2072c26b14b2) (w 0x2ac47d85090a16 0x118435188dd01ce 0x28c08180b50dbe 0x1a5434f8283053e))) (q (q (w 0x9ac52c803902da 0x171a051c14301ca 0x216451940e586a6 0x1e1c1d08ab8853f) (w 0x22a23b7c44d0afa 0x108422384430636 0x1a6c13a82810352 0xa0c3518a610ede)) (q (w 0x9940fd8add0d2e 0x22a61ad808c8edf 0x94c3b783991446 0x19a414f81730496) (w 0x2164454429f8286 0xd023b7c3991446 0x1861ad806700c2 0x2341cd883f0681)))))) (q (q (q (q (q (w 0x186439876f00c2 0x1a94033c50b11f5 0xe743518891044a 0x89634a869f040a) (w 0x1a6c1a0c44d0841 0x21cc3518293044a 0x1a8c1498340844b 0x172a1a0c8730d36)) (q (w 0xddc1a08a37107e 0x19a414f8061044a 0x1860a186490ede 0x28e324816f0145) (w 0x142c35282390a05 0x2984452852b0a12 0x1f0c54542258526 0x87413281fb044a))) (q (q (w 0x28c334806104d6 0x1f0c564887280c3 0x1a3a112c26503f6 0xc6c51142318462) (w 0x178c34b829f898e 0x2984351861b128e 0x6a4085869b044a 0x2d1c118827b04fa)) (q (w 0x7e2118c0610146 0x28cc0df806306be 0x8940a1823104d6 0x18e03080a3168e) (w 0x2ada051c0b503c9 0x1f043348447114a 0x1e1a0f2c69f0d2a 0x1f0433484470526)))) (q (q (q (w 0x1a940fcc69f0d2a 0x89434f81ea844b 0x7ac0f286a283d7 0x7ae1cb838483cb) (w 0x119a112c4af09e5 0x11fc30b42318f7a 0x2bcc339426b85ae 0xd06577870d01ea)) (q (w 0x19da1bbc1b30e7d 0x6cc306476f828a 0x22a60a3862e8f87 0x1be2497c1470c75) (w 0x2b6c2e049399676 0x1a0a2e0c69b0d4a 0x514347493b8dee 0x85c27849418ce2))) (q (q (w 0x1d0c135875292b7 0x24dc48847438eaa 0x88a49bc3a911e6 0x126a4bac1ef0112) (w 0x237431140218042 0x102a24dc6350c7e 0x25f220cc3b50832 0x18d61738a7d0f46)) (q (w 0x98a31fca530e01 0x22a434749818d6e 0xf8c53e82ce9153 0xeec22d894c9313) (w 0x946128812e8777 0x2f6005805f017a 0xee44f8845b0f25 0x10da22dc2c51452))))) (q (q (q (q (w 0x22ac279498f8202 0x264e1b581809157 0xe1c13b802b04b1 0x83c1b58181117e) (w 0x1eec331402b831a 0x21941c484f3151e 0x14442f48b0b019a 0x84410781bf0352)) (q (w 0x6343d88935041a 0x964598866684b3 0x83c0df802b0636 0x9661b58181031a) (w 0x1d743dd831b0055 0x83c0d487610eb6 0x6043d88935031a 0xc92015c25906d6))) (q (q (w 0x12341a681e30abe 0x4e4147868284b3 0x964262848908fe 0x15d43e3804902ae) (w 0x12630e85e50a62 0x13f424783ad0369 0x130413d822909f2 0x186c42f80490352)) (q (w 0x2c0415787770506 0xeb42ef4049824a 0x1eec0d481b504f6 0x6d630d885f08fe) (w 0x9663bb828316fe 0x96612c806d0d25 0x96431981b50c81 0x1ddc1418b291602)))) (q (q (q (w 0x2ca409280490ffe 0x18742f284270216 0x4e40da8b008093 0x75c594848d0566) (w 0x6a40e884c70992 0x99c3bb828304fe 0x179449185310aea 0x118c4ee41b58c3a)) (q (w 0x50c09284590882 0x22fc18d832b036a 0x99c49a80170092 0x85c1b581810056) (w 0x99c57e802b04ce 0x5f40de40498056 0x85c147856f0c82 0x189429d82f10ed6))) (q (q (w 0x21c431e86330c52 0x2ca4061806d00e6 0x994298846b0aea 0x3c425e8267002e) (w 0xcdc45f810b024a 0x19a410a847082fb 0x42c092817d0c4e 0x99c0248337117e)) (q (w 0xae1b581810056 0x116423e85e10881 0x5f614986828093 0xac1cc89130709) (w 0x1d12015c003000a 0x12243a7875f1542 0x20ec31d41b5891e 0xe1418884b6837b))))))))) (q (q (q (q (q (q (q (q (w 0x1d6a0e8c9351226 0x256a10ac92d0f4a 0x1adc0e2825989ae 0x241cb8215059a) (w 0x99c10b83850712 0x1ec448d85110bd2 0xe1c015877b0686 0x71649a80031226)) (q (w 0x5c40c481a71615 0x74411181c502da 0xac3bd83430f62 0x6260018913070e) (w 0x1d9a0d3c92f0d35 0x1a8a0e2c76516e2 0x746350869b0fca 0xb541a8850d0fb1))) (q (q (w 0x85c3d28a6b0f06 0x196c32a866708ca 0x1ac4481807f0cba 0x6d428885ff0bd2) (w 0x198c0c4861b10be 0x1f6210ac36b0056 0x85c3d28a6b06a2 0x196c32a84150826)) (q (w 0x17a403f8663042a 0x186c42f81b50a22 0x99c0c4802b06d6 0x5c411042159326) (w 0x54c047806b12ea 0x85401782238732 0x62210ac1890012 0x85610a884f0732)))) (q (q (q (w 0x241443282cb1301 0x2a543d7820f0732 0x6240158859031a 0x17a412c402b842a) (w 0x856144826c8313 0x228212cc00313e9 0x2ac3da428f81aa 0xb5611f88c9085e)) (q (w 0xc9619d8ad309a1 0x1032195c00307e9 0x514340434d96de 0x50c05f43ad8d3e) (w 0x3b205fc46f083a 0x11bc0a184230076 0xd0421943f5824a 0x10ce114823d10ce))) (q (q (w 0x10cc05980f111e5 0xf9c3d580910752 0x11b4223804f07b6 0x50c009847d1122) (w 0x149405f83f5075a 0x4c1fa814308fa 0xd9446e43db875a 0x3241cc814307b6)) (q (w 0x11bc092801300d6 0x284c12e4365875a 0xea423285b710be 0x13c04889ab08da) (w 0x11bc06482d10f4e 0xd9420888dd0fa2 0x11bc00980c907b6 0x4941cc80bf075a))))) (q (q (q (q (w 0xf6e0a285d086cb 0x24017806b011d 0x1541c143e78732 0xf6c007806b011a) (w 0x50c1cc836507ce 0xd961d6812508de 0x232c11a8a3507b5 0x10ce237858307eb)) (q (w 0x22bc0c68a3d02f1 0x10cc120823f07b6 0xfd61d6846f07ea 0x5ec16b881b1069) (w 0x8d4568825b0d06 0xfd40e08a95001a 0x2fc0278125075a 0x20d20e0c3650cf2))) (q (q (w 0x96c341817b05ae 0x10540ef43f595a2 0x28043418b69095e 0x19ac33f8867074a) (w 0xfd2219c9990cea 0x1e3c3bf84330452 0x186442f8807108e 0x704048861b0c3a)) (q (w 0x2fc1b2804f0cf2 0xfd64a0882b0383 0x19e433483650ce1 0x118e108849e8867) (w 0x19ca1bcc47f06f1 0x118c10544898f42 0x12de3cd868488c7 0x2082260c99d0801)))) (q (q (q (w 0x19a2262c211042e 0x13e615486710382 0xdb426345259116 0x20d40d484d909da) (w 0x1a0c2628685095e 0x8340bd818f0b4a 0x178c28885e90422 0x13e430e878f0c36)) (q (w 0xdb633885310b1e 0x1e8427cc3f50cd1 0x2e921b6c36d04ce 0x13e43f1455f80f6) (w 0x71c262852489f3 0xdb433984f904ce 0x13e60b7889a86db 0x16426885110311))) (q (q (w 0x1e6c34281cd04fe 0x85c1b682830c02 0x4e42af87b28313 0x17fc29885750f06) (w 0x254c1c541398a22 0x2664488813907a2 0x19ac33f859d0d0e 0x8a414882170cea)) (q (w 0xa0c0c486011012 0x19ea09cc67106da 0x11ac49d8a4907e6 0x26640e0882d1222) (w 0x43c3a482290d0e 0x20242ce866901e2 0x19c430081c70c42 0xdb414181390cde)))))) (q (q (q (q (q (w 0xdac00580030cee 0x4e442486788273 0x85c1e78b5e8313 0x1a0428885e9022e) (w 0xe2433a866b0cee 0x86c25b41c18706 0xe241cc86250312 0x19e40e0866f0706)) (q (w 0x23bc33941898272 0x1314219849f0eee 0x4e40c4805b00b2 0x62649486708273) (w 0x70633483f50865 0x62428382410ce1 0x158424282548313 0x2d3437081d70a72))) (q (q (w 0x12bc114823504ce 0x1a0c12e817b031a 0x33445782610ce6 0x191c3388abd1296) (w 0x174427a866b0cfe 0x18020ebc1390312 0x4e40c485d1157a 0x644182418983ae)) (q (w 0x6260c486708323 0x69618b81a50975 0x103401682610ce1 0x75c06a867083af) (w 0x19c458e8ace83af 0x75e09c81d70ba2 0x19ac30087eb0a55 0x9560c489990cea)))) (q (q (q (w 0x19c42888609108a 0x19ec3238413082a 0x3b218bc41103ae 0x18940a9836d805e) (w 0x2164043438f871e 0x18943378153005e 0x1f2c4438211042e 0x4e418b85d10c8e)) (q (w 0xac1c7867887e7 0x17441f98671019a 0x75c3238139062e 0x182412a43178822) (w 0x105420983170a22 0x75e20881d70cf6 0x286212ac0a501d1 0x2ce12a80b3016e))) (q (q (w 0x77a05bc4e70a55 0x3342a441df8a3e 0xe3e4cc893a862f 0xc5c2e880c913ee) (w 0x62409c86470ce2 0x1224337431783ae 0x17444a5838e87e7 0x191c33883f3108a)) (q (w 0xc5c0eb81890272 0x2e0c26741398382 0x1bec378885c8313 0x15fc2358159012e) (w 0x99a0e0c2890c1a 0x21e44fd41d790d2 0x10ba18bc1c912ae 0x2a5c367438f846a))))) (q (q (q (q (w 0x1c0a1f9c15902ba 0x12b454686ed0fb6 0xfd63cd86e3042e 0x12fc287838b0e81) (w 0x13ac2cf86ed0c0a 0x1cc43698211042e 0x10ce1c484d90ebe 0xe8e22483a311a1)) (q (w 0x122630e85e511cd 0x173a25bc2170dd9 0xe641f3806b173a 0x1ec3a387410126) (w 0x1a1c0a786a51602 0x1ddc14882930aca 0x1d7c39886d3096e 0x199c37687330ec2))) (q (q (w 0x49c07744b78122 0x11ac04c843689d7 0x147e35885c501f6 0x2c36f88cf1309) (w 0x1b7a292c4b7038e 0x1ccc2e789e3014e 0x14942afc4b714ba 0x11aa292c55f10de)) (q (w 0x1a9407880c10122 0x167641f84b68abf 0x1dda2dbc2570e05 0x83c2db82790506) (w 0x12dc0e3859d0422 0x2e822afc0910abe 0x157c2e780a70e66 0x136415d88808b3b)))) (q (q (q (w 0x179428886090506 0x285c22042bb8c3a 0x1a940a082bb0eae 0x1ac428885430c12) (w 0x14943b380c10122 0xa0c2ce81a90156 0x157c2e780a7101a 0x199a15dc4b70e66)) (q (w 0xaee15d8703019a 0x118c0d48371098d 0x18742f28091096e 0x1d0426c82bb0e2e) (w 0x118e1fa876686e3 0x290a1b8c76706e2 0x6bc105821114d2 0xc6c26388d50352))) (q (q (w 0x211c3af86d30706 0x12dc26c861d0bca 0x6bc1c48462835f 0xaec38b876706e2) (w 0x1c5c048849e835f 0x32433342bb8576 0x82c0e585cf0e06 0x12dc15d821114ce)) (q (w 0x205438141af835e 0x12dc24f82110397 0x30c19142bb8e2e 0x25bc10543238756) (w 0x106c4b28a7686e3 0x2c4404882ba88c7 0x72c25b42bb896e 0x149607888b68397))))))) (q (q (q (q (q (q (w 0x184a091c5b30245 0x1d9c2afc5110bd2 0x1f6c25681cb0422 0x72e38184b70576) (w 0x2c3415dc43307e9 0x14e412e856b0452 0x1b4c144849f0432 0x151425b81fb0ebe)) (q (w 0x6bc30e85e50a62 0x712048c7030122 0x1c5c58887670576 0x14442f484b70122) (w 0x2460e5861d0bca 0x198432b890b113d 0x96432641af8cb2 0x7f40c08a7304ce))) (q (q (w 0x166417e88350ca2 0x131c28781d90aca 0x136437b86e309de 0x197c32a864b095e) (w 0x14442f483470822 0x199430e85e50f1e 0x227c32c832f0636 0x71633186610cae)) (q (w 0x198432b85910cb1 0x185a0e2c1c5082e 0x45c30e878f04e6 0x105c33086570cb2) (w 0x8440fe82088397 0x6a40bd82fd044a 0x84264849d0c2e 0x143418d85e90f1e)))) (q (q (q (w 0x1bdc0e585110c3a 0x714048847f095e 0x10441f6865f0cc6 0x198432b889f068e) (w 0x196420b86030cca 0x196408b81af0cc2 0x8620b86610cae 0x6be048850b0ded)) (q (w 0x7163da84051631 0x9b411489970a09 0x71432981010512 0x151428486510c92) (w 0x10b432e85310dee 0x195c20d8411035e 0x198c010836b0cc2 0xe9c2b085aa835f))) (q (q (w 0x142c0f186dd0a72 0x25cc22488e8838b 0x197c32a864b038a 0x71625986190bf2) (w 0x14b429584490db9 0x142c32a864b038a 0x1e220e2c5110c12 0x71432e88930806)) (q (w 0x142c28885ff0a42 0x227c1a384110122 0x125c25e86610cae 0x100c48a41cb835e) (w 0x106c33081cb0f2e 0x1ff20d7c1af082e 0x1ec32741cb877e 0x1944eb878883c7))))) (q (q (q (q (w 0x89650a809083fb 0xa4c2be89730742 0x1922136c4d9089a 0x191c0fe862300de) (w 0x198432b889f04da 0x11e423b8021082e 0x75a0fec1af0cca 0x193407888950b02)) (q (w 0x26f418d833307c2 0x19943308799077e 0x19c04841d78ca6 0x118c329828903ae) (w 0x198432b889f0836 0x6bc33284d908e6 0x28520ebc1fd0cba 0x19c136c091077e))) (q (q (w 0x19740eb81390526 0x6bc332841703fa 0x166c2cf8a6883af 0x1bdc1c685e90a1e) (w 0x192c26c86e30a22 0xd1c208865f0caa 0x19943308657113e 0x198c25781af0042)) (q (w 0x2514463402183ae 0x86c0a3849e835f 0x28fc567864c83af 0x12c32885a50452) (w 0x1f8c3bb82670422 0x7f633282890cbe 0x171a139c2a709e5 0x9cc25784b3038a)))) (q (q (q (w 0x11f41c48205079e 0x136c0fe8143028a 0x18243f484470a56 0x186c3c388470c46) (w 0x142c30e81d70a22 0x1954048828900ce 0x8432b86610cbe 0x1e2a0e2c6530c92)) (q (w 0x199427a865f0f5a 0xa9c2fd84d709ba 0x71430e88470512 0x194c30d88070fd2) (w 0xed4476857e83fb 0x11f432e82050202 0x220428484470396 0x1fa440381fd11f6))) (q (q (w 0x195c0a181c50c36 0x51c31182890cc2 0x72e32980210c92 0x260c32e80c10221) (w 0x24cc10641fd9566 0x194215dc651031e 0x197215dc2bb0fb6 0x1aa406085890ef2)) (q (w 0x153c03d865916d6 0x193c10b89550b0e 0x194c32481fd0576 0x7f601081c50396) (w 0xaee0e587a10ca5 0x187c1cc8b8d0c99 0x19441088623136a 0x194c324849f03ae)))))) (q (q (q (q (q (w 0x99c01081c50396 0x167c5c442bb8576 0x1df4144838d11f6 0x192c257849f0c56) (w 0x72c329865f0caa 0x19642f481fd0cc6 0x9ba17ec5110576 0x1fa410c80750ada)) (q (w 0x1e8430d849f0512 0xaec32c81cb0cbe 0x1994470865d0202 0x195c01081c505fa) (w 0x249a0e5c6530c92 0xf417d84590c02 0xaec0e58447049a 0x7140fe85110c12))) (q (q (w 0x198432f86550c96 0xd2413341c58042 0x220458482a90cca 0x15442a788070b0e) (w 0x1164060846f0282 0x71432480211172 0xe842c54141888e 0xdac0c081490f1a)) (q (w 0x840a0865d007a 0x1e1a0a0c447038a 0x7f604881cb888e 0x20f41c041418282) (w 0x35c1d086b10b8a 0x268c44481810812 0xf41b582e1072e 0x198422c87c10cba)))) (q (q (q (w 0x111c0e280210cae 0x8fc269864c84df 0x1ee215dcab3136a 0xaec531858b0dbe) (w 0xb8432c807b04ce 0x1da41df88b91122 0x198432380f50cba 0x3c40e286490cae)) (q (w 0x5040fe826f0042 0xa4c137864681eb 0xf2c531414181ea 0x9be23f854683fb) (w 0x9bc3328b1103c5 0x198c32c861b0bc6 0x5040488269134a 0x191c22c87c10cba))) (q (q (w 0x195c33080f50526 0x3d60e286490042 0xb4433187a30951 0x1b8c0d784ad095e) (w 0x84410b8267107e 0x19640cd865d0f36 0x195c33083990736 0x12f401080f5038a)) (q (w 0x20fc4d9864c8283 0x99c4da823f035f 0x19c10882170122 0x191c14985410ca2) (w 0x50423e814302a2 0x8407a81c509b2 0xa4c19a87768283 0x50c0a8864703c7))))) (q (q (q (q (w 0xaee0a08665038a 0x192c28885e916bd 0x81419a83cf0caa 0x50433282bb08fa) (w 0x71401086570cc2 0x211c4bd414181ea 0xaa4452858d0a56 0x85c0d782668577)) (q (w 0x26d411f82bb0422 0x199426c80670122 0x191c149865103c6 0xe2423e814302a2) (w 0x8407a81c50282 0x238c06a864c81eb 0x2634036826716b2 0x198a0a0c6510cae))) (q (q (w 0x181413384af1402 0x1944048850b00da 0x6020d7c66509b2 0x50433281af0f2a) (w 0x51c3bb82830ca2 0x51c3bb83d70436 0x71407a86230436 0xa342bf40f58c92)) (q (w 0x183415287c68283 0x1dec03289d6835f 0x135c4b441c5872a 0xa364f5809083c7) (w 0x242152c2b714b5 0x2c0c44842e18a0e 0x103402742fd807a 0x234429186e8865f)))) (q (q (q (w 0xc7c30e85e50986 0x1a2c4bf89d48667 0x90e1218bab0a06 0x3ba19ac1450271) (w 0xe3413941a5834a 0xd2628885e90966 0x267a1c0c7eb0bf5 0xcc41c183a115b6)) (q (w 0x104419a804d1126 0x2c5c1d688dd08ee 0x136237841d009e 0xe562cd859f0701) (w 0xe5425982a706f9 0x144428785e90c12 0xd1c02686a311f6 0x2c5c23783ad11ba))) (q (q (w 0xa4c34486930d3a 0x1a5a026c139066a 0x224423e83990692 0xe521d3c14305f6) (w 0xe9c4938451089e 0x1a7428885e90c12 0x13414986890d26 0xcd458b8125075a)) (q (w 0x6044a0404d8272 0x12cc10b88ab071a 0x1824030892704ce 0x113407b85110d22) (w 0x1a24149804d08da 0x4e419a869d0d26 0x1645a0404d824a 0xadc19f8055040a)))))))) (q (q (q (q (q (q (q (w 0x51c32040618736 0xe36490868e81ef 0x7be0f781ed1285 0xe9e31181470c91) (w 0xea41e7c50b0dd1 0x856080821487af 0xf8622584db0f01 0xfd607f8321086d)) (q (w 0x1c4a191c0fb0645 0xefc04844038c2e 0x92627a8248877f 0x24211ac2350121) (w 0x8ec04842398472 0x102628180908477 0x242216c5010121 0x13d428944338a0a))) (q (q (w 0x118e3e7809088a3 0x2421e5c4f50795 0xee404843b5876a 0xef61de80908773) (w 0xf321e4c4f50791 0xf1404843cd89ea 0xf0e1e18090878b 0x145211fc23f0121)) (q (w 0x904048447989ea 0x12a646480908483 0x242256c8bd0121 0x13d44a744b7920e) (w 0x134e30a80908987 0x18b2280c68b0121 0x13d43b9450389ea 0x141e27a89168a0b)))) (q (q (q (w 0x242286c4f51321 0x26f404843e387c6 0x14564f780908a27 0x2422a0c4f51005) (w 0x13d4527454f93b2 0x15f62c180908ad7 0x2422c0cab30121 0x13d455245839562)) (q (w 0x162e55e80908b13 0x2422c6c4f5154d 0x2a7c048459191d6 0x167658b80908b33) (w 0x2422d2c9e50121 0x1e3404845ab95c6 0xd9e1b380908b6f 0x2422e7c8970121))) (q (q (w 0x13a4048442f885e 0x177e3d4809089d3 0x25821b7c4f506dd 0x13d441345e189ea) (w 0x184e48c80908c07 0x292226fc4f509bd 0x13d4189461589ea 0x188e5cc80908627)) (q (w 0xfba2b9c4f50ae5 0x2eac04843ef89ea 0xf601e80908c4b 0x292a2e1c5c30121) (w 0x13d446d462d89ea 0x191e45980908c67 0x242326c4f50e49 0x13d44d5464f9336))))) (q (q (q (q (w 0x6060c080908cb7 0x242184c4f50611 0x1ed404841e783ce 0x11a623480908cbf) (w 0x10ea333c4f51309 0x159c048443b89ea 0x12e625c80908acf 0x242335c4f5117d)) (q (w 0x13d42e0466f90ea 0xe3e1c780908b83 0x6d2339c9890121 0x13d402441b589ea) (w 0x19d647880908093 0x91a20cc4190121 0xb54048424789ea 0x116e22d809085ab))) (q (q (w 0x7f2134c4f504d1 0xbf404841fd89ea 0x90e121809085fb 0x212a026c04d0121) (w 0x8c01f819d0342 0xfe05d80e901de 0x32048c44d0461 0x2020cec21f043a)) (q (w 0x1cf439f861d08fe 0x1c044a386f48103 0x13d625788fc8463 0x141e21f83d90a0d) (w 0x1a3c14980b7130d 0x17fc304850b0a42 0x2de20886710a22 0x14cc1b981b70901)))) (q (q (q (w 0x137429c41b78ac2 0x6de144852b036e 0x594240829100cd 0x6dc11685790b2e) (w 0xfe443386e90932 0x182437886ab0df6 0x14c42a286190bf2 0x142c28885ff0a42)) (q (w 0x59606180c50822 0x1c04377828911f5 0xfec28683a114ee 0x1e1a0dbc04f1316) (w 0xe942cd85c712a6 0xc040b2899507fa 0x13c3e08347036e 0x1bec20e842311ba))) (q (q (w 0x1bcc37e86f10d56 0x240c34780b70236 0x14442ff85210d62 0x14aa05bc4110a16) (w 0x39628589b101ca 0x265205bc0b70ca1 0xa0c0334165933a 0x2374275847c836f)) (q (w 0x1bf4116c08900ca 0xc064a081430de6 0xc0410284771695 0x25040a186f30dfa) (w 0xd1e102847c8603 0xa621fcc6e70dad 0x22641fc442383da 0xe6407480a70d5a)))))) (q (q (q (q (q (w 0xfe60a1808d08ee 0x2bc356810912b9 0x1074129824b0866 0x7b423e881f016e) (w 0xbc09083f9010a 0xec3e081430072 0x1bf44a086f30602 0x2ec0718346810b)) (q (w 0x24f2071c03b0f82 0xec3e080650106 0x4cc042812a8107 0x1bf43e080e30106) (w 0xec4a081430de6 0x8b2042c8a90602 0x168423e40398072 0x21604286508267))) (q (q (w 0x1b5a0f6c3a10859 0x22ec380422d80da 0x1b5c37784d709b2 0x1a3c03681d70c0a) (w 0x38c076424b895e 0x133c0278b0f01d2 0x159438086070d9a 0x135c26d84dd09b2)) (q (w 0x92c31786510c0a 0x1bec28584af0f06 0x1bcc37e86f10d56 0x1bfc28885ff016e) (w 0x94e0a786508497 0x22dc377424b8496 0x139426888110352 0xc6c18f87010386)))) (q (q (q (w 0x23e4168832e8603 0x30409f830106f6 0x1c0410c879a8603 0x3c437583170aca) (w 0xc04088846b0dde 0xe6c37380790dae 0x1aac37d83891242 0x2dc34780850de2)) (q (w 0x17142d686f90dea 0x24dc37743018d62 0x1e1c02782830512 0x11f422382690a16) (w 0x2dc37986fd02a2 0x248418086f90496 0x94c23e43018d1e 0xc0422c80b704a7))) (q (q (w 0x184448086ac862f 0x2ec0d282f50766 0xe741cd83bb0ca2 0x1bf41c68151040a) (w 0x116412580b70de6 0x19420d2c3170602 0x2dc347847b007e 0xe5c1cc862f022e)) (q (w 0xfe37e86f3034a 0x69401f88850495 0x6943e08252834b 0x2dc37986fd007e) (w 0x18bc1088b4e807f 0x11dc46e81d7093e 0x1a3c04286f30dfa 0x1ac09941a5829e))))) (q (q (q (q (w 0x18ba099c14f0732 0x1bf40d2813303ae 0x1944377868f0de6 0x18340d484c48267) (w 0x1af20d2c289093e 0x1e424f81a50432 0x21437886ab0df6 0x4cc37a86ef0d1e)) (q (w 0x69658887e08267 0x2c4438084d90575 0x1bcc0d185c30506 0x86c01f8133010a) (w 0x1c02125c91f0dea 0x2c4436b42538abe 0x86c257806d04a6 0x1bfc125822c8603))) (q (q (w 0x8b6099868f0602 0x27ec15d8187049d 0x170c09980850506 0x2c4438084d90322) (w 0xfc09986ff0de6 0xc06041808c8497 0x1b9c03582230732 0x1bf412586d70ca2)) (q (w 0x8b431781510de6 0x1ac18082228497 0x1e9432883890dce 0x1bcc37e81fb042e) (w 0x92c116862f02a2 0x94e58882528447 0xe241fb8025011d 0x21cc38086e30486)))) (q (q (q (w 0x94c10884c5049e 0x12bc11186d70de6 0x54401f81330496 0x17b2012c22d0c5e) (w 0xbc04340138026 0x189405485ce810f 0x9b2054c515051a 0x43c2a7858107c6)) (q (w 0xefc26982248267 0x88c09984408447 0x2a61df86fd0152 0x56a056c0ad0519) (w 0x3cc24f81410432 0x21437d80250ce2 0x2a402780c30dde 0x4ce3c881788153))) (q (q (w 0xf5a0a0c8bb04cd 0x22ec111c75d08fe 0x8b624a85910926 0x594060819704c1) (w 0x164441b873b0056 0x5d457d8553092a 0xe420cbc17702e2 0x16542d7806d00f6)) (q (w 0x121c53487a506a2 0x65c20984150e46 0x211c1168267042e 0x2bec51987510c3a) (w 0x5c40bb81750aa6 0xc6c2688222832f 0x183440c81a911f2 0xa2457d84930c36))))))) (q (q (w 0x5d42a987110202 0x462111c17102ee 0x2bc3408447029e 0xf1c052892b0292) (w 0x8a421986610742 0x186c2bf82231032 0x65c38882890202 0x28cc3a882cd092a)) (w 0x65e0bb817102ea 0x12542bf82290811 0x2238202 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193138595101796551330933850118),(3,1026919682631073927),(6,1026919682631073931),(8,981883686357368922),(9,564565645203929936007949082760),(10,657604719695413264),(16,14564384920),(18,1491101),(21,963884132261617799),(26,6752269527285920596103),(27,65289410570967669760229511),(28,564563529214851262978884575377),(30,995415378846400626),(31,12215099507),(36,542282422412912139992214683763),(37,777458384895057663468281143342),(38,10469916705),(39,1753174),(46,15772278923),(48,37887460549787936848725310907828347025),(49,842269347316768798),(51,7718395964),(53,8412647649398928646289),(56,10625680396668002091036),(62,1058448728715903022),(64,70730646877534465519370282),(65,564559296720049967719899046025),(66,1490977),(67,435806883542358035070301847687),(72,481935193209544730),(80,11677433888),(81,56826413324833400894414988),(84,8080511673878683312151),(86,986406526297202802),(89,4381463517766556177396218415202451),(91,14564114547),(94,4462655047742850250367179798225035),(95,118209782186017),(99,1765458334472880134),(105,972895731307700371),(109,117659959230615),(110,1062978719307120844),(112,7158133933400661246086),(113,564559296720049967720167514249),(114,7707600405823136681204134921601052),(117,15772238025),(122,1761432),(123,1035907085977788447),(136,409860003831472150),(137,11476099122),(138,544759510679549847462585991314),(139,1026937277300465858),(140,66497783078335928956305556),(145,1010262439420710375717817466898),(146,10470162465),(153,1049464069583921324),(156,1277980),(158,1058466873409659027),(160,129758144192558),(164,50583642456090),(170,80273610948643),(173,513465336524537874),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,517963990832963606),(179,873791246241448070),(180,873793445264703622),(181,873797843311214726),(188,1026919682832433320),(190,126454307012669),(191,15772377295),(192,102816619053134),(194,788223404620783751),(196,15772131498),(200,15503581319),(202,1040440377788973190),(203,1035953823008080055),(204,1035927981128999046),(205,4746648414411405733706732735578257),(206,8412526042863006523531),(209,127007485976711),(210,8671014676763183071400),(211,119856431841313),(215,2176927492972508094490),(218,1666451723256750181),(219,12684517483),(220,163425616307353245215308726278),(221,10994736874783114616842),(222,111833681743350910123655184),(224,6715096760428146188314),(225,129204361732241),(226,7637875372410832879761),(229,14832001084),(231,56221766037669437796352171),(232,916146359718112981084990226462),(233,1040449175492681894),(234,1053944579064422538),(235,3959676945),(238,1414190210337841178),(239,7708226808319087319487820377636898),(241,15905554491),(242,14832697374),(243,56524034345510701504708722),(244,127005875363891),(245,13893181638),(246,16375496787),(247,544757696995631995089851752600),(248,7674750846158937096327),(249,981897980947316763),(250,8744747595017273712788),(251,8043717277023668322442),(252,121509457584158),(254,539807147055739804713321906291),(256,401447),(257,166029410254886),(258,1026937277300359313),(259,8412526042313250930856),(260,96768433111086),(265,1819509228327788578),(266,1414180314733232159),(273,8449122246148300955679),(274,14228799602),(275,1058452574858985606),(279,168232929878034),(280,8634004068082115108906),(281,118209782390931),(282,100617462112370),(284,102816485367922),(285,99517816004722),(287,102816619585650),(288,100617327632498),(289,12550561906),(290,837769598330101906),(291,950359589014364275),(292,837768498751094899),(294,69521647338553068435914952),(296,66497598520821549844570252),(298,7969943787335100579987),(300,1053944579668435079),(307,1425454),(308,69823878793456174564089971),(309,13208386729563971575887),(310,120410953384050),(311,13355960682153648021583),(312,32438948806682),(313,202317119488033),(314,851283145722814619),(326,120410953105522),(327,968389382498607239),(333,517972787932479526),(334,15638077608),(335,13356375034210422710314),(338,129205704024239),(349,59377654824992),(351,1040438176349503622),(352,1035949424760234190),(361,4243233072146943696927),(362,981902379061796978),(365,12027664488512367419398),(366,12027736546106405347334),(367,972895731106570441),(368,14094319730),(370,111063963557966),(373,1058474017013694603),(375,118211392749703),(378,1044962121505947848),(379,1035941177416278150),(380,1035945575462789254),(382,70428341703263489957052530),(386,15503581350),(388,7505070978810781986970028349177906),(389,15637995687),(391,118211527385238),(393,576949881779781130929118003315),(394,50780788071051228687237254),(398,2028466290842674116885172300431366),(401,104584701379487241093767187),(402,1062978718636040331),(403,12175328513094859710474),(404,117112015798416),(405,1035930730847658123),(409,4243233075995502854223),(410,10469253151),(415,981897982156300426),(416,981886983817388059),(417,1053962173263995018),(418,1053962173398212746),(420,5302198305),(422,69521204589650608743833750),(427,202317320814639),(428,15772262570),(429,111611974221965),(430,8412701699742960730266),(431,130307832676497),(433,104580127140965141401460814),(434,932345738648887327),(435,1049459124130234482),(438,7969714099905612619911),(439,127008023109747),(440,932353986329436299),(441,117570471193471488694116358),(443,8634004010904221769771),(444,63229100089386),(446,1657453312712507422),(448,940945654131670854651693367330),(453,15052993570294656000066),(455,8043744287075083632754),(458,7708226803482793686665552344875042),(465,481935193746874447),(467,10201727009),(470,15369207841),(471,12470512451469814947858),(472,12470512453668838203410),(474,118211795902578),(475,13960339651),(476,120410819158130),(477,68916852351314832554958995),(478,117112149532786),(479,120410953375858),(481,118211661160562),(482,120410684416114),(483,981902380739747986),(484,963886882650996851),(485,981901281160478835),(486,981902380672106611),(487,7718322258),(491,63228496011351),(493,5756041752418271371295),(494,8634058125025498710151),(496,7785373773),(498,103367400792108542871592982),(499,8412647630705620295815),(501,73752592536779443454320793),(503,8080637788417044865139),(505,1630431714076123171),(506,12765556771658379026443),(507,7158178969948368552070),(509,1540279456911474758),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(513,13208904686951492796474),(516,16376021106),(524,968391028141899890),(528,7181402172),(529,103916332548273),(533,12282282035),(535,981902378457514098),(536,1558296054712647754),(537,134154512908402),(538,1558296054712582170),(539,1558295504352788506),(541,8634112118189757710366),(552,16443408499),(555,7896138809287613046923),(557,4766930823712604552261093613953138),(558,15772393674),(560,923324245609709713),(561,7158178972145177116786),(562,12618090910408166268998),(563,12765628834750780792858),(564,6936818045460558168178),(565,17594266632214),(566,119857237147681),(567,10470228001),(568,3221487645),(572,16443146355),(576,194620672491619),(577,194621209362531),(578,194621209395299),(580,936862529195171882),(589,119310703001616),(591,3959816224),(593,1058465773025591468),(596,115461271773298),(598,120410818691186),(602,126453501706273),(603,71031550081331611405697138),(604,896319142465953906),(605,15638003880),(607,109415461453000495118254187),(608,47834259308566),(609,8043753311868605218931),(610,1392689),(612,58830449360938),(623,8043748803866770071667),(624,534850550014494001255939178630),(625,10551803340134145040406),(626,15906472108),(628,126037084249176273226006554),(634,1612351895698726950),(636,12148154512),(637,13577857607020696944687),(639,3948067152569081397327),(640,14295646322),(641,8523377665534265466995),(642,579422437386274564424498511987),(643,8117553800061971415155),(646,1058466323318284403),(648,413),(649,990912325082046578),(651,116562259484750),(655,409868250168680467),(658,10402357290),(659,963152109616575732607795412998),(660,127008022847623),(664,432),(665,14351864145614343323654),(666,1035945575932575878),(667,14499438098204019736582),(668,213311967035426),(669,14942159955973048975366),(670,15089733908562725388294),(671,224856839127074),(672,6899902034917157068915),(673,3514655),(674,3547451),(675,1630361895557619791),(676,100617059221639),(677,824242854582894622),(678,3514653),(681,963869287847886934),(682,7158142938951252525190),(685,158886141460514),(686,3350817),(688,3187043),(689,3187015),(690,222108060057634),(691,15369388146),(692,14698537165),(693,79172689879056),(694,3911160128880882573322),(696,129206173728936),(697,1040433780786274419),(698,3547439),(699,3186995),(702,12081053810),(703,32989308665882),(705,134155117191282),(706,80273610948675),(708,15368888435),(709,102816619225202),(710,810742502201925747),(711,3547457),(712,134152969445490),(713,8412692693643553161369),(714,14647165200672710262850),(716,102816619503730),(717,15052993570294320398402),(718,1597554),(719,224856839168034),(721,1053963273782313099),(722,945858188544196722),(724,517963990430081053),(725,986406527370879090),(726,3514703),(728,80273610948709),(730,136128068501605072126751667825461470355474),(731,6567554351181762887706),(732,3449175),(733,111611974123661),(734,113259361976353),(735,1053928081825964123),(736,846820508149536170096906715158),(738,3514715),(739,247616118703174372530829410332),(741,80273610948638),(742,1035908187906162790),(743,8412701704137785655410),(744,702641815480746012),(747,14497276099),(748,129207382007947),(749,3449191),(750,69823509818040105039192202),(751,100615582802034),(752,837770147750289523),(753,3416427),(754,3481963),(755,1053922586415644778),(757,118210990121095),(759,990912328639144083),(760,134706080940236),(761,972895730502393991),(762,7600900817820719300686),(763,100616455241779),(764,3449203),(765,1711570175788548144),(766,125903880405126),(768,12483526717),(769,981902930159935603),(770,7785513064),(771,14942313108601580388418),(773,116009685147786),(774,32989308600346),(775,8486488680436113793171),(776,990912328639283339),(777,120408805367922),(778,569518312461471699435135221875),(779,196819494387782),(780,420),(781,416),(782,424),(783,972895730905047175),(784,58639839069354977142194310),(785,824239005419749490),(786,10403078258),(789,202317321011280),(790,113257550340174),(793,70730056608798486438461555),(794,127008023060618),(799,1053968768856645731),(802,11878760480),(803,842273747041992818),(806,579422134970316159343226077299),(807,846779546565034098),(813,8117553798412234236019),(815,102816619348082),(819,6899902032168378056819),(821,8080637785666051260531),(822,909829941280743470),(823,118210050547826),(825,8523422702079556730994),(826,8670956105778502656114),(838,129208119345182),(851,118210788794518),(852,1040450275608510671),(854,100065357152390),(856,428),(857,1504253408134668358),(858,126455515504777),(859,8412557571359201657000),(861,927821796849270862),(863,14315123807345938333762),(865,981864992377716826),(867,3959832618),(868,13825851536),(872,8633918497494601515146),(874,1053958323832209555),(876,129205167055002),(881,7181500496),(882,11812593707),(883,13825916975),(885,122407096840658888262115334),(891,7785472088),(901,213862125977699),(910,14497112150),(929,886435798775263908915116195919),(931,14942159963120948469778),(934,127005875363883),(950,196819561537571),(951,107212852961311),(952,8744783628215493673154),(954,68916852360328080130695362),(955,4026925088),(956,10551947470165694996502),(958,202317119479885),(959,3449209),(961,206715971493976),(962,8486484160886587252763),(963,7718273084),(964,15503925446),(965,94904883147790148037869610),(967,3481959),(969,1058466873409683663),(970,58829174079505),(971,127008895467718),(973,7181303856),(974,1026940026280861894),(975,1053962173196869770),(976,3959808032),(977,972895730300936330),(978,6912868400),(982,15839617067),(983,129205167055014),(987,13893156945),(990,347),(991,13960339527),(992,1026942224498704541),(993,481918149437284378),(994,6751778579393078878234),(995,26391433527334),(996,120410416398475),(998,1504317188130594886),(1000,13893157009),(1001,102816485294234),(1002,109962371203209),(1003,409860004838113311),(1004,247613398288011824690650169360),(1005,127558852468911),(1006,963850593868234838),(1007,3481935),(1008,1044962119358202024),(1009,4026916896),(1011,7785504860),(1012,3416379),(1013,490938543704129570),(1014,837749804301860922),(1015,8412710713539755106498),(1016,1414162721943052317),(1017,3481903),(1018,846820508149126327687409426454),(1019,107214867234971),(1020,64080595611984007657504902),(1021,14765744323),(1024,70730646931632093517660294),(1026,1040432131183337622),(1027,3416445),(1028,103366643826827),(1029,86446239720617418101612566),(1031,14430003350),(1033,129206576603275),(1034,127005875372207),(1035,83572547772447),(1036,3416411),(1037,359),(1038,708167595791243854139286085654),(1039,100067639132328),(1040,11812552750),(1041,463919145969901590),(1042,11812519982),(1044,2332724718724998253256490438705158),(1045,11677589535),(1046,127005875364010),(1047,8486484121853924925523),(1048,13826023471),(1049,13208904702351903080478),(1050,196819494158374),(1051,4243215057748501389391),(1052,1053905541636317214),(1055,102816149790859),(1056,68916852234211894783967389),(1057,118211795427475),(1058,102816619372691),(1059,3481969),(1060,129206509232267),(1062,8670951602728899829916),(1063,127007553347719),(1064,11585037195888474431514),(1065,13651572462491592441886),(1066,118211460325511),(1067,66496823744058005491163275),(1069,2028448957264014187361744988487686),(1070,17780452848009836216964170560007520274),(1071,3416435),(1072,1441278886632980512),(1073,117657945956491),(1074,114363102060679),(1075,203417369329714),(1076,1053944579131490442),(1077,103916131229862),(1078,104576031409769848825667615),(1079,15771852939),(1080,129207314800838),(1083,102816082665626),(1084,11745444009),(1085,3689763185494476677154),(1086,14698438810),(1087,1058466323049865370),(1088,208914390679612),(1089,13893157025),(1090,127007553347785),(1091,5973344273),(1092,118211393167510),(1094,202317320814640),(1095,9664077854),(1096,1026942225773822146),(1100,96768768565387),(1102,118211795796118),(1103,1026940026482163906),(1105,481917599077490714),(1107,114363102093451),(1108,12214992929),(1110,1695939),(1111,100616656593031),(1112,12618036865563303231567),(1114,175925014822941),(1115,3959767066),(1117,129758144192687),(1120,118211594494102),(1121,100065222189087),(1122,11409686577),(1125,100617461899411),(1126,1292583126337929242),(1129,71335294308881244779823264),(1130,199018786078794),(1131,109412682498185),(1132,2028466291749516060052333485178886),(1134,1026940025743884441),(1135,15772328138),(1137,7158178974346683531402),(1138,127006882062511),(1145,517964540790104090),(1146,1040450275608289415),(1147,103371644007166285533864018),(1148,12765664862997775466522),(1149,7785504828),(1150,13208386729564038815782),(1151,960756330244685100811729256480),(1153,3514711),(1156,990910679237206161),(1157,129206576603341),(1158,15772254410),(1159,927827290380050463),(1160,63779392602162),(1161,13356163207),(1166,202317388111933),(1168,113261912653855),(1170,12282150951),(1172,14161469587),(1175,981863889644036127),(1176,7969808679346547925128),(1178,127007486042247),(1180,981886985562218523),(1183,120410483581133),(1187,486447589735653418),(1188,208914994782300),(1189,127005875183751),(1190,990912328638898323),(1192,1040450275608436886),(1193,224856839266338),(1196,12765628834200219279389),(1197,202317387923503),(1199,3689610048812018393098),(1201,856725237389638863760793460762),(1203,12507189738243388162054),(1204,7248511035),(1205,1035927981598785670),(1206,972895730301067417),(1208,1058466873409249419),(1211,208914927673436),(1212,65289927314005407328051336),(1214,15503794342),(1215,16443408573),(1222,1058449279075721355),(1223,12765556771658043711519),(1232,114363101438023),(1235,129207314809039),(1238,1058456975590146186),(1239,1040445877025063113),(1241,968374537145409671),(1245,127007486197895),(1247,1044962121035997319),(1252,114363102470279),(1255,127558852403369),(1256,1053962173465280650),(1257,8670951612624504479882),(1265,873796744135131270),(1267,8486470663288824971398),(1275,127005875363990),(1278,873794544776331398),(1280,15503646895),(1288,129205167014042),(1292,842272098311438490),(1296,1035947225669755014),(1297,13893189777),(1298,129207314800785),(1299,13825605679),(1305,98967590600734),(1308,113260167282749),(1309,995415378779332754),(1310,837765749569536138),(1312,1053955569616281631),(1314,103366643605651),(1315,8634062630277010899082),(1322,96768768680071),(1323,127005338452103),(1325,129206173786287),(1327,121510666248348),(1328,15704367134),(1330,127005405601927),(1332,202317388111920),(1333,202317388111919),(1334,168229171781655),(1335,179776862388258),(1339,990912328639144093),(1343,1040441477300601000),(1344,8671010156120789852331),(1345,65894353330339971014918343),(1346,15503524006),(1347,6862999541770311876754),(1348,1062978717159375020),(1351,128658296356969),(1353,1058472370632253579),(1354,100617059377297),(1357,3689623566208104488970),(1358,118209782366361),(1361,8412710712440646025373),(1364,1026919682631073959),(1366,14020579417504619397136),(1370,990912328102273181),(1371,208914390679581),(1376,1044962121572728967),(1378,118209782145054),(1380,15772033194),(1382,1026919682631098536),(1392,113643307179340436815233058),(1395,873798942822842502),(1396,1053941280395296874),(1398,927840490828922958),(1400,8486322025807343886470),(1404,810742502202146832),(1405,1035926881885814886),(1407,129207314538635),(1410,113262180384815),(1411,927843781712404511),(1412,175925887361056),(1416,15772115119),(1418,7674629255567074533516),(1424,1067467472507240593),(1425,837770148085809267),(1427,56825417187140971892138077),(1433,15571148995),(1434,7674768860558251925640),(1435,119857237680263),(1436,119859250946183),(1438,7674750846159474008204),(1441,7969817691493806317718),(1442,13208332681419566997542),(1444,128656685768782),(1451,128656685744175),(1452,118210050842771),(1453,125903745441823),(1457,128106997792936),(1461,1040450275608486038),(1463,1035937327380496551),(1467,71032509456151275084267654),(1468,8080606261020361638022),(1470,100617260548135),(1474,7158178974346951868550),(1475,127005875364008),(1483,7932924190700526944342),(1489,58639839069354975732777094),(1491,15772016779),(1492,4206308036809350012946),(1494,109412029908202684592807978),(1497,118211393142934),(1498,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c116c0670eb9 0x404111860d0352 0x1d4424987110512 0x5dc0b881751466) (w 0x103c5b782608447 0x344330424b82e2 0x22ec5ac83cb0496 0x16440cb8493059a)) (q (w 0x1982125c4950446 0x185c16884c3083a 0xb34125875d08fe 0x164430c85db032e) (w 0x5d457d84950446 0x145a0cbc17702e2 0x99c1668b5b00f6 0x235a111c4910fb6))) (q (q (w 0x88458a808b02a6 0xd0a045c17502e2 0x2be40458055099e 0x1f1c0d4806d0706) (w 0x1cec25384a502f6 0x99c10b822300f6 0xb2c51981970fb6 0x5dc0b884930922)) (q (w 0x5dc40f408b82ea 0x22c0cbc17502e2 0x2a741e082488117 0x1e1c22386610882) (w 0x1c4414484950b06 0x1f12111c1770116 0xa24519822301e2 0x5d40bb81710e22)))) (q (q (q (w 0x99c45d822c8447 0x88c2498777042e 0x8b604584950b06 0x9f41d082291221) (w 0x1a0422c810b14ee 0x163411682830526 0x5d40bb81710446 0x1bf404584950b06)) (q (w 0xb3449483c88447 0x92e22c8a76845b 0x1cec282807b0281 0x18445198ae70056) (w 0x124c16682cb0bde 0x5c40bb81750e4e 0x50624a8591045a 0x92c340821708e1))) (q (q (w 0x1bf424a8591045a 0x1d72127c08b0446 0x93c13388bb0842 0x1a041498141088e) (w 0x12542c8822d0496 0x1bf4111808b0926 0xb5c512873a8283 0x2be427a88350eba)) (q (w 0x176c591817b0436 0x1f6c57d86190eee 0xa2437e808b0922 0x5d411185530e22) (w 0x2840a0817102ee 0x88e0a087110512 0x8b60a0849f0e21 0x17241a7850f08a5))))) (q (q (q (q (w 0x167c315842111f6 0x28cc257875d0fe2 0x1fa442381a9099e 0x2bec30d861d0d8e) (w 0x8b410b82670fb6 0xa2411185670452 0x121c37e81410e22 0x5c436284930922)) (q (w 0x22c213817502ee 0x15412c81628283 0x4742218681025e 0x3c40a18727088e) (w 0x8a414489690afe 0x184c2b387110532 0x13640a084950b22 0x22c0bb81750eba))) (q (q (w 0x18142098ae0823b 0x1dfc39186c50dee 0x133a111c4af0c32 0x47438882290226) (w 0x88c2c485910ace 0x5d42a98493092a 0x44e37e817102ee 0x44c3ad87db0df9)) (q (w 0xe2423e41138922 0x1984257841d04e6 0x1f6c57d83ad08b2 0x18744238113032e) (w 0x5d40bb81710922 0x44e04581410286 0x1074068834d04c5 0x24a443383c90452)))) (q (q (q (w 0xb3424a81710b22 0x8a42bf411d8742 0xf241fe8567026a 0x3b4208841d0aa6) (w 0x2943fc802f019a 0x47438881190512 0xb3416582c70cc2 0x44c0a081430e4e)) (q (w 0x16e437e817702e2 0x11041d086190bf2 0x22c22185bb06b6 0x4ba017c69f02ea) (w 0x19841d6811d0532 0x5dc0ba81410286 0x47402a802e823b 0x44c04584410886))) (q (q (w 0xbe30c85f90dfa 0x6ac29c85270811 0x183400b82290362 0x1c443fc82890afe) (w 0x1254163810b020a 0x1b1424382cd0596 0xeb407887270e46 0x44c13381410116)) (q (w 0x5c08483ac802f 0x5e0a0808b005e 0x5a017c3ad0281 0x5e045802f08b2) (w 0x41405a88450231 0x50c330894b0bfa 0xbc22c81770282 0x5e00b808b0dfa)))))) (q (q (q (q (q (w 0xa0c14c80670b21 0x51c57c805f025e 0x4244b8875d1466 0x5c40a08143092a) (w 0xbc22c817702ea 0x5e37e80170116 0x137a017c0d50a91 0x11643fd408b81aa)) (q (w 0xfbc1e641058fee 0x189a089c36b0302 0xe141c48399110e 0x16e41fe840105a2) (w 0x3041d086990c32 0xcec3cd86a28233 0x172c20387b7070e 0x46420280ab0c3e))) (q (q (w 0x85c1b88266823b 0x172c203811d0422 0x2ac08c84050c3e 0x207408088cc8233) (w 0x205a08ec63b0c62 0x45a0a0c11901a2 0xd04223813107be 0xe8415c84370862)) (q (w 0x9e432e87bd002e 0xe9c3bb41318506 0x95c1c280550262 0x1641058211041e) (w 0xae44fe833900b6 0x99c05584050c3e 0xe1c18d80d10282 0x205a098c7d10232)))) (q (q (q (w 0x21c412c82670732 0x2ac06c802b10ca 0x520a0c1310232 0x27f4133806d0fa2) (w 0x2ac15c8141019a 0x1f4440e41418232 0x5c613386b10a86 0x220c09586010eed)) (q (w 0xe3c003406980d2 0x28f41088069152a 0xac59c8171041a 0x182c08c80c101b2) (w 0xf1c1ef82c91476 0x4c40a080ab079a 0x278c2174069802e 0x5041e68069019a))) (q (q (w 0x1a609880ab0572 0x12206cc7d1074d 0x15f41bf83cd087a 0x5ac1ed80150732) (w 0x51c06c80cd13c6 0x2ac15c80690286 0x4aa024c1310232 0xe1c034c05500b2)) (q (w 0xf341ef8143009a 0x3663e48a3b078e 0xf341078257085d 0x12402d80ab0262) (w 0x5c60a780688283 0x1d5438688510cf9 0x15443f48819086e 0x4720bac80b0682))))) (q (q (q (q (w 0x5d4034814d00da 0xc6c19d814104ce 0x218c06c83a10182 0xf1c1ef8a3b0232) (w 0x2ac09880490226 0x12602487c9070e 0x242206cc14d10ad 0x130402741138732)) (q (w 0x101c16880c10742 0xe6446140498092 0xf7c23d80ee8233 0xae44328593022e) (w 0x2ac06f802301b6 0x1e9206dc0170092 0xe1206fc6a1111e 0x101c15c89d10eea))) (q (q (w 0x89a077c01701b6 0x2ae07782b90156 0x12405580cf0ca1 0x46434740ab81b6) (w 0x36c203838504ce 0xdbc4b540ef8092 0xe1402d8117076a 0x2ac00180ef070e)) (q (w 0xae402480db080e 0x10e451d4049802e 0x36e02482de8157 0x45a077c017059d) (w 0x5c44f4117802e 0x47600b87968233 0x2372098c0170f39 0x5c0064141802e)))) (q (q (q (w 0x1e00b8006801b 0x8120a6c01706b9 0x5c3f74175802e 0x65e00b820682ef) (w 0x173a0d5c0170d6d 0x5c56641b1802e 0x81e00b8890840b 0x1f02111c0171545)) (q (w 0x5c0bc422d802e 0x93600b824c82f3 0x1aa127c0171081 0x5c0cd406b802e) (w 0x94e00b8aa88337 0x19ca13cc0170ee1 0x5c1f342c7802e 0xb3600b83ba8597))) (q (q (w 0xbf2167c01708b5 0x5c13442df802e 0x18600b806084d3 0x38a0cec0170339) (w 0x5c04140e3802e 0xe600b80388107 0x4ca009c0170025 0x2e40944017802e)) (q (w 0x2744b383b08267 0xb5c41184c107a2 0xbf6235804500f2 0x1322180c88f0551) (w 0xacc15782670366 0x1aa40248b6a8367 0xcbe03d8692862f 0xabe15882af131d))))))) (q (q (q (q (q (q (w 0xd1e15882b3079d 0x1ac42e282af0d25 0x18642ed8616855f 0xace39482b3055a) (w 0x8a407882890afd 0x12a417084410e0a 0xcc44d6434d8de2 0x12ac4be84b901de)) (q (w 0x184c15585850326 0xee42ec82ab8de2 0x78c266434d869a 0xaac33a833d0e0a) (w 0x1bc41a6844708aa 0x1c14197818083c7 0x1cb436d86f10366 0xacc3788a0103c6))) (q (q (w 0x1304060865e8367 0x78e37882b1055a 0x1952155c65f0de1 0x78c38d82ab01a2) (w 0xabc38241e38de2 0x6ce0d9871f03c6 0x4c20f1c98d1745 0x4c61768317082e)) (q (w 0x8920d9c3470365 0x1e8c16282ab878e 0xc2558789023a 0x7dc48642ad800a) (w 0x2e9c25d829d0586 0x65425584a5033e 0x2d8c19f41f7855a 0xb1411242ad833e)))) (q (q (q (w 0xb1408e42af823a 0x95c2f884088563 0xabc15883c7081a 0x12ac2678359058e) (w 0xbac005800f03ee 0xabe25584a5033e 0xb0c16a82ad1359 0x67c3c484bb0f46)) (q (w 0x12ac0fb818f094a 0x2c15541f7855e 0x3bc17182e7067e 0x7dc15a835909aa) (w 0x57c19d82f48557 0x5b454284bb005a 0xed4016c2b509ca 0xd6426a84cf077a))) (q (q (w 0xab615582c503ee 0x12ec12b81a50b49 0xb40b6840b150a 0xb1c26a84cf09ca) (w 0xb140fb82b506b2 0x69615682ab0a02 0x2b24105816d14fd 0x133c0d2824109ca)) (q (w 0xaac28082c506b2 0xb8c19680ee834b 0xf0c0b5420b856a 0x1774541857d05e6) (w 0x82c06e82c3044a 0x133402d81f7056a 0x5c4e7420b834a 0x8ec54081cf040a))))) (q (q (q (q (w 0xbc425b82270482 0xb14164850101ba 0xad4266805b0416 0x237a00bc1a503ee) (w 0x73e0d280170996 0x82e0b782350fc1 0x82c2b8818b0489 0x5bc543420b894e)) (q (w 0x82e105830b0976 0x15f412e816f14fd 0x5845d381cd0416 0x2a0c20382f30786) (w 0x132c0fb82b5044a 0x82e0e781a5002e 0x69400b84cb01d5 0x3ac13c820a81d7))) (q (q (w 0x69400b84cb039e 0x188a00bc1f7056a 0x3ae2c581070206 0x11020d2c45908f9) (w 0x11f20e7c3b30582 0x20aa0fbc3b302ea 0x82e35d85cb13fa 0x254211ac0bd08c1)) (q (w 0x8ee40780ef058e 0xc17986350239 0x8ec1da840a848b 0xa3211dc80f058e) (w 0x203c2d581b10aaa 0x91411d8359002e 0x114359885a8477 0x104c18e8431086e)))) (q (q (q (w 0x1160d983a9082a 0x55c0ae8b450d95 0x10740a780e882bb 0x15143c54279816a) (w 0xab618d814c8557 0x1ac04780830119 0x32c13c42af8732 0x95612a840a84f3)) (q (w 0x181a158c0cb0815 0x6cc29d42b38366 0xb260d9853c858f 0x1afa173c1b30b29) (w 0x6cc2cd42eb8366 0xbce0d9853285db 0x171a17ac1b30a6d 0x6cc3f5430b8366))) (q (q (w 0xcb60d986ea863b 0x2b820dcc1b30371 0x6cc3a3432f8366 0xcfe0d983728677) (w 0x21721a3c1b310f5 0x6cc3ec434d8366 0xd6e0d9838a869f 0x77a000c1b30001)) (q (w 0x6cc1ca41df8366 0xdbe0d9838086bb 0xbf2072c1b301c9 0x3ac32341b38366) (w 0xbf606a826281d7 0x97a0b9c17303dd 0x7be14e816f0492 0x53619c800f0299)))))) (q (q (q (q (q (w 0x180405086451131 0xe64035808c8143 0x2840a1812508de 0x1a8a028c00f00a2) (w 0x3cc306406b80ce 0x146028814c8143 0x14602881090299 0x146028810f0299)) (q (w 0x5361ec83df01d1 0x926028813d16ed 0x97212fc81b11f9 0xa7611f858b08d2) (w 0xce63bb82910a71 0x1a621b8c07b0cb1 0x10ac36343738b82 0x33410781a90ca6))) (q (q (w 0xdee0c687af0a92 0x1f8a1bfc1530595 0xe061bd8267009a 0x2e9c113824104b9) (w 0x14240f642418b3a 0x15b20f6c7831162 0x7742974385808e 0xcdc124428b8516)) (q (w 0xa601482268717 0xe3615e82b50239 0x7521c7c22909d1 0xad437988e5135a) (w 0xb920eac161056e 0x239413382b700f6 0xade0b085cb056a 0x94a172c44711e5)))) (q (q (q (w 0x2ccc25581bf033e 0x12ea0cac2b5032a 0xaf40ca8b3302de 0x5be0b081d5056e) (w 0x203c2eb841d01ad 0x99c456883081af 0x22b438c419582c2 0x40445b419f82c2)) (q (w 0x2eb439781c90fda 0x5840d4861d0bca 0x5bc2e6819f032a 0x236426041d58d86) (w 0xb5c41183510606 0x179c3ee894709fe 0x1c1c0f382a501ae 0x5540d4813f0202))) (q (q (w 0x17340ca81610b62 0x67c03a807902de 0x9c411482e081af 0x35c37981e70fda) (w 0x1b0c0b082b90352 0x35e0b0869503aa 0x1dba0b7c8b70fd9 0xae409b816f0496)) (q (w 0x254179416f8b96 0x111c08f88ff08d6 0x15342c3860901e2 0x144452387fb0526) (w 0x55412585d10d62 0x5bc15282b90b62 0x1e403a81a9032a 0x67c1b580d70b96))))) (q (q (q (q (w 0x149443e409582c2 0x1fb40d4816101ae 0x41443e4095812a 0x31e17a80c681af) (w 0x4e2082c1a304cd 0x159208fc787089a 0x33c01b41558676 0x17ac2374037883e)) (q (w 0x5be0048459040e 0xe9c0048b350231 0x1941288460832b 0x11f420e8020833f) (w 0x8b2010c16f0286 0x240a1847d0bd6 0x11f40f8822c82df 0x240a1816f074e))) (q (q (w 0x21540fe82de82df 0x17cc17480330632 0xe9c23e845f045a 0x8400480050286) (w 0x8b409380368067 0x5bc019800908fa 0x33c1b640338286 0x50c019846f024a)) (q (w 0xca01bc41d0067 0xdc2378143032a 0xd141af8368824f 0x1c0cf8b390f5e) (w 0x1f5404681730442 0x19442a81270062 0x105c20d81190446 0xcc01b846f074e)))) (q (q (q (w 0x2400181430042 0x9c35383a6800f 0x22740ba40218046 0x2401380230042) (w 0x33c0764007800e 0x3d40038143083a 0x35c113819a800f 0x3d420e847d0736)) (q (w 0x50c2e58147002a 0x1b22004c459000e 0xa6425280d115e2 0xc44183830f0846) (w 0x5d405c839f025e 0xecc0b8835500aa 0x107423e85a30886 0x50c0078109000e))) (q (q (w 0x24028845912e2 0x2f41ef85a28043 0x841d3805f0256 0x1164004810912e2) (w 0x7dc21f40098286 0x1ac3c3833d088e 0x50c0078139028a 0x11bc20e8125009a)) (q (w 0x841ed85ca8043 0x2600380090c02 0xf04237841d0561 0x8c22c894c8047) (w 0x102004c0090782 0x8e044808d0342 0x2d5c07887c31609 0x103417b882d04ce)))))))) (q (q (q (q (q (q (q (w 0x454141800701a2 0x2422f81430176 0x7d402b84d1010a 0x117c05d806101b2) (w 0x2c1ce80090286 0x3d41cd811902ea 0x2fc0424027801e 0x34c5cb4027804e)) (q (w 0x1c1f681750232 0x10742eb40318736 0x9c04280310cae 0x172c0a38014804f) (w 0x34418784e0802b 0x9c1d3841d010a 0x190a013c0070286 0x183437181a909a2))) (q (q (w 0x18c43208101095e 0xc5c0d38389028e 0x1a41c981f5083a 0xe5c11681150506) (w 0x3c08b80bb0286 0x49413c8007002a 0x240138399074e 0x107418b838901be)) (q (w 0x9e0138399074e 0x8b4018c0db1111 0x107423e871d0067 0x50c1f683a7024a) (w 0x7941168334806f 0x9c0a1847d0062 0x1f0a020c027076e 0x107402040618512)))) (q (q (q (w 0x464019847c8083 0x10432b846f038a 0xce0138143006e 0x106c08c80650045) (w 0x234c59084a2806f 0x17c43480e08083 0xe4044808f0332 0x1bc55640398082)) (q (w 0x1045d3882a8083 0xe42de868f002a 0x201c009861501a2 0x297c261861b061a) (w 0x934160871d0586 0xfb420e847d088e 0x9c00480070286 0x11f2009c0f50066))) (q (q (w 0x3d4009803d083a 0x9c00481430066 0x9a419a81e48027 0x50c23e803d0a06) (w 0x1c7418b80270012 0x1074004c01307da 0xe9c01b80088027 0x9c009865708de)) (q (w 0x4a2004c0070286 0x20a009c0b9052a 0x50c498841d0bae 0x175c0b54027883a) (w 0x50c14a80270146 0x9e20e8009000e 0x952019c76f0d29 0x9c019816b0196))))) (q (q (q (q (w 0x9e20e80070286 0x39c059803b0459 0x2bc05880a508fa 0x32c421840b02ea) (w 0xfb438e80090286 0x6dc5744033883a 0x58c113857d04f6 0x1c740198169012a)) (q (w 0x1074004800707da 0xcc0b34027804e 0x1c1f680270e3a 0x9e400a4027883a) (w 0x3d40038027024a 0x11f405d8174802b 0x8b2013c00f01b2 0x17c0138475167a))) (q (q (w 0x3c0048143020e 0x12d2013c41d002a 0x4ac02988c50f4a 0xe6408b83a70176) (w 0x50c116847d0712 0x5140fc4033801e 0x11bc09281390226 0xc5c0188033009a)) (q (w 0x8d41d34031802a 0x105c239811908de 0x3c0a18031083a 0xe640924031802a) (w 0x240188107114e 0x135c06e4031802a 0xc1c4b680848067 0x2d0a01bc3a7083a)))) (q (q (q (w 0xa5c006808501a2 0x3bc1b08013025e 0x50c23a8329006e 0x240838031001e) (w 0x261d3841d002a 0x9a430a80d10109 0x240d2847d007a 0x1c0a183a7083a)) (q (w 0x54018800b001e 0x1c01380f4800f 0x8408f846c800f 0x1c02681390526) (w 0x158c16e4007802a 0x3ec235400985d6 0x6c00e829a8017 0x3e0df8266801b))) (q (q (w 0x99a009c87704cd 0x1b6413340158322 0x9e14488608043 0x1a6a018c7a104cd) (w 0x1a643508697106e 0xe652d8266806f 0x1c3201dc573170d 0x10634d863b03ae)) (q (w 0x1a6c35183a90665 0x11f2029c6991072 0x1304208813505ca 0x1ac4481814308ca) (w 0x9433840658752 0x174a044c5a90107 0x1df424281ed0566 0x23e06089f6811b)))))) (q (q (q (q (q (w 0x7a410a409588d6 0x23c3bc85510fd2 0x99a047c7d704ce 0xc9c28f40a3812a) (w 0x28e03d80a2814b 0x1ec058c03b04cd 0x23c05cc7090167 0xa2401f811e8177)) (q (w 0x1c3205dc0bb0dde 0x2f6298858f004e 0x2c8a05dc0bb0df2 0x99c0c7881509f2) (w 0x180205fc63100da 0x194c065c153055e 0x14c42c78861017e 0x9a067c0bb0e0e))) (q (q (w 0x33c013c5310b1e 0x222069c6ef019f 0x34c098804f0752 0x33c37c80cf0176) (w 0x14ac1ac80328113 0x144430686090352 0xb1c16c84648067 0xfd424085d30566)) (q (w 0xb4c1eb83e10646 0x1ac448185c50a16 0xea438786af0e12 0x7420980088177) (w 0x1ec260816505fe 0x1ac42e284370696 0x4ec004c8f30752 0x6d400ec03b04ce)))) (q (q (q (w 0x2ec080861b10be 0x125c0448007009e 0x2ec05987368177 0x7205dc089010a) (w 0x76003804f092e 0x1c1c31882af0ca5 0x34e1b28143019f 0x186c42f81b50039)) (q (w 0x2ec0698101000e 0x2240428089028e 0x69c157865c803b 0x2ec00e872108da) (w 0x15ea00ec0890286 0x99a044c22f058e 0x167c19c40bb9402 0x235424185d50ac2))) (q (q (w 0x4043878715063e 0x5c24b80a307e6 0x28c04787088147 0x23e00e861b0bc6) (w 0x136410682110575 0x1d54386818f0512 0x23c39b882b002e 0x120c2a3408f803a)) (q (w 0xc7c28f82c90baa 0x1d41f980790e02 0x1be2051c61b0bc6 0x28c37a40d3811e) (w 0x125c00b808f01a6 0xe24244408f803a 0xa8454d84d9111a 0x1c3c0fd809501fe))))) (q (q (q (q (w 0x218428885e90e2a 0x18c2051c5310b1e 0x99c03686530196 0x14c42c788610146) (w 0x7404780170e0e 0x228c36781548147 0x123427740cb82b6 0x30c06580d38916)) (q (w 0xa142f48131009e 0x1f8c10b85110222 0x28c080809504ce 0x2f4047801d002e) (w 0x2f600e80168147 0xd32065c0a30ddd 0x19c408882870186 0x1bec35580250e02))) (q (q (w 0x32c098804f0202 0x1be4051808f017a 0x2804415408f8146 0x1d3430640a38e12) (w 0x4ca065c1010512 0x15c02f886310d6 0x21a441689f7033a 0x28a02bc18f041a)) (q (w 0x18452040cb8196 0x40400b80cb04ce 0x20aa030c01d0146 0x1cdc0d3801700ae) (w 0x134003814300c2 0x23c042808f003a 0x1054209834e802f 0x10cc024880480c3)))) (q (q (q (w 0x15fc28482670452 0x40414488fb0f86 0x28e0a381a70c86 0xb8c01180550685) (w 0x1f4415781c50706 0x28c1cc83b7109e 0x1340a180bd019e 0x5c0478147003a)) (q (w 0x15ba00bc08f010a 0xb1a00ec1bb058e 0x21bc1b3405580f2 0xa3412b89e3094e) (w 0x922047c23b048a 0xec01840a39376 0x2e637780318172 0x183410c80750ad9))) (q (q (w 0x3cc03d86fb093e 0x12f401f81390c02 0xc601880b90dea 0x115422e80ab0449) (w 0xb40b68a88807f 0x64c255897d150a 0x23c4d682270662 0x1764016ca010c26)) (q (w 0x35c0478613007e 0x11aa01fc031002e 0x1bbc012867101e6 0x5c018803f0152) (w 0x81c0bb89ae8063 0x269c09e81ee807f 0x64c4df87930092 0x12619b803f0492))))))) (q (q (q (q (q (q (w 0xc419b803f0145 0x16f2018c01701ae 0x89a047c0310166 0xe740ba82cd1296) (w 0x11644b8814108fa 0x2a405986588153 0x35c09c8143011e 0xc4003850d028a)) (q (w 0x23e0188085002e 0x116404783370145 0x5c01881450272 0x21406b802c811f) (w 0x51409c845912e2 0xb604780170062 0xc6416805b10d1 0x218202dc1570405))) (q (q (w 0x14442c384590c02 0x3c40188442811f 0x2c1a018c18f012a 0x23c01882670f42) (w 0x6ba047c017005a 0x2c1409b807b06ee 0x2540bd81d2812b 0x23c0038a0104ce)) (q (w 0xb34212408f805a 0x141c0a08b7905c6 0x196c49a847d0f12 0x2fa04ac4590262) (w 0xedc04a40a38f42 0x1804051839902a2 0xec13380170fc6 0x50c04a40a3811e)))) (q (q (q (w 0x256c26c8642812b 0x252054c3890732 0xd940a380a9076e 0xec13385110bd2) (w 0x23c00b802d0146 0x5dc44282068077 0x5c01d808f0b3a 0x14442c38860812b)) (q (w 0x252c3f640a38c02 0xc413387a10ca6 0x254051851300a2 0x5c01d808f005a) (w 0x2a44278ae68063 0x144450085e904ce 0x14422c85130b3a 0xec0188365028e))) (q (q (w 0x5e0168017011e 0x25c1a640318dde 0x1fc427186fb0d56 0x150c300867101e6) (w 0x9429885450d62 0x5c01687010062 0xc61828266805b 0x5e00b80850059)) (q (w 0x1852016c2870141 0xee01789e71252 0x40419f874f0a71 0xb444928834811f) (w 0x25630c85db1766 0x10c18d851f0001 0xdac0fd89d1070e 0x28e53782da8143))))) (q (q (q (q (w 0xb2054ca9d009d 0x8ac00e40ab870a 0x7fc0ec80470032 0xb427187f102b2) (w 0x14c42a286b10a86 0x2ce54784f2803b 0x17da05cc4590715 0xe8441a886702f6)) (q (w 0x3444b6840b05a2 0x13742b282b3009e 0x1814377865309b6 0x12bc20885db0bf2) (w 0x1abc38986f70c32 0x13a05ec50b0e1e 0x3d43c185650566 0x2a205fc64b0cc6))) (q (q (w 0x12c29082290566 0x1b2c3d084e70aca 0x32e0f0848d0512 0xf54114832f0151) (w 0x12bc3c1804b0eda 0x4e401280cb0f42 0x18642ed85ff003a 0xd4c24685310a8a)) (q (w 0x1444304852b0f0e 0x136424f850b0512 0x12341a981e1017e 0x1e1c2ff86090a56) (w 0xa242858511093e 0x6ca00ec017017a 0xbc13340a9827e 0xbe4021879e817b)))) (q (q (q (w 0x96405080010a6a 0x902000c36b03f6 0xb242d9402f805e 0xa3c3f64043875e) (w 0x28602883bf015a 0x1272056c25904cd 0x174c19c84850402 0x3fc03c832d05e6)) (q (w 0x12bc30c85db01f6 0x1c3c35787130e1a 0x5d402040bf897a 0x106420e814f08fa) (w 0x2fc080865d01a2 0xd042ce836b007a 0x2fe0688652807b 0x7cc38980cb812a))) (q (q (w 0x15b4155403d807a 0x127c29887a10432 0xa2408080fd0e9e 0x99a01ec4bd007a) (w 0x11ac03d80c1005e 0x36614487c4805f 0x5c00e803d005d 0x1c4c0658708805f)) (q (w 0x5c01e802f01b2 0x11c063402f803a 0x15fc30686ab012e 0x11ac00c86ef0512) (w 0xbe1f6802f1272 0xb5c20184af0119 0x17fc2f4870f0e26 0x176c35889030a22)))))) (q (q (q (q (q (w 0x12a01ec04f0c32 0x6cc03d80c50112 0x3e424f87530e9e 0xf4144810101fa) (w 0x13c00e84bd02ba 0x14c42a286190bb6 0x194a01ec017005e 0x16741bd82270bbe)) (q (w 0x554133404b9526 0x12e357870f0096 0xa443bb408981f6 0x1c34044808d8432) (w 0x53c15780408113 0x224080865d018f 0xbc1a0803d03e6 0xf600e859d002e))) (q (q (w 0x1ec133837b0481 0x12a044c46b0182 0x30c0448709011a 0xf406c804f08d6) (w 0xf600b802f003a 0x15fc30680c31751 0x127c49c86fb08d6 0x13c01e86ef0512)) (q (w 0x257a017c01d005e 0x136453489470432 0x1c4c387836b160e 0x3fc28885e90e2a) (w 0xe2425f403d8e1a 0x13b4025c21104ce 0x13642578a6914d6 0x1c54389803d03e6)))) (q (q (q (w 0x10a01ec5110bd2 0x119c28f84370892 0x642e28075063e 0x1c22021c46b0d62) (w 0x11ac0608043012a 0x1c5430d85e3007a 0x5c35787130e1a 0xf61f6801d005e)) (q (w 0x3a407680e30081 0x1c841a0841d029e 0x1f14080865d01a2 0xd6a01ec03d0512) (w 0xe8c03c80418592 0x3fc357870f09fe 0xa7c318404381f6 0x29a410c821b12be))) (q (q (w 0x10c0f984d914d6 0x1c3438785e901fe 0xe8c02040438a22 0x1abc38784ff00ea) (w 0x99c10d80008083 0x1c2426c8a6b14d2 0x11ac06180c50082 0x1c4c38687150086)) (q (w 0x14442f4804f0d5e 0x31410c808e8003 0x1b043a9849f0366 0x31c0f940418202) (w 0x404390865d0082 0x414487c50682 0xf4027861b0bc6 0x6017801d002e))))) (q (q (q (q (w 0x24e40e0403d8dde 0x40178701007a 0xbe05f81b08003 0xe0201ec4270151) (w 0xf1422c87ed0c02 0x14419b887f0886 0x194c1bf86308083 0x1fb412c826700da)) (q (w 0x1c2402880410c26 0x3c4017804f007a 0x1c4c357801d0002 0x2c1405e402f802e) (w 0x230420780a105ee 0x45a01ec3bf0362 0xcdc4d38535059e 0xf42ce80890e12))) (q (q (w 0xce2020c46b0182 0x1cc19d82f30426 0xd6c25f87088087 0x143c108859f0712) (w 0x12bc3028a690dc6 0x1c54021826709b2 0xf402780c30082 0xbc23580c10032)) (q (w 0x144430d85e90bc6 0x1abc3878001003a 0x3d2017c0170e26 0xf607881b101a2) (w 0x106247848d0a55 0x14ac29683530615 0xff417f84130a3a 0x12b411283a10982)))) (q (q (q (w 0x1043588903084e 0x13c09f85110c12 0x7407880f3007a 0x601782890002) (w 0x25c0ec804102b5 0x11ac2bf860d0c12 0x4144849f0a22 0x1bbc000c01d005e)) (q (w 0xbc0798082805f 0x25c5d440018002 0x42bf860d08d6 0x127c28886090082) (w 0x600e802f0512 0xf94386828901c9 0x1fd420a84130f0a 0x514027813503e6))) (q (q (w 0x1ac448185110c12 0x1c30c85f9036a 0xa242858032803b 0x1d4c417886d0ec6) (w 0x1ac42e2804f0e26 0x5c000801d000e 0xce20981de805f 0x142c01ec6f7082a)) (q (w 0x13c0ae802f0107 0x176c28886090bd2 0x1c30c85f9036a 0x1812017c0170002) (w 0x142c22484af065e 0x1cdc39e86b911e6 0x17fc027801d005e 0x5c00080070a22))))))))) (q (q (q (q (q (q (q (q (w 0x9cc26d8060803b 0xa24285852b0dee 0x18609b8000805f 0xe6447c89a100c9) (w 0x1c02780f70ea6 0xe2425782728113 0x13c47c831b0706 0x171428885e9000e)) (q (w 0x12bc017408d8d62 0x184044808d0e1a 0x17e40da801d06d6 0x18642f486090b8a) (w 0x1c02785110d62 0x760008147002e 0x1d4411841511b1 0x13c21b813b00f2))) (q (q (w 0x10542da402f800e 0xbc21488b10982 0x240c191844b0892 0x13c16b86b10b8a) (w 0x6c41a402f800e 0x6e20a83f111b2 0x1e0c29182a714d1 0xa9c29184ee8113)) (q (w 0xd7420a84b30a42 0x8a42db844b0892 0x18242a28289042a 0x144429885e90bfe) (w 0x1d6436587530f0a 0x5c003804f0e26 0x208a046c001003a 0x23e003804f0276)))) (q (q (q (w 0x256144838f0429 0x1df4190801b011d 0x14442f48007009e 0x18642ed84af0eda) (w 0x1ac42e284350292 0x6c04a87088037 0x18429885450c36 0x6e000801d011a)) (q (w 0x1c2420a828906b9 0x112c224802f0112 0x17fc2f4804f0036 0x1db403085110c12) (w 0x18642ed808d095e 0x10200dc001000e 0x6c017c48d123a 0x23428886090bd2))) (q (q (w 0x854145815a8037 0x18240a483ab019e 0x23e29885450a22 0x22420a834f04e5) (w 0x50c047844b0892 0x17fc2f48147009e 0x12bc1b580070a22 0x134030801b005e)) (q (w 0x18242f4808d003a 0x22200dc0010a22 0x1df41a3830b07aa 0x14442ff85e90692) (w 0xabc39b402f895e 0x1d3c0d3865d005e 0x6c38687210d82 0x7402681450286))))) (q (q (q (q (w 0x20a200dc08d0002 0x1e42008075082a 0xd4c09d82d71046 0x48a00ec7870a56) (w 0x100403a809f0592 0x1d8a03cc90300f2 0x19c30684d70f5a 0x182438982890a56)) (q (w 0x18428580170a22 0xce01986f680c3 0x18242f4870f0692 0x18642ed815d0a22) (w 0x72046c007009e 0x57404682890082 0x240c2888609009e 0x1c30c85db0d62))) (q (q (w 0x18428580170002 0x1054209831c803b 0x1ae425786f70c0a 0x13c2858061003a) (w 0x69200ec001000e 0xee41fe81750822 0x3c409a84410742 0x1164003804f0286)) (q (w 0x22340ee856c8083 0x1d41ba84c50bf6 0x1ac42f4807b00f2 0x144430485310a8a) (w 0xa2430681a90afe 0x30412e86fe80c3 0x1042bf822900c2 0x1b2c07b873d0512)))) (q (q (q (w 0x109c02787130eb2 0x5c00386b11206 0x35c00081450272 0x10fa020c01b003a) (w 0x10441d081a50f9a 0x4ec22c83ff0802 0x1c027814305ae 0x18635889030b5a)) (q (w 0x96c12e89710051 0x131453486f51692 0x15fc30682290352 0x4dc03087090512) (w 0x7428980d70082 0x4e422c85110bd2 0x7600d8001028a 0xe64089893f0281))) (q (q (w 0x116407b872b0cc6 0x9ca014c1450272 0x126c25781a50712 0x10628885e90286) (w 0x199414480891101 0x269c20881410ca6 0x15a40208399034a 0x4e400e802901ae)) (q (w 0x14442f485ff0c12 0x5140a380170286 0x5e2000c01b0002 0x2b0200bc1c3152a) (w 0x1b94155401b8326 0x1e84108821904ce 0x131a00ec289093e 0x60c1334029855a)))))) (q (q (q (q (q (w 0x1860e482668083 0x99a03cc18d04cd 0x71c1334089841e 0x23e0c38266811b) (w 0x99a04ac21f04cd 0x20fc133409f843a 0x2a643c82668143 0x99a05ec1fb0da9)) (q (w 0x27f413340bf92d6 0x3162a082668187 0x99a063c18504cd 0x26cc13340cb93a6) (w 0x35e0cb8266819f 0x99a06cca5504cd 0x212413340db8bc2 0x37e310826681bb))) (q (q (w 0x1ad2070caff04cd 0x7ec36840e383f6 0x39e294826681cb 0x18ca074ca6504cd) (w 0x238c13340f383f6 0x3ee0bc826681f3 0x99a07ec84d04cd 0x115c13340ff94ae)) (q (w 0x42613a82668203 0x99a031c06304cd 0x2c4413341118656 0x45615282668227) (w 0x99a08cc3f704cd 0x5c133412386f6 0xee01d8266802f 0x13a02bc05704cd)))) (q (q (q (w 0xfc1244127800e 0x4a61e282e0807f 0xd6a095c2890601 0x4348412f87a6) (w 0x16e0ac805a8263 0x2082099c447068d 0x76405541359592 0x12f4143802d0eee)) (q (w 0x9433886fb0dde 0x232c324402d8d1e 0x37409580c3002e 0x14c42c786950246) (w 0x5e01680010d22 0x1e0c224841503bd 0x1a6c1d484310a16 0x1a24093831b066e))) (q (q (w 0x18242ff85e90d3a 0x171400086a10a22 0x36c18a402d8d62 0x4941d3854b016a) (w 0x42e5802d1446 0x48c0038a930286 0x1922016c017010a 0xb400085cb0bbe)) (q (w 0x1c0428a930246 0x43474017802e 0x1b8c2f1804a805b 0x186c257849f14c2) (w 0x434886a30d42 0x1914410404b802e 0x12bc447837c8157 0xbec099847c816b))))) (q (q (q (q (w 0xe643e882f91442 0x1a7428885e9016a 0x4c400086a10d12 0x50c0038085015a) (w 0xb200bc0170096 0x1a4200bc0170176 0x5c025c0010f42 0x3b40718260815b)) (q (w 0xc9432481410a96 0x1e9426b83891216 0x1a54350821714d2 0x14442f481430002) (w 0x30e0168017015a 0xdf206dcb7d0405 0x17a43508217095e 0x400b80c30a22))) (q (q (w 0x376224832e8187 0x142c144852b0f0e 0x17fc30480490d36 0x1a5434486910a22) (w 0x1a3405681270d1e 0x23ea024c0010186 0x85c1be82890a36 0x1a8c28885e90d22)) (q (w 0x5e00080170092 0x1261eb870b0671 0x127a056c1eb0239 0x172c30788330402) (w 0x4348812301c2 0x5c016861d0f1e 0x1a8c492825e8187 0x435084af0186)))) (q (q (q (w 0x8ac42940e1805a 0xdc00f82d7008a 0xec1b9804f1066 0x1a7434480e10d36) (w 0x1f7c30d885f1032 0x1ac4481861d0f1e 0x1a443508697005a 0x13a00fc001002e)) (q (w 0x30c351826b158a 0x1e3c00086a10d2e 0x7c00b802d0c3a 0xdc5628372806f) (w 0x1ac4481801f0182 0x7e0168001002e 0x14c434e801d0d21 0x76025801f0002))) (q (q (w 0x434780270d21 0x11241b7401d803a 0xd1c4238807054e 0x187430d83490512) (w 0x1a44026811b005e 0x5c34b869d0d12 0xca00fc0010d42 0xd242f486090a16)) (q (w 0x1a2400e81270a22 0x1a8400b86970d3a 0x7e00e801f0002 0x7c34680b10109) (w 0x156a013c01d0002 0x17ec227814b09ba 0x85c144834706de 0xd242f48609004e))))))) (q (q (q (q (q (q (w 0x1a24348801d0a22 0x5c00086970d3a 0x15c026402d80fe 0x1c04281430162) (w 0xa242fd401d803a 0x201c00e821714c2 0xb430e861b108e 0x7600f80010d22)) (q (w 0x5c00e8a27004d 0x7c3ca86a2803f 0x1a5c00e888f0c4e 0x982000c001002e) (w 0x19aa00bc0cd00f2 0x200ec4451252 0xcdc01c401f84ca 0x44c00040278002))) (q (q (w 0x860108000805b 0xa040628247148d 0xa2017c0010fa6 0xa630e85e509b2) (w 0x2019c447156d 0x8e40004037846e 0xee14a80008073 0x2022c1cd0001)) (q (w 0x118c000404b80c2 0x186087800080af 0x203fc10d0001 0x9dc00040b18216) (w 0x38608380008187 0x2071c1030001 0x9fc00040ed84f6 0x41e13e80008207)))) (q (q (q (w 0x2085c2810001 0x3c000410d847e 0x2360468000801f 0x2087c23d0001) (w 0x21140004113852e 0x28605080008247 0x2095c4a90001 0x2f400041319012)) (q (w 0x4ce4c68000817b 0x209eca110001 0x7c0dc40c5818a 0x32e0658000827f) (w 0x200fc01f14d9 0x6ac00040138026 0x51e33680008283 0x20a4ca450001))) (q (q (w 0x2d64000414b8b32 0x55e2c5800082ab 0x206fc0df0001 0x286400041598bea) (w 0x396072800082b7 0x2079c0f30001 0x191c000415d956a 0x3e607c800082c7)) (q (w 0x207ec0fd0001 0x93c000407d80fa 0x5a6327800082cb 0x20b6c1810001) (w 0x79c00041098212 0x5c6333800082df 0x2031c0630001 0x44400041738cde))))) (q (q (q (q (w 0x5d616a80008223 0x2015c02b0001 0x1f4c00041778486 0x45608a800082f3) (w 0x208cc1190001 0x2e1400041818496 0x3ae07580008307 0x20c2c1e30001)) (q (w 0x2a407d4001853a 0x26431f84fc8153 0x4c05440fb812e 0x15c094401382f2) (w 0x25406c40578232 0x4a65da802a8153 0x13da0bcc0790111 0x4220c3c63f0a16))) (q (q (w 0x3b408582830c8a 0x6361ee88248213 0x40a0c7c3790dfd 0x5cc40041918506) (w 0xbbc08c41958232 0x21bc065417382e6 0x65e3a187368197 0x2020ccc3a90196)) (q (w 0x4a440040819692 0x384071816a8337 0xec089820482d7 0xa4380416582ca) (w 0x2fc01380298352 0x140148170817f 0x291a014c027017e 0x2fe02581190782)))) (q (q (q (w 0x18641d085f9030d 0xa4062804b148e 0x314010802e818b 0x272407740298052) (w 0x15c2b4802f822e 0x31625680510026 0x15a077c4ad04d9 0x15e0148013011a)) (q (w 0x41c0b8c97f0811 0x25220c3c029095a 0xc6c22184470a32 0x23dc26c84c709de) (w 0x182448185e50e02 0x1444358861d0bd2 0xe410280d90422 0x6a452383a1030e))) (q (q (w 0x8402b8003001e 0xa406280ef009e 0xde435140038026 0x19c38040298d42) (w 0x8408382830073 0x1d4c1bc875480af 0x3660c78700818b 0x4c01081878352)) (q (w 0x51e0a382308043 0x12c04680210329 0xa4c15440218006 0x8440c7c0250ce2) (w 0x234010818d032b 0x12c00185110b0e 0x6a40a386f88043 0x84046804b068a)))))) (q (q (q (q (q (w 0x29844a340038006 0x8635186970d36 0x1c0433889590de9 0x4a0a3c6f9004a) (w 0x12c0c340038006 0x4fc0ed8038830f 0x3ec00c80d9008e 0x18642fc80f108d6)) (q (w 0x1a3c0018187026a 0x1ac42e281468033 0x9459b8800808f 0x140401740258222) (w 0x30c03f85690232 0x5ca017c0030032 0x3c423580250182 0xc00c802f0d1e))) (q (q (w 0x163c0c74019805a 0x9641082110a62 0x54c04340198032 0x1a3c0ca89210ca2) (w 0x464298858f005f 0x1840588019001e 0xe012800300fe 0x11a012c17101d9)) (q (w 0x1a3c01680190006 0x66058804c8007 0x4e4092814500c5 0x18c05a40878162) (w 0x21400140638d42 0x1a8402986968007 0xf94169876280a7 0x2bb205ac0c50102)))) (q (q (q (w 0x4457d8ae904de 0x23e418f85be8023 0x18410540fb91e6 0x72c220411180fe) (w 0x46406f82831252 0x4a402881830216 0x4d6001836b02da 0x284020818304b5)) (q (w 0x44c3bb821101ae 0x37c09482830076 0x200206bc0030252 0x200209fc129011a) (w 0x42c0ad81190466 0x1ddc10880a10306 0xb409480df0506 0x35e06b8003026a))) (q (q (w 0x4fa06fca9d01e9 0x4d406b8013000e 0x244206bc003005a 0x33c1d082290a16) (w 0x3bc04680bf148e 0x5944bc40bf8006 0x98417b8041061a 0x5c068841d0d4e)) (q (w 0x73c05f810301ea 0x24a408c40418006 0xb40468a470006 0x19340ab40bf81ae) (w 0xc04680bf000a 0x4c01680d70082 0xc06a80f8800b 0x1040aa81188083))))) (q (q (q (q (w 0x1592020c003011a 0x1d43bb821900aa 0x20430e85e507e6 0x15614181a9018a) (w 0x240c093813b0169 0x6a402a80758d62 0x5d430c85f9036a 0x46403c825a80ab)) (q (w 0xc08380550126 0x24e0de863880ab 0x1040ba805500a5 0xb400180d7000a) (w 0x60c054809280ab 0x1bc02a82290282 0x14c04086190bf2 0x3c046804102ea))) (q (q (w 0xc01680d70352 0x34430a4055800a 0x37c08780f5002e 0x27c0a0401782c6) (w 0x1e40c14081812a 0x24c04080a10412 0x42c114830900de 0x18642fc801700a6)) (q (w 0x35c002805502c6 0x98a002c003005a 0x1e4043846b0182 0x30c078807f0232) (w 0xc0d48029000a 0x66c0014017805a 0x47a029c08d005a 0x98a02ac1390526)))) (q (q (q (w 0x154071811900f2 0x14c03a846b0182 0xa400b80c50082 0x1406181a901e2) (w 0x188a00bc02d0006 0xc00b81570c4a 0x42400bc005011a 0x10600280870053)) (q (w 0xe1c168883502f9 0x4a40af805901c2 0x2002029c17b0006 0x4a401480070202) (w 0x1040168003000a 0x31c01a83a680b3 0xec089801102ce 0x50c01680030242))) (q (q (w 0x3b400280e101c6 0xa403181450272 0x17a400b804100b2 0xb430e85e50a22) (w 0x40400380aa8023 0x4a4044818300a6 0x18743c78017000a 0xa60018011021e)) (q (w 0x1d2a01ac50b0875 0x65c1b180fb0122 0x18407081390c2a 0x11ac06081790306) (w 0x1ac42e2801701e2 0x14087861d0f1e 0x4411480350052 0x219a016c003005a)))))))) (q (q (q (q (q (q (w 0x1c09380870332 0x441148029005a 0x187430c878f0bf2 0x14040124005800a) (w 0x5c0018005021a 0x81404780308007 0x209404a88a8800b 0x4140bb81188023)) (q (w 0x46200bc00300ae 0x960018015802a 0xa63bb821101d1 0x4640a383c5148d) (w 0x23435885c50052 0xc083828300fa 0x5e00b80570d1e 0xec102808f0021))) (q (q (w 0xc0078107009a 0x460858057002e 0xc01280370009 0x160098011001e) (w 0x4609c82930071 0xc082811901c6 0x52009c0050096 0x56002800300fe)) (q (w 0x29c05780b70815 0x1400180e70232 0x5c4b1804e802f 0x4c35885c5002a) (w 0x4e025800501e2 0x1408286250231 0x46200ac0030026 0x3c058807f005e)))) (q (q (q (w 0x54298858f011a 0x11c010400f800a 0x5402581a9001e 0x1c071842e801f) (w 0x13400280190186 0x89a007c013001e 0x3f2009c0e301c2 0x3fc01380130312)) (q (w 0x5600780050006 0xc07f81110009 0x540658015001e 0x3fc3564015800a) (w 0xc00880e301c2 0x4600a800f000a 0xc07180e1057d 0x5e0078820802b))) (q (q (w 0x4e400b821108e1 0x3c07f8005002a 0x3fc00a40178006 0xc0028017009a) (w 0xc05d800f0022 0x160bf86e70007 0x169c19d83e10149 0x14fc2b280730a16)) (q (w 0x85c14880d30df2 0x14442f487e300b6 0x1b9c1b5861d0fe6 0x12f400280850d1e) (w 0x160d480d90006 0x1400181910fc5 0x18f40214005810a 0x63a007c06d0c52))))) (q (q (q (q (w 0xc2888587042e 0x5616887d08023 0x35447a83130035 0x5e08781830326) (w 0x196200cc07b0005 0x4cc51c401b9296 0x64c17e40258506 0x2c40c24027844e)) (q (w 0x1ec1418a390036 0x6e00880030fc6 0x1f8a00bc017004d 0x55400b807b004a) (w 0x1cda00bc0110006 0x6d403d82170092 0x18642ba85f900b6 0x6c00b804f0a62))) (q (q (w 0x5e24b84bd0006 0x252c09181330b95 0x1f8c33486490506 0x4400b821708e2) (w 0x1a9c32c40178006 0x9435d80d51226 0x14c42c78b0900f6 0x6e001801102aa)) (q (w 0x136c26e82b30ac9 0x1cd43168a6b0f06 0x16c03d873d0e72 0x14442ba85e90bfe) (w 0x5c001801b0a62 0x10440d288d28037 0x1e0c0a7838909ae 0x142c32487a514d6)))) (q (q (q (w 0x144433485e90bfe 0x6c350821708e2 0x2c9a00bc003002e 0x28e435d87e702b2) (w 0x48c0a9894b0a16 0x1f8c31b82830cb2 0x4403d873f00da 0x13ea00dc0170006)) (q (w 0x6c28885e900f6 0x219a00dc0170006 0x25dc3cd8953025e 0x252c2e581310452) (w 0x17e432482830246 0x144430c87e30c12 0x1a8c34b869d0d12 0x6c0088217002e))) (q (q (w 0xdd43d240258006 0x11fc30c85db0c2e 0x1a8c10b80250d42 0xc00b801b0d2e) (w 0x27404d8866802f 0x17e423580770086 0x264488401b8c32 0xcdc01f4025812e)) (q (w 0xa60a4825c804f 0xc028818301c9 0x6c0128042805b 0x36a00dc0770a16) (w 0x3b40d481610292 0x60c00187e30506 0x1742988575005f 0xac0bf808a8063)))))) (q (q (q (q (w 0x14401740318062 0x17c1578022805f 0x2a011c39902a2 0x3c31d856b004a) (w 0x2b9c45a81390046 0x1b40aa858f00ee 0x15d401780030c06 0xa4573400b8a62)) (q (w 0x16c00d400f8306 0x18642fc800b036a 0xc2988575005e 0x5c0948011002e) (w 0xc400b400b8022 0x1124176401b8022 0x25dc4a983e10966 0xbc34d850b06fa))) (q (q (w 0x1f8c2f486090aea 0x1a2410b85110a62 0xc00586a30d3a 0x4400d8017126a) (w 0xb403f85ca8047 0x34051402580a2 0x128410184b1035a 0x2b14130400d893a)) (q (w 0x1a241f6800d02f6 0x4c4007400d8d3a 0xac01281d10452 0x1f8c141800d0d32) (w 0x14c42ba883906d6 0x1a8430c85f90bb6 0x2c00d86a30046 0x2e00880170006)))) (q (q (q (w 0x2a004c0090e6d 0xe7408e400d810a 0x10440d2807b0b7a 0x50c26083fd05a2) (w 0x1ac448181810742 0x51409c813b024e 0x22007c0030016 0x6d403d813b026e)) (q (w 0xc00786190bf2 0x125c0058127000e 0x2c03d890e8013 0x22bc1b8400f8006) (w 0x1a40b2864d044e 0x24a41e483df025a 0x2c40c08459003a 0x2c0038143001e))) (w 0x7c003001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12617965682),(1,1589294),(2,1035934579138183283),(3,1761313),(4,1040444776640307231),(5,13020061728),(6,13020610675),(7,986401581111861279),(8,13020610592),(9,1058452575597322374),(10,13892722759),(12,13019766815),(15,20535730199),(16,1053962173396893726),(19,8671010166567828209798),(21,117661637206151),(22,70730241053711879279689862),(25,208922041212957),(29,12685058205),(30,114861530189502210162483234),(34,15771984011),(38,10469916705),(40,14698537099),(42,10469924955),(45,20267261987),(50,62868385780973069826007071),(51,7718395964),(53,128650578460702),(56,10625680396668002091036),(65,114861530184998610535112738),(66,1490977),(86,15503843526),(88,14698127515),(89,13577857607013986074672),(92,1058466322848129158),(94,128657021624367),(110,113643307179343735820050466),(113,10537361555),(117,100616723734642),(121,8634040113378720899119),(123,1035907085977788447),(134,12282388594),(137,12684992669),(138,15772180526),(139,116562259992770),(142,15503786182),(145,12282175635),(146,10470162465),(147,704545),(149,14094360690),(158,15771975834),(165,12282306674),(166,959382729845317782),(174,120960977551517),(178,986392234525261981),(180,103366375194738),(181,873797844049551494),(182,12281856078),(183,6752278526787587194994),(191,15772377295),(192,14698561693),(194,71031550085837409116962950),(218,1666451723256750181),(258,98967590625448),(275,1058452574858985606),(278,121509458231453),(311,13355960682153648021583),(351,1040438176349503622),(357,932333094064758919),(371,1787984033285242952),(407,13872474020915580665890),(410,10469253151),(420,5302198305),(427,202317320814639),(429,1837523629186359375),(439,114861530045369976971722786),(454,1892547),(467,10201727009),(501,73752592536779443454320793),(509,1540279456911474758),(510,1540279456911474710),(552,16443408499),(566,119857237147681),(572,16443146355),(608,47834259308566),(648,413),(664,432),(686,3350817),(693,79172689879056),(698,3547439),(699,3186995),(753,3416427),(764,3449203),(765,1711570175788548144),(780,420),(781,416),(790,113257550340174),(856,428),(865,981864992377716826),(955,4026925088),(963,7718273084),(991,13960339527),(1021,14765744323),(1027,3416445),(1033,129206576603275),(1048,13826023471),(1110,1695939),(1153,3514711),(1160,63779392602162),(1175,981863889644036127),(1189,127005875183751),(1332,202317388111920),(1353,1058472370632253579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x6439e862d0079 0x18242fc805b036a 0x144430c85750bd2 0x49c003800f0a62) (w 0x2600180090016 0x472007c3350015 0x2f416282bf05e2 0x11640ae833701e6)) (q (w 0x1c001800f0302 0x5e00480510016 0x2c4002802b0059 0x1c00b817f001e) (w 0x1b0a002c0090016 0xe64409865d0246 0x5e003802b125e 0x45c1d3814d07d5))) (q (q (w 0x8b406084110732 0xb8c26083fb00ca 0x240c004814305a2 0x2c09383a90d62) (w 0x12ac0c582048037 0xec23c801b027a 0x1c01581850226 0x14007800d002e)) (q (w 0x3c009800b0012 0x1c004800d0056 0xa8c03340138016 0xec096401d8eaa) (w 0x8b4228847907d2 0x240a182e30036 0x5ac23c40238016 0x74056801b0046)))) (q (q (q (w 0xac00780050026 0x3400580070012 0x5e00b801c8027 0x49c1cc801500c9) (w 0x29a406e852c802b 0x5410b80f70ad6 0x38c0c2828300da 0x17fc2f48a93044e)) (q (w 0x15d402d85110c12 0x1c01581270a62 0x192003c003002e 0xd5c05940158f7e) (w 0x6c1c480148037 0x3400b8007042e 0x14442f48009001e 0x2c09380030026))) (q (q (w 0x113c1b74005800a 0x19a428582930a5a 0x18242f482170d12 0x1e00280030a22) (w 0xb9c1ad84db09e1 0xff2004c55d0ab2 0x104c1d28911003e 0x240c2ab85770012)) (q (w 0x1c428885e90d62 0xd24003811b0a16 0x1410b869d0d2e 0x1e00581270006) (w 0xa4c236802700d5 0x49433480550596 0x1400386490286 0x2e434d40098016))))) (q (q (q (q (w 0x1e1c035832f0892 0x1a3c15185fb1296 0x1c28586490012 0x17fc2f482170d12) (w 0xc00285110c12 0x1a82003c00b024e 0x17a430480070106 0x1a2400581270a22)) (q (w 0x5b2002c0050d3a 0x1962003c0050032 0x2004c6490032 0x5b432840018506) (w 0x26002800906d6 0x610b80010eed 0x2e00280030022 0x1406480cd02dd))) (q (q (w 0x3ac022825d0012 0x1340428005021a 0x52a004c0050016 0x214008400b800a) (w 0x2c40b28168801b 0x1e003800c801f 0x600280010005 0x2c0d4800f0041)) (q (w 0xdac000804d01d6 0x24006800502da 0xe15c8001800e 0x2002c8310001) (w 0xcc33b4007871a 0x45439781810ff6 0x4aa004c0030002 0x2439086f304de)))) (q (w 0x1cbc30d85e3100e 0x1cac38c8005022a 0xe0018001000e 0x188ad0001) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h28 h31 h32 h55 h56 h59 h60 h61 h62 h79 h95 h96 h112 h113 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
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
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u7 Z1135 7),(R Z2196 u59 59),Z3860⟩,⟨(R u7 Z362 7),(R (R Z1499 u95 95) u125 125),Z2511,Z3954⟩,⟨Z634,(R u34 Z1802 34),(R (R (R Z2959 u113 113) u123 123) u125 125),(R Z4045 u27 27)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z2006 u71 71) u111 111),Z3594,(R (R Z941 u20 20) u27 27)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1230 u96 96) u120 120),(R u112 Z2262 112),Z3886⟩,⟨(R u65 Z437 65),(R u32 (R u28 Z1617 28) 32),(R (R Z2620 u55 55) u59 59),(R Z3975 u79 79)⟩,⟨Z703,Z1867,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4084⟩,⟨(R u82 Z1008 82),Z2064,Z3649,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R (R Z2325 u111 111) u125 125),Z3912⟩,⟨Z512,(R u98 Z1732 98),Z2719,Z3997⟩,⟨(R Z747 u31 31),Z1901,Z3335,Z4111⟩,⟨Z1052,Z2103,Z3737,Z1052⟩⟩,⟨⟨Z276,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u112 Z2370 112),(R Z3933 u12 12)⟩,⟨Z600,Z1777,(R (R Z2800 u120 120) u126 126),Z4023⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),Z3491,Z4148⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3801,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1178 u71 71) u119 119),(R (R Z2217 u111 111) u123 123),Z3873⟩,⟨(R Z401 u71 71),(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2551 18) 34),(R Z3961 u79 79)⟩,⟨Z653,(R u98 Z1827 98),Z2965,Z4053⟩,⟨Z951,Z2011,Z3615,Z951⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2281,Z3898⟩,⟨(R u65 Z446 65),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3982⟩,⟨Z718,Z1877,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4091⟩,⟨Z1023,Z2076,Z3680,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1286,(R u62 Z2335 62),(R (R Z3919 u12 12) u79 79)⟩,⟨Z541,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z4004⟩,⟨(R u32 Z791 32),(R u34 Z1906 34),Z3385,Z4118⟩,⟨Z1064,Z2114,Z3749,Z1064⟩⟩,⟨⟨(R Z296 u66 66),Z1455,(R u63 Z2398 63),(R Z3940 u79 79)⟩,⟨(R Z614 u92 92),Z1781,(R u56 Z2875 56),Z4028⟩,⟨(R u82 Z902 82),Z1955,Z3498,(R u82 Z902 82)⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3826,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2223,Z3877⟩,⟨Z405,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2583 82) 98),(R Z3965 u79 79)⟩,⟨(R Z665 u79 79),(R u98 Z1837 98),Z3001,Z4058⟩,⟨Z962,(R Z2033 u48 48),Z3620,Z962⟩⟩,⟨⟨Z173,Z1262,(R Z2297 u61 61),Z3902⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R u56 Z2653 56),Z3986⟩,⟨Z722,Z1886,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4097⟩,⟨Z1037,Z2089,Z3694,Z1037⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),(R u62 Z2349 62),(R (R Z3923 u12 12) u27 27)⟩,⟨Z548,Z1746,(R (R Z2750 u119 119) u125 125),Z4008⟩,⟨(R u112 Z818 112),(R u34 Z1917 34),Z3462,Z4126⟩,⟨Z1072,(R u34 Z2119 34),Z3771,Z1072⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1473 u31 31) u61 61),(R u112 Z2472 112),(R Z3944 u27 27)⟩,⟨Z618,Z1791,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z4036 u27 27)⟩,⟨(R u82 Z909 82),(R u7 Z1962 7),Z3536,(R u82 Z909 82)⟩,⟨(R u82 Z1115 82),Z2172,Z3830,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 (R u32 Z1197 32) 56),Z2253,Z3882⟩,⟨(R u1 Z421 1),(R (R Z1548 u96 96) u126 126),Z2597,(R Z3970 u79 79)⟩,⟨(R Z670 u79 79),Z1850,(R u60 Z3085 60),Z4080⟩,⟨Z967,(R u112 Z2046 112),Z3639,Z967⟩⟩,⟨⟨Z184,Z1268,Z2307,Z3907⟩,⟨Z497,(R u98 (R u65 Z1694 65) 98),(R Z2696 u120 120),Z3993⟩,⟨Z728,Z1893,Z3321,Z4106⟩,⟨Z1044,Z2096,Z3719,Z1044⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1388 u92 92) u95 95),(R u112 Z2359 112),(R Z3928 u12 12)⟩,⟨(R Z560 u79 79),Z1764,(R u62 (R u56 Z2755 56) 62),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3471,Z4141⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3786,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1494 u95 95),(R u128 (R u112 Z2480 112) 128),Z3949⟩,⟨Z630,Z1796,(R (R Z2934 u59 59) u61 61),(R Z4040 u27 27)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u7 Z1973 7),Z3559,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1126,Z2185,Z3837,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),Z2198,Z3861⟩,⟨Z392,Z1500,Z2512,Z3955⟩,⟨Z650,(R u34 Z1810 34),(R (R (R Z2960 u113 113) u123 123) u125 125),(R Z4047 u27 27)⟩,⟨Z948,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3596,Z948⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1232 u96 96) u120 120),(R u112 Z2267 112),(R Z3895 u12 12)⟩,⟨(R u65 Z440 65),(R u32 (R u28 Z1618 28) 32),Z2630,(R Z3976 u79 79)⟩,⟨Z706,Z1872,(R u62 Z3194 62),Z4088⟩,⟨(R u82 Z1009 82),Z2065,Z3661,(R u82 Z1009 82)⟩⟩,⟨⟨Z194,Z1280,(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z525,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3998⟩,⟨Z777,Z1903,Z3337,Z4114⟩,⟨Z1053,Z2106,Z3738,Z1053⟩⟩,⟨⟨Z287,(R (R Z1393 u95 95) u123 123),(R Z2380 u126 126),(R Z3934 u12 12)⟩,⟨Z606,Z1778,(R (R Z2801 u120 120) u126 126),Z4024⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),Z3493,Z4153⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3803,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3874⟩,⟨(R Z402 u71 71),(R u62 Z1509 62),(R u34 (R u18 Z2557 18) 34),(R Z3962 u79 79)⟩,⟨Z654,(R u98 Z1828 98),(R u62 (R u60 Z2966 60) 62),Z4054⟩,⟨Z952,(R u56 Z2014 56),Z3616,Z952⟩⟩,⟨⟨(R u65 Z129 65),Z1254,Z2283,Z3899⟩,⟨(R u65 Z447 65),Z1659,(R (R (R Z2646 u113 113) u119 119) u123 123),(R Z3983 u27 27)⟩,⟨Z719,Z1880,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4092⟩,⟨Z1025,Z2077,Z3684,Z1025⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),(R u62 Z2337 62),(R Z3920 u12 12)⟩,⟨Z542,(R u98 Z1740 98),Z2736,Z4005⟩,⟨(R (R Z799 u12 12) u48 48),(R u34 Z1910 34),Z3424,Z4119⟩,⟨Z1065,Z2115,Z3756,Z1065⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1469 u31 31) u61 61),(R u63 Z2399 63),Z3941⟩,⟨(R Z615 u92 92),Z1782,(R u56 Z2878 56),Z4029⟩,⟨(R u82 Z903 82),Z1958,Z3517,(R u82 Z903 82)⟩,⟨(R u82 Z1109 82),Z2166,Z3827,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1184 32),(R u60 Z2226 60),Z3879⟩,⟨Z406,(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2586 82) 98),(R Z3967 u79 79)⟩,⟨(R Z666 u79 79),(R u98 Z1839 98),(R (R Z3012 u124 124) u126 126),Z4059⟩,⟨Z963,(R u112 Z2039 112),Z3632,Z963⟩⟩,⟨⟨Z174,Z1264,(R Z2299 u61 61),Z3904⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),(R u60 (R u56 Z2664 56) 60),Z3990⟩,⟨Z723,Z1887,Z3317,Z4098⟩,⟨Z1038,Z2091,Z3706,Z1038⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1332 82),(R Z2351 u48 48),(R Z3924 u12 12)⟩,⟨Z554,Z1751,(R (R Z2751 u113 113) u125 125),Z4011⟩,⟨(R u112 Z821 112),(R u34 Z1922 34),Z3465,Z4127⟩,⟨Z1074,(R u34 Z2122 34),Z3773,Z1074⟩⟩,⟨⟨(R u7 Z314 7),Z1478,(R u128 (R u112 Z2473 112) 128),Z3945⟩,⟨Z621,Z1792,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z4037 u27 27)⟩,⟨(R u82 Z910 82),Z1963,Z3540,(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),Z2174,Z3832,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 (R u32 Z1202 32) 56),(R u112 Z2254 112),Z3883⟩,⟨(R u1 Z423 1),(R (R Z1549 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),(R Z3971 u79 79)⟩,⟨Z671,Z1852,(R u60 (R u28 Z3086 28) 60),Z4081⟩,⟨(R u82 Z997 82),(R u112 Z2052 112),Z3641,(R u82 Z997 82)⟩⟩,⟨⟨Z185,Z1271,Z2311,Z3908⟩,⟨Z498,(R u34 (R Z1729 u2 2) 34),(R (R Z2699 u120 120) u124 124),Z3994⟩,⟨(R u7 Z729 7),Z1894,Z3325,Z4107⟩,⟨Z1046,Z2097,Z3722,Z1046⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2362,(R Z3929 u12 12)⟩,⟨(R Z561 u79 79),Z1768,(R u62 (R u56 Z2767 56) 62),Z4020⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3473,Z4142⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3787,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1495 u95 95) u125 125),(R u128 (R u112 Z2481 112) 128),Z3950⟩,⟨Z631,Z1799,(R (R Z2935 u59 59) u61 61),(R Z4042 u27 27)⟩,⟨Z917,(R Z1979 u55 55),Z3560,Z917⟩,⟨Z1129,(R Z2191 u59 59),Z3841,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1176 u71 71) u95 95),Z2200,Z3866⟩,⟨Z398,(R u32 Z1502 32),Z2513,Z3956⟩,⟨Z651,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4051⟩,⟨Z949,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3613,Z949⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1233 u96 96) u120 120),(R Z2273 u124 124),Z3896⟩,⟨(R u65 Z441 65),(R u32 Z1620 32),(R (R (R Z2641 u113 113) u119 119) u123 123),(R Z3978 u79 79)⟩,⟨Z707,Z1874,(R u62 Z3195 62),Z4089⟩,⟨(R u82 Z1012 82),Z2067,Z3665,(R u82 Z1012 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1282,(R (R Z2328 u111 111) u125 125),Z3915⟩,⟨Z530,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z4002⟩,⟨(R u32 Z780 32),Z1904,Z3339,Z4116⟩,⟨Z1058,Z2109,Z3739,Z1058⟩⟩,⟨⟨Z288,Z1447,(R u63 Z2394 63),(R Z3935 u12 12)⟩,⟨(R Z612 u92 92),Z1779,(R (R Z2805 u120 120) u126 126),Z4026⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u98 Z1949 98),Z3495,Z4155⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3806,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3875⟩,⟨(R Z403 u71 71),(R u62 Z1510 62),(R u34 (R u18 Z2560 18) 34),(R Z3963 u79 79)⟩,⟨Z663,(R u98 Z1829 98),(R u60 Z2968 60),Z4055⟩,⟨Z960,(R u56 Z2017 56),Z3617,Z960⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1256 u26 26) u27 27),Z2285,Z3900⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),Z2647,(R Z3984 u27 27)⟩,⟨Z720,Z1881,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4093⟩,⟨Z1027,Z2080,Z3686,Z1027⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1322 82),(R u62 Z2339 62),(R Z3921 u12 12)⟩,⟨Z546,(R u98 Z1742 98),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4006⟩,⟨Z814,(R u34 Z1911 34),Z3456,Z4121⟩,⟨Z1069,Z2116,Z3763,Z1069⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1470 u31 31) u61 61),(R u63 Z2401 63),Z3942⟩,⟨(R Z616 u92 92),Z1789,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4031⟩,⟨(R u82 Z906 82),Z1959,Z3521,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),Z2170,Z3828,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u32 Z1190 32),(R u60 Z2231 60),Z3880⟩,⟨(R u1 Z408 1),Z1532,(R u98 (R u82 Z2587 82) 98),(R Z3968 u79 79)⟩,⟨(R Z667 u79 79),(R u98 Z1840 98),(R (R Z3013 u124 124) u126 126),Z4060⟩,⟨Z964,Z2041,Z3633,Z964⟩⟩,⟨⟨Z175,Z1265,(R Z2300 u61 61),Z3905⟩,⟨Z486,(R u98 (R u65 Z1689 65) 98),Z2683,Z3991⟩,⟨Z725,Z1888,Z3318,Z4103⟩,⟨Z1039,Z2093,Z3716,Z1039⟩⟩,⟨⟨(R u65 Z227 65),(R Z1337 u92 92),(R u112 Z2356 112),(R Z3926 u12 12)⟩,⟨Z558,Z1754,(R (R (R Z2752 u113 113) u119 119) u125 125),Z4012⟩,⟨Z830,(R u98 Z1932 98),Z3467,Z4128⟩,⟨Z1075,(R u34 Z2128 34),Z3774,Z1075⟩⟩,⟨⟨(R u7 Z315 7),Z1481,(R u128 (R u112 Z2475 112) 128),Z3947⟩,⟨Z622,Z1794,Z2912,(R Z4038 u27 27)⟩,⟨(R u82 Z912 82),(R u7 Z1965 7),Z3543,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),Z2175,Z3833,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1211,(R u112 Z2256 112),Z3884⟩,⟨(R u1 Z424 1),(R (R Z1550 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),(R Z3973 u79 79)⟩,⟨Z675,Z1854,(R u60 (R u28 Z3087 28) 60),Z4082⟩,⟨(R u82 Z999 82),(R u112 Z2055 112),Z3642,(R u82 Z999 82)⟩⟩,⟨⟨Z186,Z1273,Z2320,Z3910⟩,⟨(R Z509 u66 66),(R u98 Z1730 98),Z2700,Z3995⟩,⟨(R u7 Z733 7),Z1898,Z3327,Z4108⟩,⟨Z1048,Z2100,Z3733,Z1048⟩⟩,⟨⟨(R Z244 u71 71),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2364,(R Z3930 u12 12)⟩,⟨(R Z563 u79 79),Z1769,(R u62 (R u56 Z2768 56) 62),Z4021⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3475,Z4144⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3789,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z323 7),(R (R Z1496 u95 95) u125 125),(R u112 (R Z2483 u111 111) 112),Z3951⟩,⟨Z632,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),(R Z4043 u27 27)⟩,⟨Z936,Z1985,Z3589,Z936⟩,⟨Z1130,(R Z2193 u59 59),Z3854,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1177 u95 95) u119 119),Z2211,Z3868⟩,⟨(R Z400 u71 71),(R u32 Z1503 32),Z2541,Z3958⟩,⟨Z652,(R u98 Z1826 98),(R (R (R Z2964 u113 113) u123 123) u125 125),Z4052⟩,⟨Z950,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3614,Z950⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1234 u96 96) u120 120),Z2276,(R Z3897 u79 79)⟩,⟨(R u65 Z443 65),(R u32 (R u28 Z1623 28) 32),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3981⟩,⟨Z715,Z1875,(R u62 Z3197 62),Z4090⟩,⟨(R Z1021 u92 92),Z2070,Z3670,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1285,Z2329,(R Z3918 u12 12)⟩,⟨(R (R Z536 u12 12) u27 27),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z4003⟩,⟨(R u32 Z785 32),Z1905,Z3341,Z4117⟩,⟨Z1063,Z2112,Z3745,Z1063⟩⟩,⟨⟨Z289,Z1453,(R u63 Z2396 63),(R Z3937 u12 12)⟩,⟨Z613,Z1780,(R u56 Z2872 56),Z4027⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),Z3496,Z4159⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3823,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3876⟩,⟨(R Z404 u71 71),(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),(R (R Z3964 u27 27) u79 79)⟩,⟨Z664,(R u98 Z1836 98),(R u62 (R u60 Z2977 60) 62),Z4057⟩,⟨Z961,(R u56 Z2021 56),Z3619,Z961⟩⟩,⟨⟨Z172,(R (R Z1259 u26 26) u27 27),Z2287,(R Z3901 u27 27)⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R u60 (R u56 Z2652 56) 60),Z3985⟩,⟨Z721,Z1882,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4094⟩,⟨Z1032,Z2088,Z3691,Z1032⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),(R u62 Z2348 62),(R Z3922 u12 12)⟩,⟨Z547,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4007⟩,⟨(R u112 Z816 112),(R u34 Z1916 34),Z3460,Z4125⟩,⟨Z1070,Z2117,Z3765,Z1070⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3943⟩,⟨(R Z617 u92 92),Z1790,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z4034 u27 27)⟩,⟨(R u82 Z907 82),Z1960,Z3524,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),Z2171,Z3829,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z88,(R u56 (R u32 Z1191 32) 56),(R u112 Z2250 112),Z3881⟩,⟨(R u1 Z420 1),Z1534,Z2594,(R Z3969 u79 79)⟩,⟨(R Z668 u79 79),(R u98 Z1841 98),(R (R Z3017 u124 124) u126 126),Z4062⟩,⟨Z966,(R u112 Z2042 112),Z3635,Z966⟩⟩,⟨⟨Z176,Z1267,(R Z2302 u61 61),Z3906⟩,⟨Z488,(R u98 (R u65 Z1692 65) 98),(R (R Z2694 u120 120) u124 124),Z3992⟩,⟨(R u7 Z726 7),Z1892,Z3319,Z4104⟩,⟨Z1043,Z2094,Z3718,Z1043⟩⟩,⟨⟨(R u65 Z237 65),Z1381,(R u112 Z2357 112),(R Z3927 u12 12)⟩,⟨(R Z559 u79 79),Z1763,Z2753,(R Z4017 u27 27)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3469,Z4130⟩,⟨Z1076,(R u34 Z2134 34),Z3784,Z1076⟩⟩,⟨⟨(R u7 Z317 7),Z1490,(R u128 (R u112 Z2478 112) 128),Z3948⟩,⟨Z628,Z1795,(R (R Z2933 u59 59) u61 61),(R Z4039 u27 27)⟩,⟨(R u82 Z914 82),(R u7 Z1971 7),Z3553,(R u82 Z914 82)⟩,⟨(R u82 Z1121 82),Z2181,Z3835,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,Z2258,Z3885⟩,⟨(R u1 Z426 1),(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),(R Z3974 u79 79)⟩,⟨Z694,Z1866,(R u60 (R u28 Z3091 28) 60),Z4083⟩,⟨(R u82 Z1000 82),(R Z2060 u120 120),Z3644,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R (R Z2323 u111 111) u125 125),Z3911⟩,⟨(R Z510 u66 66),(R u98 Z1731 98),Z2706,Z3996⟩,⟨(R u7 Z735 7),Z1900,Z3328,Z4109⟩,⟨Z1051,Z2102,Z3735,Z1051⟩⟩,⟨⟨Z275,(R (R Z1391 u92 92) u123 123),(R u112 Z2368 112),(R Z3932 u12 12)⟩,⟨(R Z564 u79 79),Z1770,Z2789,Z4022⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z3488,Z4147⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3791,(R u18 Z1087 18)⟩⟩,⟨⟨Z353,(R (R Z1497 u95 95) u125 125),Z2499,Z3953⟩,⟨Z633,(R u34 Z1801 34),Z2948,(R Z4044 u27 27)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z2005 u111 111) u119 119),Z3591,(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1132 7),(R Z2195 u59 59),Z3858,(R u7 Z1132 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
