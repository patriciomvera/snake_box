import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 466999) (lf 3162407) (lf 17314234374)) (node (lf 47832446984199) (lf 50033081294923) (lf 3441023) (lf 47832446984199)) (node (lf 2214830097) (lf 119311441649815) (lf 1982578) (lf 2214830097)) (node (lf 1360113478899417102) (lf 127558852821190) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 1400987) (lf 1414162721943142426) (lf 3375425) (lf 1400987)) (node (lf 50029859676187) (lf 15906611405) (lf 102264782405656) (lf 50029859676187)) (node (lf 12081004712) (lf 14564270233) (lf 12081004712) (lf 12081004712)) (node (lf 97318524526737) (lf 129207784521898) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 10671497359) (lf 4094107697) (lf 3490139) (lf 10671497359)) (node (lf 121506572230805) (lf 50033618214931) (lf 126454441230366) (lf 121506572230805)) (node (lf 11879653543) (lf 14832853205) (lf 11879653543) (lf 11879653543)) (node (lf 133053122248883) (lf 7852679253) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 5570224147) (lf 12027736546106405347334) (lf 3482023) (lf 5570224147)) (node (lf 88521357615255) (lf 14832804051) (lf 128655343566906) (lf 88521357615255)) (node (lf 15772016811) (lf 1777825) (lf 15772016811) (lf 15772016811)) (node (lf 1499191) (lf 3350935) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2617434119) (lf 466985) (lf 3457327) (lf 2617434119)) (node (lf 118209782210711) (lf 129206509478091) (lf 83572547584016) (lf 118209782210711)) (node (lf 10805829789) (lf 118761685827734) (lf 10805829789) (lf 10805829789)) (node (lf 96768768688270) (lf 860263) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 10537279629) (lf 103366643826842) (lf 3547567) (lf 10537279629)) (node (lf 50031738740763) (lf 12322848423038629232654) (lf 126454038577176) (lf 50031738740763)) (node (lf 56628540203047) (lf 12765570287955625000986) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466419) (lf 15906472108) (lf 1466419) (lf 1466419))) (node (node (lf 113810124972175) (lf 175925887434784) (lf 3260771) (lf 113810124972175)) (node (lf 6936696433977169445004) (lf 120410953392339) (lf 1425454) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 121510733389981) (lf 12416589993) (lf 12416589993)) (node (lf 4094107701) (lf 206715971502168) (lf 4094107701) (lf 4094107701))) (node (node (lf 116560313385109) (lf 127008023109831) (lf 3342709) (lf 116560313385109)) (node (lf 87971601793166) (lf 16443449557) (lf 126457662455886) (lf 87971601793166)) (node (lf 7315365933) (lf 194620672491619) (lf 7315365933) (lf 7315365933)) (node (lf 1396146674501730326) (lf 3547567) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 110512261243017) (lf 101716906541208) (lf 3359031) (lf 110512261243017)) (node (lf 117659959279767) (lf 15772278987) (lf 102264245534736) (lf 117659959279767)) (node (lf 88521223381137) (lf 5973401673) (lf 88521223381137) (lf 88521223381137)) (node (lf 3288719377) (lf 1925227) (lf 3288719377) (lf 3288719377))) (node (node (lf 1171471) (lf 4094124085) (lf 3162439) (lf 1171471)) (node (lf 12550643867) (lf 647245) (lf 102265050841116) (lf 12550643867)) (node (lf 100617059377319) (lf 121510733439131) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225610002451) (lf 1666395641519816754) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 13892968591) (lf 1679561) (lf 3424615) (lf 13892968591)) (node (lf 18144022454295) (lf 119861130461395) (lf 119858981978166) (lf 18144022454295)) (node (lf 15637881001) (lf 6376087639) (lf 15637881001) (lf 15637881001)) (node (lf 12148170901) (lf 3129438) (lf 12148170901) (lf 12148170901))) (node (node (lf 47830836387863) (lf 598087) (lf 3449251) (lf 47830836387863)) (node (lf 18144022470681) (lf 48934106488855) (lf 119861129461846) (lf 18144022470681)) (node (lf 12685025453) (lf 16242229475) (lf 12685025453) (lf 12685025453)) (node (lf 101167352135846) (lf 3490079) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1663117) (lf 33539064422427) (lf 3359035) (lf 1663117)) (node (lf 7969822190145161576584) (lf 761933) (lf 1179664) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 14564384969) (lf 160532187676712) (lf 160532187676712)) (node (lf 401453) (lf 129207851638955) (lf 401453) (lf 401453))) (node (node (lf 25840603750407) (lf 103916399599773) (lf 3342675) (lf 25840603750407)) (node (lf 14698143899) (lf 1728595) (lf 102265185058846) (lf 14698143899)) (node (lf 100067236446375) (lf 120960977551514) (lf 100067236446375) (lf 100067236446375)) (node (lf 133602945179827) (lf 134156727894194) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 792721505079378056) (lf 1630279) (lf 3244397) (lf 792721505079378056)) (node (lf 10551960966121102983190) (lf 6241820755) (lf 113262180548666) (lf 10551960966121102983190)) (node (lf 1342104577880981547) (lf 6376054815) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16443187381) (lf 3227907) (lf 16443187381) (lf 16443187381))) (node (node (lf 47832446984211) (lf 13490512009) (lf 3416479) (lf 47832446984211)) (node (lf 2214846489) (lf 12617996333166656798742) (lf 1785946) (lf 2214846489)) (node (lf 1433647) (lf 1612345848116297766) (lf 1433647) (lf 1433647)) (node (lf 1515577) (lf 3227941) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1543626759) (lf 3825655849) (lf 3211559) (lf 1543626759)) (node (lf 100615985504407) (lf 58829979639883) (lf 3473791) (lf 100615985504407)) (node (lf 2214797329) (lf 118211661586583) (lf 2214797329) (lf 2214797329)) (node (lf 1360113478899384334) (lf 127558852821158) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 1663131) (lf 103916399583387) (lf 3440961) (lf 1663131)) (node (lf 50031738724379) (lf 1695823) (lf 113259898847256) (lf 50031738724379)) (node (lf 1368103) (lf 1794139) (lf 1368103) (lf 1368103)) (node (lf 97318524493969) (lf 1941613) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11745239183) (lf 4094107681) (lf 3178845) (lf 11745239183)) (node (lf 121508719730843) (lf 63227757748243) (lf 128653464518686) (lf 121508719730843)) (node (lf 12416524455) (lf 14832853197) (lf 12416524455) (lf 12416524455)) (node (lf 133053390684339) (lf 1675403390463148084) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 3422773267) (lf 118211393167559) (lf 3391859) (lf 3422773267)) (node (lf 88521357582479) (lf 16443416787) (lf 1523770) (lf 88521357582479)) (node (lf 15772115115) (lf 14765719712) (lf 15772115115) (lf 15772115115)) (node (lf 31339772796951) (lf 3449251) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 4765048839) (lf 466969) (lf 3522863) (lf 4765048839)) (node (lf 100066162573463) (lf 13893214411) (lf 85771570872336) (lf 100066162573463)) (node (lf 88521357598865) (lf 118211594469526) (lf 88521357598865) (lf 88521357598865)) (node (lf 96768768655502) (lf 128108608430249) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13758505101) (lf 103366643761306) (lf 3178821) (lf 13758505101)) (node (lf 10404369013426366930962) (lf 13893189830) (lf 128653061865496) (lf 10404369013426366930962)) (node (lf 10846928735012546469894) (lf 12765570287955624935450) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 32439284441139) (lf 202317388120112) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 113811198713999) (lf 175925887369248) (lf 3309923) (lf 113811198713999)) (node (lf 8117288054694580748428) (lf 133605092925651) (lf 102266795671606) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 14832803997) (lf 11879653513) (lf 11879653513)) (node (lf 7852204085) (lf 206715971502136) (lf 7852204085) (lf 7852204085))) (node (node (lf 116560313417877) (lf 117661570236615) (lf 3252619) (lf 116560313417877)) (node (lf 87971601760398) (lf 16443482325) (lf 128656685744206) (lf 87971601760398)) (node (lf 11879686315) (lf 194621209395299) (lf 11879686315) (lf 11879686315)) (node (lf 1396146124410372118) (lf 3383707) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 109962438246537) (lf 1531963) (lf 3424567) (lf 109962438246537)) (node (lf 7969714099905612644488) (lf 15772377291) (lf 113259361976336) (lf 7969714099905612644488)) (node (lf 10805813401) (lf 5973401625) (lf 10805813401) (lf 10805813401)) (node (lf 401455) (lf 1630362445917470794) (lf 401455) (lf 401455))) (node (node (lf 17043571204103) (lf 4094124077) (lf 3342667) (lf 17043571204103)) (node (lf 14698127515) (lf 647241) (lf 119857237147676) (lf 14698127515)) (node (lf 127005338443943) (lf 120960977617098) (lf 127005338443943) (lf 127005338443943)) (node (lf 63225878437907) (lf 1666395090623021106) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 113811198828687) (lf 1745097) (lf 3457383) (lf 113811198828687)) (node (lf 18144022454287) (lf 133055269994707) (lf 126456051843126) (lf 18144022454287)) (node (lf 1400875) (lf 6376087631) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 3162371) (lf 16443154611) (lf 16443154611))) (node (node (lf 47832447000599) (lf 5973286983) (lf 3539321) (lf 47832447000599)) (node (lf 18144022470673) (lf 47834326425623) (lf 1753174) (lf 18144022470673)) (node (lf 15906250925) (lf 16242262243) (lf 15906250925) (lf 15906250925)) (node (lf 101167352135830) (lf 3522847) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1269903) (lf 32439015923739) (lf 3391803) (lf 1269903)) (node (lf 7969822190145161560200) (lf 893005) (lf 85772107743256) (lf 7969822190145161560200)) (node (lf 1417385) (lf 14564384921) (lf 1417385) (lf 1417385)) (node (lf 3288670225) (lf 129758144512202) (lf 3288670225) (lf 3288670225))) (node (node (lf 43432789794823) (lf 103916332548252) (lf 3490135) (lf 43432789794823)) (node (lf 120409073901723) (lf 50033618231379) (lf 113260301500446) (lf 120409073901723)) (node (lf 126455515512999) (lf 120410617757850) (lf 126455515512999) (lf 126455515512999)) (node (lf 133603213615283) (lf 134156727763122) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 792721505079361672) (lf 47834058006599) (lf 3342701) (lf 792721505079361672)) (node (lf 10551960966121102983182) (lf 7852466261) (lf 117660227125306) (lf 10551960966121102983182)) (node (lf 102816082665643) (lf 6375989279) (lf 102816082665643) (lf 102816082665643)) (node (lf 12685058197) (lf 3285391) (lf 12685058197) (lf 12685058197))) (node (node (lf 30238650327047) (lf 15638143177) (lf 3359103) (lf 30238650327047)) (node (lf 2214846481) (lf 12617996332616565440534) (lf 128658296356966) (lf 2214846481)) (node (lf 26941189316623) (lf 1612345848116068390) (lf 26941189316623) (lf 26941189316623)) (node (lf 3825655861) (lf 3260709) (lf 3825655861) (lf 3825655861))))) (node (node (node (node (lf 2617368583) (lf 3825655833) (lf 3309863) (lf 2617368583)) (node (lf 118208171548823) (lf 1486246156383649867) (lf 3506559) (lf 118208171548823)) (node (lf 88521357631641) (lf 118761685926086) (lf 88521357631641) (lf 88521357631641)) (node (lf 1360112928808026126) (lf 127558852591782) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 1663147) (lf 846779546229620890) (lf 3506497) (lf 1663147)) (node (lf 32437673615379) (lf 5302181903) (lf 117657945423896) (lf 32437673615379)) (node (lf 30239724216359) (lf 51133398278219) (lf 30239724216359) (lf 30239724216359)) (node (lf 97318457409704) (lf 7315742797) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 13892722831) (lf 4094042145) (lf 3318163) (lf 13892722831)) (node (lf 121506572181645) (lf 12470512451469814947858) (lf 133051511095326) (lf 121506572181645)) (node (lf 11342766217) (lf 14832853149) (lf 11342766217) (lf 11342766217)) (node (lf 3825639475) (lf 16443408564) (lf 3825639475) (lf 3825639475))) (node (node (lf 5570256915) (lf 127007486189767) (lf 3424627) (lf 5570256915)) (node (lf 720663361889681550) (lf 14295916693) (lf 117661569302606) (lf 720663361889681550)) (node (lf 4094009387) (lf 1859683) (lf 4094009387) (lf 4094009387)) (node (lf 1396146674501828646) (lf 3482023) (lf 1396146674501828646) (lf 1396146674501828646)))) (node (node (node (lf 110511187435657) (lf 101717107974297) (lf 3277107) (lf 110511187435657)) (node (lf 117658348617879) (lf 129207314784459) (lf 86871082516496) (lf 117658348617879)) (node (lf 10805829785) (lf 1777753) (lf 10805829785) (lf 10805829785)) (node (lf 96218677297294) (lf 128108541313192) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13758603405) (lf 102816283967642) (lf 3293509) (lf 13758603405)) (node (lf 10671595675) (lf 13893189774) (lf 1245208) (lf 10671595675)) (node (lf 10847144907794660253702) (lf 12765570287405265141786) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 32439284424723) (lf 1990771) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 11745353871) (lf 175925618933792) (lf 3342691) (lf 11745353871)) (node (lf 8117414157133615939724) (lf 133605361361107) (lf 113261912113206) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 14832738461) (lf 15637815465) (lf 15637815465)) (node (lf 12416622771) (lf 206715971371064) (lf 12416622771) (lf 12416622771))) (node (node (lf 1237015) (lf 126457663258823) (lf 3375481) (lf 1237015)) (node (lf 87421510402190) (lf 14832803989) (lf 133054732320846) (lf 87421510402190)) (node (lf 12684992683) (lf 133606435250403) (lf 12684992683) (lf 12684992683)) (node (lf 100617327796375) (lf 3244303) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 109962438312073) (lf 33539064487979) (lf 3473719) (lf 109962438312073)) (node (lf 7969822190145161576596) (lf 630859) (lf 117657408552976) (lf 7969822190145161576596)) (node (lf 10805813393) (lf 14564384981) (lf 10805813393) (lf 10805813393)) (node (lf 3288719377) (lf 1630361895557480490) (lf 3288719377) (lf 3288719377))) (node (node (lf 25840603766799) (lf 4094124061) (lf 3490127) (lf 25840603766799)) (node (lf 120409073885339) (lf 647185) (lf 1277980) (lf 120409073885339)) (node (lf 127005875314855) (lf 990912328639266970) (lf 127005875314855) (lf 127005875314855)) (node (lf 11289920815357093109778) (lf 133605898215603) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 720655664502898824) (lf 1745101) (lf 3391851) (lf 720655664502898824)) (node (lf 18144022421519) (lf 133055538430163) (lf 128655075131446) (lf 18144022421519)) (node (lf 32438747504683) (lf 6376087583) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685090997) (lf 3187075) (lf 12685090997) (lf 12685090997))) (node (node (lf 30238650327059) (lf 14564270279) (lf 3187075) (lf 30238650327059)) (node (lf 2214846493) (lf 12617996333166656897094) (lf 126458467762266) (lf 2214846493)) (node (lf 15906349229) (lf 1892455) (lf 15906349229) (lf 15906349229)) (node (lf 101167352037526) (lf 3178789) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1400975) (lf 1414163272303001626) (lf 3522875) (lf 1400975)) (node (lf 1269787) (lf 14832738507) (lf 86871619387416) (lf 1269787)) (node (lf 1482921) (lf 119311441666201) (lf 1482921) (lf 1482921)) (node (lf 401449) (lf 129758144512170) (lf 401449) (lf 401449))) (node (node (lf 43433863667727) (lf 103916332482716) (lf 3539287) (lf 43433863667727)) (node (lf 14698373275) (lf 63227757764691) (lf 117658348077086) (lf 14698373275)) (node (lf 126456052383911) (lf 1810525) (lf 126456052383911) (lf 126456052383911)) (node (lf 133603213631667) (lf 133605831098546) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1812127763) (lf 56630687948871) (lf 3285391) (lf 1812127763)) (node (lf 10551960966121102950414) (lf 7852499029) (lf 119859250413626) (lf 10551960966121102950414)) (node (lf 12550791339) (lf 1810649) (lf 12550791339) (lf 12550791339)) (node (lf 16443220149) (lf 3293443) (lf 16443220149) (lf 16443220149))) (node (node (lf 47830836371463) (lf 1044953874296258696) (lf 3383707) (lf 47830836371463)) (node (lf 18143888220177) (lf 119311441748167) (lf 1884262) (lf 18143888220177)) (node (lf 25841409253391) (lf 1612345298024710182) (lf 25841409253391) (lf 25841409253391)) (node (lf 3825655861) (lf 3309861) (lf 3825655861) (lf 3825655861))))) (node (node (node (node (lf 4764852231) (lf 466997) (lf 3309867) (lf 4764852231)) (node (lf 118209782161559) (lf 120410416455883) (lf 3539327) (lf 118209782161559)) (node (lf 88521357631633) (lf 118761685926038) (lf 88521357631633) (lf 88521357631633)) (node (lf 96768768688294) (lf 127008761233574) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 909820593553129612) (lf 103366643826858) (lf 3522881) (lf 909820593553129612)) (node (lf 50029859659795) (lf 43435743043599) (lf 119856968712216) (lf 50029859659795)) (node (lf 30239724199943) (lf 12765570287955625001034) (lf 30239724199943) (lf 30239724199943)) (node (lf 97318323159184) (lf 1639370194860736556) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 96217938927759) (lf 175925887434800) (lf 3514795) (lf 96217938927759)) (node (lf 121508719730837) (lf 12470512453668838203410) (lf 1294366) (lf 121508719730837)) (node (lf 15637749927) (lf 121510733455517) (lf 15637749927) (lf 15637749927)) (node (lf 4094074931) (lf 7852597305) (lf 4094074931) (lf 4094074931))) (node (node (lf 99516339658901) (lf 127008023060679) (lf 3277173) (lf 99516339658901)) (node (lf 87971601793174) (lf 14832836821) (lf 119860592590926) (lf 87971601793174)) (node (lf 7315234859) (lf 63229100089443) (lf 7315234859) (lf 7315234859)) (node (lf 1396146674501828630) (lf 3514795) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 110512261177481) (lf 101717040857256) (lf 3309875) (lf 110512261177481)) (node (lf 117659959230615) (lf 14698537163) (lf 95667175669776) (lf 117659959230615)) (node (lf 10805829777) (lf 5973401685) (lf 10805829777) (lf 10805829777)) (node (lf 1450033) (lf 15638003880) (lf 1450033) (lf 1450033))) (node (node (lf 112710479126669) (lf 1548349) (lf 3342661) (lf 112710479126669)) (node (lf 102815008792731) (lf 13893157006) (lf 86871887822876) (lf 102815008792731)) (node (lf 10847144912192706764806) (lf 121510733439179) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 63225878470707) (lf 1666395641519816786) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13892837519) (lf 178126521466952) (lf 3359079) (lf 13892837519)) (node (lf 1302559) (lf 133605361377491) (lf 117659958689846) (lf 1302559)) (node (lf 12416524425) (lf 995415378645057692) (lf 12416524425) (lf 12416524425)) (node (lf 12685058227) (lf 206715166064696) (lf 12685058227) (lf 12685058227))) (node (node (lf 30238650343447) (lf 126458200129735) (lf 3424633) (lf 30238650343447)) (node (lf 1318945) (lf 1761367) (lf 1687630) (lf 1318945)) (node (lf 15906218155) (lf 15705358563) (lf 15906218155) (lf 15906218155)) (node (lf 828762948696850582) (lf 3244315) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1269901) (lf 33539064487963) (lf 3522871) (lf 1269901)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 119856431841296) (lf 7969822186296669536392)) (node (lf 10805780625) (lf 119311441764505) (lf 10805780625) (lf 10805780625)) (node (lf 3288702993) (lf 130307900137643) (lf 3288702993) (lf 3288702993))) (node (node (lf 43432789811215) (lf 103916399665309) (lf 3342673) (lf 43432789811215)) (node (lf 12550660251) (lf 1513252360850833424) (lf 100066161770526) (lf 12550660251)) (node (lf 127005875364007) (lf 120960977617050) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816619602099) (lf 134156727894226) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 792721505079378060) (lf 14228750536) (lf 3457387) (lf 792721505079378060)) (node (lf 17044242358287) (lf 5973385299) (lf 1490998) (lf 17044242358287)) (node (lf 58827831894059) (lf 6376054863) (lf 58827831894059) (lf 58827831894059)) (node (lf 12416622741) (lf 3195139) (lf 12416622741) (lf 12416622741))) (node (node (lf 47830836371475) (lf 15638012103) (lf 3219847) (lf 47830836371475)) (node (lf 18144022437905) (lf 12617996333166656897046) (lf 128657491050586) (lf 18144022437905)) (node (lf 15906218125) (lf 1612345848116297798) (lf 15906218125) (lf 15906218125)) (node (lf 100617260679318) (lf 3195173) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1663119) (lf 1414163272302936090) (lf 3350935) (lf 1663119)) (node (lf 32437673631771) (lf 15906480331) (lf 100065759117336) (lf 32437673631771)) (node (lf 1482925) (lf 14564368537) (lf 1482925) (lf 1482925)) (node (lf 401425) (lf 129758144315562) (lf 401425) (lf 401425))) (node (node (lf 9961593105863934074886) (lf 103915929829532) (lf 3391835) (lf 9961593105863934074886)) (node (lf 1286173) (lf 63228026216531) (lf 119857371365406) (lf 1286173)) (node (lf 3825541159) (lf 1567303803253391388) (lf 3825541159) (lf 3825541159)) (node (lf 102266796671155) (lf 2007157) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 3422740499) (lf 47834057990151) (lf 3375473) (lf 3422740499)) (node (lf 10551960965571011592206) (lf 14564368595) (lf 126456320278586) (lf 10551960965571011592206)) (node (lf 129205167055019) (lf 1810593) (lf 129205167055019) (lf 129205167055019)) (node (lf 9002857885867424759956) (lf 3326211) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 47832447049751) (lf 1663051) (lf 3408255) (lf 47832447049751)) (node (lf 2214830105) (lf 119311441748119) (lf 1917034) (lf 2214830105)) (node (lf 1360113478899417126) (lf 128108608413863) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 3825655833) (lf 3326245) (lf 3825655833) (lf 3825655833))))))
set_option maxRecDepth 65536 in
private def p2568065 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a281c2cf0609 0x602247c19f0326 0x11f42274505806a 0x141e00e82ac889f) (w 0x362284c47d0841 0x12c156450b8152 0x109e1f484268a1b 0xfc412683e70849)) (q (w 0x11be238846e884b 0x67c126450f8846 0x144e1b683808a23 0xf2228ac31d04ad) (w 0x12141e845178712 0xfc428dc3e70a33 0xf4228fc0dd0a3b 0x11b41f5c3eb08f6))) (q (q (w 0x106623e84188a43 0x114a291c5210799 0xc0c155452587ca 0x14a613482aa8a4f) (w 0xcca295c147071d 0x7c157452d859e 0x14c6134852f8556 0xab2299c02301d1)) (q (w 0xa3c19c85358036 0xfce1f483f28a6f 0xe9c1fc846b08b1 0x11660af818c87f3) (w 0x89a29cc12902fd 0x64c126453b837a 0x14fe12c82ae8a7b 0x150612482350965)))) (q (q (q (w 0x6022a1c0a901b5 0x43c075454582ae 0x152604480ec8a8f 0xf122a5c20103c9) (w 0x106421041d983b2 0x153609b83828833 0x39a2a7c08501d5 0x14c0744551810a)) (q (w 0x10d622384348aa7 0x12fa209c3e30825 0x12041e8455586a2 0x145618b85148903) (w 0x155e1a9835709e1 0x13ca2acc3e50811 0x13922adc4c706b2 0x12f22aec4bb06b2))) (q (q (w 0x15762ae835b06ae 0x1084208c47d0821 0x1184241447d83d2 0x60c204c3d10812) (w 0x102e1f4840a8abf 0xfc22b0c13703ed 0x13c07443e787ce 0x158e029818887e3)) (q (w 0xfec0da83db0819 0xfee215824e87b7 0xf8608c83e107fd 0xce21ffc0510319) (w 0x134074440d851e 0x8a401082268acb 0x15a602680ec8acf 0x57c1cf456b816e))))) (q (q (q (q (w 0xfe61fc81188adb 0x10fa2b7c36d0739 0x9a4157443f88f2 0xf8c228837a8ae3) (w 0x15562aa84bc87c7 0x15541ac835509e1 0x15ce09b818c8aab 0x8d425a4575804a)) (q (w 0x92c284847a8aef 0xe241bd447b87a2 0x109621280dc8a13 0x6220e8c1d100d5) (w 0x111c242457982ba 0x15ee0c8824c890b 0x8a2232c47108c9 0x8722bec1cd03aa))) (q (q (w 0x11d41e9457f8832 0x46400083f50b03 0xf061e083cc8b07 0xdf21e6c47908c5) (w 0x6a40f7437d8246 0xf541e9800083df 0xf5614782ac87a7 0x10521f4c3e90839)) (q (w 0x8c1d043e587ca 0x7c1d044158042 0xe241e7441d803a 0x161613182aa88c7) (w 0x62222bc46108ad 0x622230c16d02e2 0xf9422945878282 0x114e0d7821c87cb)))) (q (q (q (w 0xc2222ac47908a9 0xcea2c4c31904c6 0x11c4228458b859e 0x4ec0a181f288a3) (w 0x16361a1825688e3 0x95a2c7c3430665 0x14c156459185ce 0x165613a83068b27)) (q (w 0x95a2cbc11f034d 0x8422ccc3150632 0xb8412b42118236 0x16761a0858c8b37) (w 0xab22cfc35f01d1 0x168e2cf85a18046 0xf961bd83e503d1 0x10aa238c47103ed))) (q (q (w 0x10ae12780010b02 0x16060d581ad0b05 0x3a22d2c1dd0789 0xd4427245a78082) (w 0x8b22abc55709ce 0xd5c24945a9837a 0x43c07445ab892a 0x9d413545ad8082)) (q (w 0x16c602780ea8b5f 0xeda2d9c2cf060d 0x15fc12545b585d6 0x16562ca830a8aff) (w 0x123a1edc3db0231 0x3622dbc18f0312 0x11fa2dcc35900e2 0xf4419385bb887e)))))) (q (q (q (q (q (w 0x16fe140842a8b7b 0x170619b80230665 0x170e16082bb0855 0xc7e190831f04ad) (w 0x171614180a10655 0x171e0e981dd044d 0x126a2e4c09f01b1 0x632079c48901e6)) (q (w 0x8c29a45878b0e 0x4e0a780128a6b 0xa141ef841f0865 0x42c075414f8002) (w 0x10ce2d080e8850b 0x16a22d0c1bd0771 0xa402a45cb82c6 0xf44242843a8b9b))) (q (q (w 0x142a2e7c2f9090b 0x11fc1e845d18a3a 0x10be217824e88ff 0x3b228dc51b0881) (w 0x120c1e845d3809e 0x175602282ac8907 0x39a2ebc26f0555 0x111c21d45d981de)) (q (w 0x173e03f85ce8877 0xf4411083e9090d 0x11e623c847e8443 0x121c20bc429082d) (w 0x3a2214c3d103ce 0x81421445db803e 0x9b418245dd80e6 0xef40e983c48bbf)))) (q (q (q (w 0x178e1b685e1876e 0xf3a2f2c07f01b1 0x9b418445218a42 0x17a61c483768bcf) (w 0xe0a2f5c14903e9 0x14ac1c345ed826a 0x11e420d452b8702 0x8a210fc21f0837)) (q (w 0x141c1d041dd83ba 0xa242eb44798522 0x141e146858e8513 0xcaa1c6c1470719) (w 0x10b4127458f8152 0x10b62238440849f 0x79a220c0bd0675 0xc542ef444780fe))) (q (q (w 0x17c6012839a8bdf 0x2dc07345f3873a 0x106e20d821c8beb 0x16ee1e885bb0651) (w 0x17c62b7836d0be1 0x36a2fbc01b01d5 0xd5428545f9806e 0x168e02785a28a17)) (q (w 0x21eec3dd0001 0xf5c00043df87be 0x61ec800087af 0x4621ecc3f50231) (w 0xff408c43f587ee 0xf4624383d08233 0x10021fbc4750861 0x11dc1eb43fd88ea))))) (q (q (q (q (w 0xfd623b83f487af 0x1122000c46b0001 0x11141ee440188ba 0x93e222824e87bb) (w 0x17921efc41f07bd 0xd642e7441f86b2 0xc44187824e8863 0x111611a8248849f)) (q (w 0x103a224c3eb0841 0xb842da440f87ba 0xee417183bc88bb 0x11ae13f82ac85c7) (w 0x96e12f825b0855 0x1a212fc4490499 0x32c23ac0cd03b6 0x93428783ce88ef))) (q (q (w 0x143e1ef8438890f 0x16d628c83e701b1 0x9222e7c4270491 0x5bc1d445e58892) (w 0xce22fec3a10bf7 0x4342a745db8bb6 0x17fe02783d48a9f 0xc1a2dec2830b79)) (q (w 0xae41934601810a 0x181616a83048c07 0x7ca303c0850611 0xdb41cd4609841a) (w 0xf3c0e583c28c17 0xa4c19c41cb8792 0xce2306c0b30793 0x964184460f803e)))) (q (q (q (w 0x184e13383048c23 0xe0a04bc1d1012d 0x7020e8c38704ee 0x706116822b039e) (w 0x58c30ac0b10455 0x1866210824c8c2f 0xbd2301c27f0c05 0xc6c1b1461b84ba)) (q (w 0x94c13386048c3b 0x18860de85668c3f 0x95a311c27f0671 0x17ea1a3c349068e) (w 0xd261cd83a10542 0x70a2fdc1390705 0x18960fb81f5039a 0xeba313c2d30665))) (q (q (w 0x10921d7c48108ca 0xafc30d4037806e 0x6f41144485890a 0x18a602480e88c37) (w 0x175e15582750bad 0x3a2315c28f0555 0xa3c294462d815a 0x6640ce83e08c5f)) (q (w 0x18ce03f80dc8c63 0xdda31ac13b03e9 0xa44156437784b2 0x164614e85908c6f) (w 0x142a144c2510511 0x98c297463980fe 0x166e14e859a8c77 0x18f61c0827b0a55))))))) (q (q (q (q (q (q (w 0x181a31fc2bf05ed 0xafc17a46078a2a 0x190e04180ea8c83 0x14aa322c0a30651) (w 0x47c1d4464786da 0x1043164649878a 0x193618d83088c97 0x8b2327c23508f5)) (q (w 0xdb41d0465182be 0x23e04780ec8ca7 0x48232ac0510559 0x95a32bc239046e) (w 0x8b232cc34d0696 0xeda32dc22b039e 0xba61b682e905be 0x63232ec2df05a1))) (q (q (w 0x163209ec587027a 0x14c15742e785ce 0x121e1c484868b1b 0xdb42fe465f8326) (w 0x4cc0c345fd8c16 0x8fe0e7823e8cc3 0x6fa23ec47d0499 0x198e1de83b703a6)) (q (w 0x3a2332c0210319 0x9d413646678172 0xef2334c30b060e 0x74e16783b703a6) (w 0xef20b2c1650b05 0x74e16781d3037e 0x1522335c15d0381 0x4dc0fa466d809a)))) (q (q (q (w 0x9a4012813c8cdf 0x4e2338c2af055a 0x4e61c08387028e 0xea21c0c1030a21) (w 0x9ec1c245118542 0x50c0e181f28ce7 0x4ee312813b023a 0x5fa312c1950921)) (q (w 0x6bc0f246758816 0xbf617e82ae8cef 0xea233cc301055d 0xc34308467b82ea) (w 0x19f613383088c23 0x19fe16982e10671 0x9d413744418882 0x1a0e1a884f88d03))) (q (q (w 0x121e1058313090d 0xa7e1ce829f0741 0x1a1626c82b50921 0xbda343c03d0a3d) (w 0x19ec115468980fe 0x101a33dc29f073a 0x6220acc15907ba 0x1a2e11584078036)) (q (w 0xcc619882e105a9 0x7661dc82e303b1 0xe0a1c3c36d070d 0x754113468d86da) (w 0x5240a181868d1f 0x1a4e17082d08d23 0x56e0ad84610455 0x3aa230c1cd0d1d))))) (q (q (q (q (w 0x2ec115468f821a 0x22400e80ec8177 0x3a400e822a8d2b 0x9742664697816e) (w 0x944129834e8d33 0x1a7604583068d37 0x1a7e0ae80430311 0xeaa350c0b30671)) (q (w 0x1a960c986a38712 0xcda353c2830655 0x9b430246a9816a 0x9ec13a85128d57) (w 0x1ab609a81be84f7 0x6fa357c38f0bf5 0x47c11e41bf83ea 0xc4c250423b8476))) (q (q (w 0x1ac614184fe847b 0x7c2359c01d030d 0x14433841c38386 0x1ace359818a8ce3) (w 0x15e235ac0b70a91 0xf42664579809a 0xb9e18c82e68d6f 0x163a17fc2ff0cb9)) (q (w 0xd64344458f86aa 0x18fe1a8863e8cbb 0x17e22e2c3530b89 0xd542a145f986b6) (w 0xd661ac86328a87 0x1902242c3530909 0xd4c2de435186a2 0x41f6803e8b7b)))) (q (q (q (w 0xb8c1e283b8807f 0x18ce135851287db 0x77a320c36706f1 0x9741bd41df8476) (w 0x13bc12e84fc8477 0x1ae601282ac8d13 0x1aee1c181d1071d 0x39a35ec38909f9)) (q (w 0x100c09546bf8106 0x1b0e02385468d83 0x1b161ce829f0751 0x7ca1cac2830729) (w 0xd342cc46c7810e 0x1b2e15a84ee8d93 0x1262366c1b70241 0x8c11546cb8d96))) (q (q (w 0x1b461c483ca8d9f 0x1b32369c0b50671 0x1b56116822b0472 0x15ca36bc2b1085d) (w 0x5cc1ce46d98036 0x65424646db8d8a 0x1b061fa86c08dbb 0x7c236fc14d0d75)) (q (w 0x7435c46e1826e 0x1b8e12e84ba8d73 0x118623086910241 0x162a0eec1dd0b41) (w 0xaaa372c021004a 0x98c2cc8305065e 0x1b9e1a1834104ae 0x1ba627481290999)))))) (q (q (q (q (q (w 0x1bae03f806f0949 0x12ea1f2c12907c9 0x12c2376c35306aa 0x1c426746ef8142) (w 0x1712267c6eb093e 0x19d41e845c5887e 0x1bae14c842a8ceb 0x92a378c07f03d1)) (q (w 0x4a427d46f38326 0x13560c1854509aa 0x15c02a814b0349 0x12a407c84c0834b) (w 0x97e100825e8953 0x15a108c11f0421 0x1a2a0bbc17702e6 0xe7436286db02ea))) (q (q (w 0x58c2e344fb82be 0x16862d081bd07da 0x1aca2a5c1250a95 0xeb40e145c7826e) (w 0x1ace29a85a68d17 0x171c2a681370dbd 0x604002812e8a9b 0x24096412f82fe)) (q (w 0x80c0fe83e0825b 0x80e0d4856683fb 0x4be1ec83fd025d 0x6221fec04701d1) (w 0x8bc30b456782c2 0x1b7e14786548c2f 0x63237ac15d0459 0xb4237bc131009a)))) (q (q (q (w 0xf4a1dec3bd05c6 0x14742fc46f980f6 0x29605283d28a3b 0x91a2fcc0750df1) (w 0xb741e146f98842 0x1bf601c83dc8df7 0x7ca25ec4cf0979 0x5cc1cf41d983b2)) (q (w 0xd9c1d9417382d6 0x17b60a885ec8dff 0xf2c1e782db0785 0x73c0ea81f08787) (w 0x6d620781b4839f 0x2aa0eac15d0c29 0x1322000c00107de 0xc4091817b0316))) (q (q (w 0x18c0da40ab831e 0x7c60cd824c836b 0x21e5c1fb07b1 0x1adc25b40018076) (w 0x804105849e87df 0x133c039849c881f 0xf406e407385de 0x18560c9847a893f)) (q (w 0x157a0a7c297029d 0x4d40e1455f8252 0x48c0fc81f4826b 0x13420e1c183049a) (w 0x15235bc4f100fe 0x32a380c029008a 0x64c12f4703805e 0xe8e1d186a48e0b))))) (q (q (q (q (w 0x8ea352c1af0835 0x804266423b8252 0x10ae15e842a899b 0x13aa0b5c16b0241) (w 0x1b1a383c4d90a8a 0x12e204bc087012e 0x1262384c4d9007a 0xdb42d0470b856a)) (q (w 0x138c05484f88b43 0xcd605983348e1b 0x1c3e271815709fd 0x18f4295862f0c3d) (w 0x47409a452b84d2 0x18be1c48520826b 0x12ca180c3010b5d 0xfc22e4c5c90a16))) (q (q (w 0x13c31b43f1815a 0x18f602086668c6f 0x3aa299c0410a65 0x39a333c0410112) (w 0x1ca2fbc0890bee 0x41c325407383c2 0x6de0db81dc820f 0x14720eec35b0d0d)) (q (w 0xd4c353451d86b6 0x5be0b781208c97 0x892343c6e30981 0x8f426d42258352) (w 0x28e05184b4847b 0x122a26dc6bd0a41 0x3cc24e40f781ee 0x3cc07880f681e7)))) (q (q (q (w 0x3de0ba86c481e3 0x95a0bac1370d75 0x11742f046138c26 0x1232353c2cf0b82) (w 0x3c407984af01fa 0x3ce021856681e3 0xfb207ec19302fd 0x6f42e5836f036e)) (q (w 0x6da2b3c0b7036f 0x113c1bb41b78162 0x2dc05884ae86ef 0x69e0b981a68b97) (w 0x179a224c4490af5 0x19a416a825305be 0x179e12c852e8af7 0x1b1620e86db0311))) (q (q (w 0x7c236dc2bf0dfd 0x58436241f18412 0x1b8e01e85448d8b 0x1bfe05d80250881) (w 0x2ea388c0890af5 0x10aa05dc6ff0d2a 0x1a0c27942c38586 0x1a5608480ea8857)) (q (w 0x1bb425f835b09cd 0x13041ad84e88ddb 0x1c4e07c84a28dff 0x131a2bfc5770afd) (w 0x156a1aac4f906aa 0x2e42e947158bfe 0x13cc1ab84ee8e2f 0x13a424384a28e33)))))))) (q (q (q (q (q (q (q (w 0xd5e0cf84f306ae 0x13ba243c7150e31 0xe7a1adc4c706b6 0xeec1e2811f0752) (w 0xa4c19983410dca 0xb3c353836f0a0e 0xe8c1cf411f890e 0x13221d1c2630dfe)) (q (w 0x117c1d1871b831a 0x47c0f685e9089e 0x6c372825906ca 0x95c13186ff0b16) (w 0x140c14983330682 0x141c2cc83070112 0x121c16786a706de 0xc5417f85e0823f))) (q (q (w 0xe8e181852e85ff 0x47c215808906a9 0x140e08f8354890f 0x10ac02785350a91) (w 0x1a12281c503023e 0x8407785b70afe 0x3ac2a3809d015a 0x1b2a283c6ed0a92)) (q (w 0x159c0d485070082 0x1bb4243842b03b2 0x69a283c11f0a06 0x58437b81890046) (w 0x11c402686c30ad2 0x19a4283836f076a 0x140c37684870856 0x2f4220411f823e)))) (q (q (q (w 0x110633f833a834f 0x47c2aa828f0a6a 0x149c19944878aba 0xccc32a813a8667) (w 0x121c08f8339017a 0xc0c19d4333851e 0xa3c24385350556 0xaac2c482568557)) (q (w 0x121c19983430682 0x1032155c35506b6 0x183c07643338172 0xd0e044833b8172) (w 0xaac05c828f0881 0x22438b4487823e 0xd5a243c2ab090e 0x3b4074808301de))) (q (q (w 0xaac05c85ad0b56 0x7c22040ed890e 0xaac08f80b901da 0x46c108863481db) (w 0x4ec23880bb047e 0x39c08681090cda 0x47c07680890172 0x3b621580bb8556)) (q (w 0x1ad401185930275 0x3b4044804f0a92 0x118a011c2ab023e 0x113c1c4837b0c22) (w 0x3b6211846f0842 0x2ec01187110aad 0xc12011c11f0556 0xd4c27740bb8746))))) (q (q (q (q (w 0x1c54215411f89f2 0x8fe05c83c88423 0x8a108c2110e31 0xd6c011c2110a62) (w 0xd4e0c983aa8557 0xd7c15583430421 0xaac04480b901ce 0x8e011811f0422)) (q (w 0x11f209ac5ed0269 0xd6a108c2010252 0xa3c0d342ab8a6e 0xaae1558354834f) (w 0xd6a039c0730979 0xd542ad82ab0dce 0x98c05d85888557 0xd0e08084888177))) (q (q (w 0xd56155863d0d95 0x1b2a1abc361023e 0xcda1adc2ab021e 0xd6c1b1436181c2) (w 0xc1a1abc59d06ae 0x39a1adc2ab06c2 0xcc604286010662 0x17021abc357023d)) (q (w 0x40c2454361859a 0xbfc2d8437b81fe 0xbfe155852906de 0x3b6108806d01d9) (w 0xe8e01186710991 0x4a40c980ed0a79 0x13f4076c02309ae 0x8c26b820101de)))) (q (q (q (w 0xe8e1ab83a30a62 0xe042c683770841 0x12b424c84c906ce 0x13f41c480ed0a02) (w 0xd8a076c4ff0556 0xbfa1bbc2ab0b46 0xd5c1bb85990516 0xcc415542ff8746)) (q (w 0x8041bd80ec8663 0xaaa076c02309ae 0x12407643778866 0x196419884ad06ee) (w 0x14ac1d182ab06c6 0x3b617f837306ae 0xf3a198c3430935 0xe0424c43438d7a))) (q (q (w 0x19e40754377895a 0x109c1bb43818556 0xdcc295834308e6 0x12401184d70402) (w 0x3b4186831b0702 0xe8c155835705fe 0x3b431b82aa81db 0x167419940ed86ae)) (q (w 0xd5c07682ff8556 0x1a0c17f835681db 0x13ca076c0ed09e6 0x47c34180ed0c76) (w 0x132410884fc823f 0x11f409181d1031a 0x38c19c80250b6e 0x43c077806d01c2)))))) (q (q (q (q (q (w 0xaac26b810d081e 0xcec1b9835f0046 0xd7c1ad82cf0556 0xaac1af823f0632) (w 0x47c1aa80ed023e 0x168c15540238e32 0xccc15540e18046 0x8e070811f0046)) (q (w 0x16b2070c15d0279 0x75c03540e3816e 0xcc2035c0930132 0x192c27c40ed86f6) (w 0x13e208fc4ff09de 0x3d424540a38146 0x80412441d181f6 0x8c05483288423))) (q (q (w 0x1bc0ff80368557 0x4542508491033e 0xde01180ef0226 0xbfe25f80f50965) (w 0xd3a194c0f90935 0x17c41b682a108ba 0xcce15c85bc8663 0x8c09484090309)) (q (w 0xcee28d811e830b 0x8c2f186030bf9 0x9641b285e88687 0xd5e00e80e886ab) (w 0xcf419880a30675 0xd0c27f40a38046 0x8c23f85bd087e 0xd3430982b90677)))) (q (q (q (w 0x13bc19e80a30696 0x146c32240a389f2 0x1a6c25a85df0572 0x8c05184f9067a) (w 0xd241aa83048687 0x163c08f82b904fe 0x41c26380a90556 0x10fc22882b50932)) (q (w 0x13e419e847f0902 0xd0c01184fd09de 0x3d419440a38146 0x28e1ae80a28557) (w 0x13fc1b783330bc1 0x12ec07d8492860b 0xcce10383d88653 0x135a1a1c193048d))) (q (q (w 0x11fa1aac02304be 0x103c2f2435b8b8a 0x1c1426b43778046 0x38c24443818046) (w 0xdea071c0ff0202 0x38c24d85cb0b5a 0x3fc25740e3819e 0x1a5a155c2ab093a)) (q (w 0xdde2fb8377045e 0x8c27f835b098d 0xd6e19e84ef096a 0xd7c05184e306ee) (w 0xddc07182aa86ef 0x17d2071c0a309c6 0x38c1ad810d010a 0x131a071c0a309c6))))) (q (q (q (q (w 0x39a1adc4b501ea 0x28c27143778036 0xe8e17085ee86f7 0xa741bd8163073d) (w 0xcc41d1834f0542 0x12d2071c0e30d36 0x38c27c42a181ea 0x2be057856481c7)) (q (w 0xd2c1a686c90c25 0xcf419d84ee8663 0xcc415c834d0696 0x30c37a433181c6) (w 0x80410184288677 0x80e011862109a2 0xe2c24b800f04f9 0x8dc11c8121056a))) (q (q (w 0x99c184806d0406 0x139c26e86c90cb2 0x3e07180a30662 0x117419e830509dd) (w 0x3e27c800f06de 0x28e0de833b0c41 0xed434e80110135 0x8b409084610146)) (q (w 0x8dc06382390cf6 0xd7c05781d50186 0xd2c1a6859904ae 0xdec007815f01c6) (w 0x80430b82468023 0xfac210800f01c6 0xdec26b80230326 0x6da008c0110992)))) (q (q (q (w 0x3c07180110b42 0x8c382400f86f6 0x12bc080848c8023 0x28e04282848137) (w 0x26a057c0230b75 0xe8c355409b83a2 0x1b2430f40c3801e 0x8c06c40c78cb2)) (q (w 0x37601180dc81b3 0x36a071c02305e9 0x8c06f40db8046 0x6de011832a81bf) (w 0xbe20e8c023064d 0x8c17d41d58046 0x8de01182f68407 0xaa213ec0230659))) (q (q (w 0x8c28f42858046 0xbd601184248553 0x177217bc0230851 0x8c1f542f98046) (w 0xc16011852285f7 0x1202193c02307a1 0x8c23f432b8046 0xcc60118518865b)) (q (w 0x88219dc0230905 0x8c2da42218046 0xe2e01183ae86f7 0x106a1cfc0230c9d) (w 0x8c12f43ab8046 0xebe011847a84bf 0x157a1e4c0230ce9 0x8c10f43cf8046))))))) (q (q (q (q (q (q (w 0xf460118614843f 0x136a1f5c0230d49 0x8c31744098046 0x108e01185c88837) (w 0x1122212c0230a41 0x8c2e844298046 0x8e011849e8857 0x30a224c42d0661)) (q (w 0x62426440c38b3a 0x117621d81d4889f 0x1ce2678073096d 0x36606c850b0ddd) (w 0x1322063c345018d 0x92c379818f0b8e 0x11be04f80da88c7 0x592238c13f02fd))) (q (q (w 0x60402e8009027e 0x102c06e80db0306 0xe9a004c1c907e6 0x11c409740dd82ae) (w 0x934004824a827f 0x102c0e14009884e 0x8c41234165884e 0x5541ee811903f6)) (q (w 0x60c0c08125024e 0xcc2093c4270816 0x70e06f815587ce 0x14120e4c2fb0df1) (w 0x10fc13e4195832a 0x161c0ad812083f7 0xafc057424782ba 0x11c615f827c874f)))) (q (q (q (w 0x132a239c2fb0c31 0x11ee26a84df079e 0x137223ec2bf0405 0x111a06cc42301b2) (w 0x1c411b44238352 0x10ec101447f8626 0x37c17982848903 0xf406f42f3886a)) (q (w 0x37c15382028907 0x173c193448784fa 0x127e1a687028927 0x7a40e3805f07b5) (w 0x109c20b824903ca 0x11cc193819d0332 0xf6e0e383da80bf 0xafc25ec28304f9))) (q (q (w 0x12ec25f84c3098a 0x131615986d68987 0x117612e845d0661 0x133e207807305e9) (w 0x9240cb819b0665 0x9d42c841978496 0x11120cdc2ad055e 0x34380433381ea)) (q (w 0x127c18f83630cb2 0x1a6a222c12100ce 0x8b40ef44d5851e 0x7b4338809083bf) (w 0x7420efc09503be 0x140417f82bf0892 0x73433883bb09e6 0x940c681df041a))))) (q (q (q (q (w 0x95c17582ed0242 0x66c26a859d0b36 0x143413f833d053a 0x66e22285530096) (w 0xc7a106c43b0661 0x66c1b184458516 0xc7c1b1419b8a1a 0x66e29a819a8893)) (q (w 0x11ca222c4450a19 0xbb40ef84d583f2 0x3432c825705d6 0x1ae400c818d00aa) (w 0xd8c14e85350336 0x63c22281210a1a 0x14cc0d1804b0342 0x163c258419b8a1a))) (q (q (w 0x15020efc4af0966 0x6da14ec4dd05fe 0xa740ef80a18142 0xc9c1968427087e) (w 0xbfa14ec4c703f2 0x10fc06c81df0142 0x1b4193832d07e6 0x1b3c263829d012a)) (q (w 0xcf417681a502e2 0x341b1865904ae 0x641458055063e 0x66c299801f004a) (w 0x2862ea828f04fe 0x15c206cc1af0441 0x8c408c419b8096 0x87411883d8834b)))) (q (q (q (w 0xf2a0efc0d70bf2 0x77c1bd82f7014a 0x77e19383e90b02 0x57c0c4814108b1) (w 0xa761c483e48313 0x1392175c03d0509 0x13b427584e90db6 0x97423e42ed89ce)) (q (w 0x9a613484f285ff 0x4821e5c1550a85 0x16a20a1c1430afa 0xdfc1c643e58d72) (w 0xe3629a83e486ff 0x50a1f2c7130975 0x13ba0a1c5a902da 0x50c30d416d871a))) (q (q (w 0x50e0de81f303ee 0x127a0fbc223080d 0x45c0504115822a 0x88e12983a28143) (w 0x372123c0b7048d 0x13412340dd82ce 0xe3610084b6848f 0xc121d1c0ab0de1)) (q (w 0x9dc1bf4305877e 0xdfe1d485f284ef 0x47e263870d023d 0x12f2222c20b0941) (w 0x5042f5447d8152 0x12c635884f8893f 0x132a0e2c1c50369 0x15dc27144b38402)))))) (q (q (q (q (q (w 0x12f612e80e28977 0xe820c2c0310309 0x15820b7c39b02de 0xd941b883b30352) (w 0x1fc260439b875a 0xae411b43a189a6 0x197434c83a089a7 0x38c343823701c6)) (q (w 0x8de24783ae81c7 0x2241d0c20b0939 0x7ce0fc81f30d8e 0x136e0d081a30241) (w 0x139612e83670bd1 0x75e04c81d70125 0xbca275c0f50499 0x3ec24b42f387ce))) (q (q (w 0xcc417981fa89db 0x7ee01e8283065a 0x13dc27884e509e9 0x13d6189849c89e3) (w 0xe4a24dc20b0935 0xc1a14ac2950536 0xa12281c2cb062e 0x55406d4285886a)) (q (w 0x109417881e88a0b 0xde41b5844d03fa 0xc9c20b833b0a4a 0xbc6132852e83fb) (w 0xd8a1bcc0fb0931 0x9ec12b43218642 0x76c066427b85d2 0x76e0148474819b)))) (q (q (q (w 0xd60c880350011 0x12fa174c2df0125 0x123c239442589da 0x45c050805888eb) (w 0xd601a8326891f 0x12b4263870d0b71 0xba617282e8897f 0x9a070c05101c1)) (q (w 0x14d4145802b0d72 0x641564027808a 0x3bc02280a100ae 0x113a145c09b0556) (w 0x11ca276c18f0326 0x4742cb45078326 0x91c2bc85ad0a17 0x54435d4247816e))) (q (q (w 0xe8c1ac41518706 0x109c1f98417049a 0xd6621e865c849b 0xe72134c269055d) (w 0x2b42b240f781ee 0xe7608783fc8707 0x14721d1c10d0d7d 0x18413e43fd81f6)) (q (w 0xcc421680a706f6 0xb1e28782c680c3 0xe0a1fcc29b07f1 0x8140f44105820a) (w 0xb0403b8486840b 0x7360e685608583 0xe12243c2010925 0x11820a0c14d0282))))) (q (q (q (q (w 0x85c17b414d82e2 0x154a10bc37b0926 0x53411344618a6a 0x53609b81870dc2) (w 0x140228cc69f0991 0x9141e44387870e 0xc4c25343c9843e 0x7560ea8203057e)) (q (w 0x1412189c06f0959 0x146e2778505807a 0x122624680f90911 0x122408180fb0939) (w 0x126438683fc8913 0x29c16043fd89de 0xa3c1a38334814f 0xcd637385368583))) (q (q (w 0x140228ec56f0a01 0x6e428042cf859e 0x6ee0dd85008373 0x14021dcc3b90a01) (w 0xeec28043b7876e 0xdb61b685008777 0x14021b9c3ad06e5 0xeb416a43b5876a)) (q (w 0xb2e165850085ab 0xb4a166c2cd0a01 0x6f428042d3875a 0xdc61d68370837b) (w 0x181228fc5e30a01 0x144c2804521875a 0xb8e17185008a27 0x189a291c60b0a01)))) (q (q (q (w 0x191c2804527875a 0x74e0e985008a67 0x140209dc3ad0275 0xeb433545378bfa) (w 0xfb61f685008a83 0x14022a1c6330a01 0x198c280453b8a76 0x154e37285008a93)) (q (w 0x14022aac5b30a01 0x194c28043bd877a 0x7660ec85008aaf 0x15ea295c3ad0a55) (w 0xeb409a455b875a 0x69e1d681a6826b 0x1402007c00f0a01 0x14b4280436186c2))) (q (q (w 0x157631085008a5b 0x14022afc5a90a01 0x186c28045658d1a 0x130e1d684c28acf) (w 0xbb20b6c16d0a01 0x50c28042ed875a 0x7061d681c08287 0x1402220c3ad0881)) (q (w 0x140c280427b84f6 0x31e1d680c68a03 0xeb602681610279 0xbda281c3890c81) (w 0xc141dd4569835e 0x15be01d80de860b 0xb4a2bcc20d0c7d 0x3141b142d385be))))))))) (q (q (q (q (q (q (q (q (w 0x15ee1a58362818b 0x3432c802f0891 0xc7c06280928893 0xae41db40c5805e) (w 0x14b6146852c876f 0x13b22bec3450c45 0x17ea10fc21f02a6 0xa3436944fb89f6)) (q (w 0x123c22480568aff 0x4b40f2448f8142 0x9d4339412d83ce 0xaf416e838a83cf) (w 0xaf6105842884eb 0xcc20b2c06d02c9 0x91c26442dd8902 0x10a603685d88717))) (q (q (w 0x11ca240c31b0c01 0xd143544589833e 0x16361a283628b17 0x1b427982b905b9) (w 0x163e297830304b2 0x6522c8c6490771 0xcbc34941958e1e 0x6460c8839e865f)) (q (w 0x3a219c04f0865 0xa3429342d585aa 0x19c064428d84aa 0xb5c03282c680cf) (w 0xec12e845d05ba 0x8a2032c2a906f6 0x32611782430846 0x4e61b686c50271)))) (q (q (q (w 0x8a629982530a3d 0x1642163c2530a65 0xb1c168830903da 0x147414f827b0452) (w 0x4e609c838706da 0xe3c114c2510a6d 0x144c0a38139004a 0xb4428f4139870e)) (q (w 0xdb414f825704ce 0xa442a141478272 0xa461d4811b071e 0xa7c2ab851d0596) (w 0xb1e1b6814704a6 0xe3c0f684fb0a91 0xa4408d83070d76 0x9ec2ab851d0752))) (q (q (w 0x51c1718253053e 0x148a08dc2c706da 0x14da0a3c11b004a 0x46c0a3839704aa) (w 0x4740dc85fa84ab 0x1ab40b7429186da 0x5be1b685650522 0xe3c0a8811d037d)) (q (w 0x5461b6816f04ee 0xfb40ec811d0d5d 0xc0c362816302a2 0x4e41b6851f04d6) (w 0x95408d8147072e 0x51c1cb82288273 0xdb423c411b8236 0xf1208dc11b0272))))) (q (q (q (q (w 0x3ec239411d823a 0x88c19b4139833e 0x196c09041478592 0x5460af818902b6) (w 0x107c0f581c50de1 0x131a0afc3f3082e 0x9ec33e416f81f2 0xb2c183418984ae)) (q (w 0x46a0c4c27b0312 0xdb40c4829f0aa6 0x6fe26685068313 0x11cc01c817b02bd) (w 0x57e03f82a9064e 0xc3c2df86eb03a1 0x3120bdc2bf0622 0x2c42af40c58892))) (q (q (w 0x13240c7818a838b 0x38607084c883a3 0x1a4a0ecc0cf0515 0x6c1ea41eb85aa) (w 0x9560aa846e8453 0x1242135c0350915 0x9561358255006a 0x123425c8191095d)) (q (w 0x646264835b04aa 0x86612582190301 0xf9c213840b01b6 0x64212ac331064e) (w 0xf54018804500a2 0x5b41478339068a 0x64611485ff0546 0x76407780e9098d)))) (q (q (q (w 0x114027809a83b3 0x12ec1e841d983b2 0x8a40ec80510992 0x161416041d987aa) (w 0x163c09d426b851e 0xa3c220819104d6 0x110209dc0b30322 0x7640598191051e)) (q (w 0x76436f813b0a52 0xcd40d3413b851e 0x25209dc13b0322 0xb7c17282e90026) (w 0x3bc03580f08027 0x1a0412982790b1a 0x244077804504de 0x18ac1ea804f0276))) (q (q (w 0x3c6178859c812b 0xcd404a828f0672 0x1b741e784c0812b 0x1ac2674191896e) (w 0x14bc0c8819304f2 0x4ec048835d06be 0x11401886df0992 0xd042ce8345012a)) (q (w 0xf54027840d01e2 0xa3c206859d0b0a 0xb3c19b406b8452 0x3bc2bd82a0812b) (w 0x131a078c31f098e 0xbcc057413b86f2 0x13cc38684b10662 0x48436a830702e6)))))) (q (q (q (q (q (w 0x13bc0f5801f041e 0xc4050814902d6 0xcf4060805500b6 0x75c04c80c509f2) (w 0xa842c683630126 0x3bc12b813b001a 0x24e078831f098e 0x24c050c0f90959)) (q (w 0x59c0ac4093898e 0x30614183950726 0xeba004c009064d 0x7e40f740c581de) (w 0x632078c249043a 0x584362836506fa 0x12f41df83b68277 0x78c1bd41598a2e))) (q (q (w 0xdb42a441738756 0x69e19e83a68323 0xcc2048c0910131 0x19ba04cc25d050a) (w 0x106410841cd839a 0x1b2423b41d788a6 0x1bf408c41d9862a 0x78e1a3852c8233)) (q (w 0x4520f7c2a704f9 0x5aa066c02f019a 0x4560c5818d0292 0x5261a280ef0c39) (w 0x32c0ed82e50b81 0x2cc0a484890052 0x2ce1ad80ef068a 0x3bc2a8863d01d9)))) (q (q (q (w 0x5241a285da8293 0x2ce05980ef0172 0x15402b814b0029 0x98c0098256802b) (w 0x2140778607060e 0x120407640138a2a 0x126205cc34f05c2 0x4c0f541498206)) (q (w 0xd2c0a484ad0902 0x3bc2cc83630172 0x2b401681d88027 0x3bc1a683630636) (w 0x2141bb854e805b 0x4a05cc0ef01da 0x4e05980b9005a 0x167c34d80170029))) (q (q (w 0x5200bc04106c6 0x5c18c85990056 0x3bc02080a3020e 0x15a2009c0b30026) (w 0x196200bc3eb0486 0xc6c015c3630176 0xb607784890136 0x2ec26386590541)) (q (w 0x26e00980ef06c6 0xc7418b802704ad 0x26e009809b005a 0xaac01385990055) (w 0x4c077802d0136 0x32c0668068804f 0xae01780150036 0xb6009816f0959))))) (q (q (q (q (w 0xd241bf801f02ed 0x1322034c3630be6 0x16c0c7847b0086 0x1a42e680310052) (w 0x132202dc3270816 0xd24362827f05d6 0x16c19484c7023e 0x10d4216855b010e)) (q (w 0x1484198825904f2 0x30c11182510d36 0x3bc18d8363067a 0xb401380130166) (w 0x3c30e405b86e2 0x3bc013802d00b6 0x31c1ad40278166 0x2cc0778363001e))) (q (q (w 0x9e01385310026 0x1b24015402d8636 0x9c2cc83150632 0x4c01682ab0912) (w 0x2ec0f5401381de 0xd8c32c83450696 0x3c00e81c0804f 0x196400680bb00aa)) (q (w 0x162c183808706c6 0x3bc0588029004e 0x12b424c831b0026 0xd6c263816f01f6) (w 0xbdc1178224801f 0x22426b806d0392 0x3c077801301ce 0x39c04484d703fe)))) (q (q (q (w 0x214256800f01de 0x3a40738193003a 0x91c26480ef016e 0x22007c013001e) (w 0xbf418540098326 0xf8c19540138612 0xfdc130402783fa 0x56c264402b87f6)) (q (w 0x156119813e805b 0x7a202dc1510991 0xf7420240698246 0x26e09a8174810b) (w 0x13e426b863909c5 0x3440d383628147 0x3bc1a882dd061a 0x2ce15f83310876))) (q (q (w 0x135a05cc1150cdd 0x73405c40bb80fe 0x12ec24940b9826e 0x1b401880b88187) (w 0xcc41f3837b01b6 0x1dc0a78470818f 0xe42b884f3074e 0x10ac1e5842d0062)) (q (w 0x11c201cc0a90662 0xc42b884f308d6 0x2a419683cb087e 0x7c411981a48197) (w 0x3361e983dd032e 0xbdc01981c70369 0xce24982a906f6 0x1322073c0a9018d))))))) (q (q (q (q (q (q (w 0x39e05480e70a0a 0x4d628280c70991 0x52612f819d03bd 0x39e27180e709dd) (w 0x526119814909ad 0xec0a483eb09ad 0x39c27180a90796 0x1a2a0a4c4f909de)) (q (w 0x7e409b85c70a16 0x124401a81390992 0xdcc1cc8572806b 0x53e286809b0096) (w 0x111408b848f0975 0x132400485070062 0x109c2318035029e 0x4fa01ac149064e))) (q (q (w 0xe4103823302ae 0x132429e86f30326 0xc9c06384270816 0x2a40f082a306ea) (w 0xd627c8149006a 0x1fc101824d0879 0x15c412c84f3057e 0x4e4248804b055e)) (q (w 0x132c25980110992 0x5240658149006a 0x9d419f403589f2 0xf7c221844d06d2) (w 0x1c1e9403987a6 0x6cc16e80df0886 0x9d41d9806d067e 0xfcc04d83650736)))) (q (q (q (w 0x10b413e8297064e 0x2a41d382bf0662 0x1c187802a8197 0xb742bc80df04e6) (w 0xa5c19383f30906 0xafc198842d04fa 0x151401c4007874e 0x1c06a807d00ee)) (q (w 0xa5c06584c90326 0x102c21683cd04fa 0xc9c198832d074e 0x138c05482bf01ea) (w 0xdd401a800f09e6 0x2a400b400789f2 0x3c279807f09c6 0xae1008568802f))) (q (q (w 0x135c03f801709ba 0xd400784f3000e 0x5e022848e800f 0x9a201ac4910942) (w 0xf2c215803100fe 0x11607384f88073 0xbdc096807b0109 0x6640ce806107b6)) (q (w 0x97c10880110506 0x109c26584b309c2 0xb1203dc327082e 0xb641ef84390176) (w 0xa0c23e864b00c2 0xf2c215803b09fe 0xcc4216807b0152 0x46c02284f909de))))) (q (q (q (q (w 0x462022c00706ea 0xc42b884f300ee 0x10ac10382090466 0x141c1e8819304aa) (w 0x138c05480c70992 0x46a03dc4f9008a 0xf6c2234085800e 0x9fc2b8806109e6)) (q (w 0x674248850d0096 0x4e426484170332 0x44193825f0926 0x11400384cb0966) (w 0xe426b40cb80f6 0xe603d80450196 0x132435b819b092d 0x80400882170272))) (q (q (w 0x1ec01c84dd09a2 0x73c0334039808a 0x136c0108029011a 0x4dc0c585730172) (w 0xff4021c0430053 0x33c1ad800f01de 0x7ec27740458072 0x46c02284c909fe)) (q (w 0x3c27984e30152 0x1b8a022c039000e 0x102c02184c90326 0x109408d84f7064e) (w 0x3bc02284e709ba 0x1c067835b001e 0xb6426240078072 0x13bc08f847d07be)))) (q (q (q (w 0x116198842d019e 0x112033c03d09dd 0xbdc37881ad000a 0x2a40e184ff0402) (w 0x13cc26b807f09c6 0x2140078327082e 0x1e27c8039000e 0x12aa014c04b0051)) (q (w 0x6400a4045802e 0xabc24782ad04ca 0x1142a28031002b 0x13240c983270816) (w 0x21401a83790052 0x33c1ad800f01de 0x1c01c80f901f6 0xde402580148033))) (q (q (w 0x1c067835b01de 0x4642a240078072 0x6b40d581250466 0xbdc378834309fe) (w 0x13240c984e30402 0x109c2058417000e 0x13cc26b807f064e 0xe400c8085001e)) (q (w 0x12d404f8134800f 0x56003834509de 0x132200cc0210db1 0xce404e80190a36) (w 0xa4c00384e3002a 0x1b41bd4015800e 0x99c25a8309013e 0x1c2ce834505ce)))))) (q (q (q (q (q (w 0x27c0eb84d68033 0x1c30684b50976 0x6600a84e30032 0x2fc000c1b10001) (w 0x30c1bd82a905ee 0x136426584b300fe 0x1fc01540298646 0x64279802909ae)) (q (w 0x147a00cc007002a 0xdb41a08349065e 0xae16681908053 0xd8c126830d06b1) (w 0x12cc24984bb006e 0x85a01ac4d90996 0xd426b80378402 0xac28f82b90052))) (q (q (w 0xdb40e984f30176 0x1ac0038019002a 0xd143064015800e 0x1c00a80f5096a) (w 0x660c98254802b 0x27c11a81730665 0xda015c2fb0842 0x1c24004403580fe)) (q (w 0x64c10c4009819e 0x1324004806701b6 0x10841f3840b0136 0xdcc17d8331064e) (w 0x12ec2314039802a 0x1ee17d8421068a 0xc42b0806d0551 0xce419b8575076a)))) (q (q (q (w 0x216063854d013a 0x132400480670031 0x1c01c807b010a 0x3bc02184988013) (w 0x13fa00cc35b001e 0x64c193840b0a8a 0x6426484e300ce 0x5400480cf01f6)) (q (w 0x2403580068013 0xdec00084d88013 0x2fc2b482f70552 0x6610884d68003) (w 0x44c30e40398976 0x403f831309e6 0xe41a284d70402 0x1c19182fb0842))) (q (q (w 0xc6c2aa40018012 0x85c279806d0626 0x138c26b8201006a 0x600480070002) (w 0xc9a01ac00909ad 0x14ac27984b3049a 0x2401a83730002 0xd403f8037002a)) (q (w 0x41b9852b09e6 0x18c01f4037802a 0xdec01982f7000a 0xa8c02f815f0552) (w 0x1fc100821700fe 0xdc01a853109e6 0x15a427140018002 0x3c279807f0402))))) (q (q (q (q (w 0xce000800909ae 0xe141dd811d071d 0x10c432e82590572 0x48c2c6830d03ce) (w 0x10ec20981a90de2 0xd84198832b05ee 0xd6c1a2820100fe 0x13cc26b8033019e)) (q (w 0x1c00080ef001e 0x63c1d740018012 0x2ac26a81f4800f 0x4c12c85090246) (w 0x26018832b08a2 0x904351816907f1 0x1322009c2070412 0x4c29e80338d8a))) (q (q (w 0xbec22f842106e2 0x1262009c39109fa 0x63c0cf84c901e6 0x400983af07a2) (w 0x14140ca82b68027 0x2941d282710256 0xf6435184370806 0x82412083e107ea)) (q (w 0x102c17d845f0402 0x8c400584ff064e 0x10ba01ac4e30466 0x1b4431882db04e6) (w 0x8c401a84730812 0x140c27182fb08da 0x13f427f83670bd2 0x1b0201ac32b08a2)))) (q (q (q (w 0xf4410382090332 0xd424983af0422 0x140c2f4800b052a 0x13f400984ff06ce) (w 0xcb4210845108aa 0x2e00082fb0656 0x4e04c80d700c9 0x13bc143832104ad)) (q (w 0x11fc25681130026 0xae4166827f09e6 0xd1419b8339012a 0xcc421d84fd096a) (w 0x1c3419184e3013e 0x4e04e800b0002 0xd61f084690785 0x974104812b0a11))) (q (q (w 0x6e430440378da2 0x4ec15c81ee8073 0xcc421680310cd2 0xb1201fc32b08a2) (w 0x11f403082d90a1e 0xfc27f811f0962 0x33c28d84ef0992 0x10b427c83cb0006)) (q (w 0x13f41bd806d0662 0x13e41e5800905de 0x138c27e837b00da 0x26000800b0026) (w 0xdc11886fb0c95 0x11a420180f106d6 0xf7c1eb8123089a 0x13bc34485090bd2)))))))) (q (q (q (q (q (q (q (w 0x78427e84f90a36 0x12ec10f83ae806f 0x126408b8037091e 0x13cc25f8077019a) (w 0xc400580cf0012 0x138c27c83cb0006 0xf9c17d846d0842 0xcac2288331085a)) (q (w 0xdec036832707d2 0x95a004c0130002 0x15c02c802f001a 0x12b424c85010222) (w 0x63c27984b5019a 0x28c015807500de 0x1b400484d706aa 0xc4001842107ce))) (q (q (w 0xf2c17d833106f6 0x138c009800b09f2 0x3616786688013 0x48c01c811503e9) (w 0x1a240388509095a 0x19c264800d09e6 0x1b427e832b08a2 0xf9c06d806b0062)) (q (w 0x2c000833106f6 0x1452006c0090026 0x15542ca836f03c6 0x13cc25682cf03a6) (w 0xac03f806f096a 0xdec03684e309ae 0x4c0058001001a 0x1f40bd40098012)))) (q (q (q (w 0xf9c24280a705fe 0x2e198842d0876 0x13e2006c00109f9 0x3c279800d0016) (w 0xd8a005c4ef0012 0x9fc00780ef0bae 0x13cc1d38471067a 0x13e4198842d001e)) (q (w 0x24000800b0e1a 0x117418885c28017 0x9f404c80d50076 0x72a009c00f09e6) (w 0x6dc15d8281049e 0x10b417d846d015e 0x1004233844b0662 0x93c19284bc8057))) (q (q (w 0x112c01582990026 0x13cc198842d0876 0xa64009402b801e 0xdaa009c64b0506) (w 0xcc421680130056 0xe2427786890bd2 0xcac228800f09e6 0x24005800d0e1a)) (q (w 0xa24022400b8002 0x1b40c985450126 0xc402580df0992 0x138c24c84ad091e) (w 0xd6c07c80fb01de 0x102c19883e7019e 0x24386800f064e 0x2e27c800b0002))))) (q (q (q (q (w 0x15bc10182b10585 0x10ec1f3800f09e6 0x262006c2b30662 0x13f427782a10afa) (w 0x13cc000809d01a6 0x4e0058009001e 0x34146806d0125 0x1a241a284e509fe)) (q (w 0x33c27e84ef0542 0xcac228800b09e6 0x4c0008009001e 0x564186858c801b) (w 0x13bc34485e906ca 0x33c006835b09fa 0x11b400584f301de 0x1144198843b05f6))) (q (q (w 0x4004800f0656 0x9a000c00b00d6 0x26351853902ce 0x137c26c83890475) (w 0x18941c480088017 0xbec22f83270816 0x4c426440098252 0x4e0b084c8801b)) (q (w 0x1322013c1870991 0x4dc264402b82ba 0xde02684c8805f 0x132201cc0470991) (w 0x14c264403b80a2 0x10e09984c8807f 0x1322022c1a30991 0x161c26440478342)))) (q (q (q (w 0x1362b684c88097 0x1322028c13d0991 0x198426440538a82 0x16620384c880af) (w 0x132202fc6910991 0x1b0c264406388b2 0x1be2a684c880cb 0x1322038c56b0991)) (q (w 0x158c26440758ca2 0x1ee0fb84c880ef 0x8da042c3ff0991 0x5e423a409382f2) (w 0x2661c184c8812b 0x132204dc39d0991 0x414264409f829a 0x2961d684c88147))) (q (q (w 0x1322054c6650991 0x3c27940ab88c2 0x11cc09181d0815f 0x2e619384170cee) (w 0xd2052c1e10149 0x11b40ce81990462 0x80417d825f0926 0x86c0c280e4806b)) (q (w 0x426340bb813a 0x1244056809a817f 0xd401c80b8815b 0x12ec05686bd0932) (w 0x80412f8493033e 0x2fa01ac011017e 0x4a427e40a5814a 0xc9c20b84e30cee)))))) (q (q (q (q (q (w 0x72410a817e815b 0x79420581930012 0x2619384170252 0xd0a024c0490a8d) (w 0x2c05d83c9042a 0x7a403680090092 0x3bc05f812903ca 0xc9c20b82fb0842)) (q (w 0x804056832b08a2 0xd405780a50722 0x54263400989fa 0x42404c400b8012) (w 0xd425d8486806b 0x3bc04c40498016 0x2742bb83aa814b 0x6bc10082f70852))) (q (q (w 0x138c0058049014a 0x12d408084988017 0x8c42a585828093 0x105c04080790466) (w 0xc9c17b80af0392 0x12e42838193035e 0x2a040c1e1071a 0x5f409340a58022)) (q (w 0x2741d580d9048a 0x1b403c86770bb2 0x2bc19382f7082e 0x20410084e3035e) (w 0x29400480150016 0x441b680328017 0x8fa019c0090016 0xcc007811b0052)))) (q (q (q (w 0x2400a800b098e 0x1b403480a88013 0x2e032809b0072 0x131c24980350975) (w 0xfc200ac0010402 0x4400a40298212 0x105c00580be8023 0x28c024400b864e)) (q (w 0x4410080bf0016 0x126408184ac802b 0x2c04c80ec8067 0x80405f80ef002a) (w 0x174110400b8022 0xf642c083d305ee 0x151407e8005024a 0x13fc11882330e1e))) (q (q (w 0x108427181930686 0x24193840b05f6 0x135c002c2010016 0x2e07780aa8013) (w 0x4624884450b11 0xab4012800700ed 0x2fc01f80290976 0x5400580be802b)) (q (w 0x2541cf849a8017 0x1a3c08780110326 0x12b2008c0eb0d2a 0x4404185070416) (w 0x13c05f800b0012 0x1acc076400b817e 0x131c07786430c5a 0x13c004800b0002))))) (q (q (q (q (w 0x372000c001098e 0xec41e383530536 0x854226845b06d2 0x102c232812f07c2) (w 0x8c4119820908be 0x141c17d83270656 0x152005c19307a2 0xf44283840b0462)) (q (w 0x190a008c193064e 0x13ba00ac3a30036 0xa619d852509ca 0xfe1d084f50835) (w 0x12ec125819f0931 0x13b2024c327084e 0x92c04d80390042 0xc9c21384bb0092))) (q (q (w 0x197a010c0bf006a 0xd626f8445047a 0xf4428382350935 0x41c32180350073) (w 0x2fc08786670082 0x1b2a01ac0210012 0x5201ac0350002 0x55c0054049821a)) (q (w 0x1c2c383400b8022 0x7c08380310aae 0x54c084800b0c5a 0x12422280110072) (w 0x14283833b0ab2 0xd400080bf06ea 0x601081930012 0x12b2004c0ef0029)))) (q (q (q (w 0x41c25a80ff0092 0x1400084d7017e 0x135c00480be8017 0x2c0198001000a) (w 0x1610980018002 0x2004c0e10001 0x14c000400b8056 0x560dd80008023)) (q (w 0x2010c1630001 0x2d4000402b817a 0xd605b80008067 0x201cc0b10001) (w 0x8ac0004049844e 0x156116800080a7 0x202ec1bd0001 0x13400040658472))) (q (q (w 0x1a634b8000809b 0x2031c0630001 0x1b34000402d805a 0x1e629d800080ef) (w 0x2040c5190001 0x1574000407180e2 0x2662af8000812b 0x203ac0750001)) (q (w 0x159c000409b8cae 0x2960b680008147 0x203dc07b0001 0x70400040a98286) (w 0x2b61c580008157 0x204fc09f0001 0x162c00040b18cb6 0x2de2bf8000816b))))))) (q (q (q (q (q (q (w 0x205cc0c90001 0x16c00040bb838a 0x1600280c08003 0x2c4016804b0241) (w 0x12e01984b4805b 0x1a02dc20105ed 0x1ea02cc059045e 0x139a003c22f000e)) (q (w 0xafc20a807b89e2 0x18400240b186e2 0x13f427f84b106ce 0xee2002c33b08ae) (w 0x8bc02940618b4a 0xbec2108019017b 0x36c26340198016 0x144018833107ce))) (q (q (w 0x1460058019013a 0x2fe0a58145004d 0x135a030c0610091 0x131a02dc1a900b6) (w 0x2bc03a805b00fe 0xd6a02dc05109ae 0x16c02880758072 0x306019835a80b7)) (q (w 0x13fc01482a509d1 0x2c403f82dd0386 0x4404e80c10986 0xcc419d842d0a4a) (w 0x14426b80af001e 0x38a014c05b0012 0xae41b1830d041a 0x2bc0778345016a)))) (q (q (q (w 0x26028800906b6 0xef40d48201088d 0x241938417098e 0x14426b80af001e) (w 0x2b4014805b06de 0x2641b8841c8013 0x600980090002 0xe403c835b000d)) (q (w 0x4c004841506e2 0xec01640018002 0x26c04b40078016 0x7d4136800d04f2) (w 0x12b4043831b0c9a 0x8bc24981f90416 0x3c0a3800b00a6 0x7c016400d8012))) (q (q (w 0x3400580990882 0x156a006c009000e 0xa610584ad010e 0x3c01480bd0925) (w 0x11c03b40298132 0x1264040802d808a 0x1540d482ed056a 0x26419584650052)) (q (w 0x4003800d0016 0xc1bd40078012 0xe19883e701b6 0x1c00580590091) (w 0xa629a8006801b 0x3d425a8039000d 0x13ba006c00d098e 0xac2ad807b000a))))) (q (q (q (q (w 0x2741bd800300da 0xa4003833b0a4a 0x11c2001c001098e 0x30403d82ed0962) (w 0xa4001800f015e 0x1494232800d0352 0xcc419d832b085a 0xe0008007013a)) (q (w 0xc02e82e300c1 0x2c000836f0012 0xe00580548003 0x1c401b81ed0e35) (w 0x4004800b0006 0x242000c001006a 0x1140a084890b5e 0x15c02f80bf010a))) (q (q (w 0xd6c03281210086 0x14c00c80ef001e 0xc0058011002a 0x80427540038002) (w 0x63c01c84d7096a 0x27406d8031089e 0xcc41f3800b0006 0x162638327084e)) (q (w 0xe00280750005 0x13428880c506c5 0x127c0a08301003e 0x14c11781710242) (w 0x9c016850b031e 0x18c009809f010a 0xc017806f06e6 0xdcc031801b0002)))) (q (q (q (w 0x4001806f005e 0x174005809e800b 0x2b40008003000a 0x602001c3810003) (w 0x772002c33b0ab2 0x64c01e832702ca 0x131c001800109de 0x1ae429a8052800f)) (q (w 0x1c00083d1045e 0xc3c158825a800f 0xafc2bc80a705ba 0x10ec1f384f909de) (w 0x2aa004c331085a 0xcc1a286a1004a 0x2400380f5096a 0x1c05784d700fe))) (q (q (w 0x3bc16983628017 0x12d405a8345001e 0xf02006c00701ea 0x9f42df81f9061e) (w 0x34403e812303ea 0x29c159818300da 0x13e40c98009057e 0xcc4216843b07ce)) (q (w 0xc9c20582fb08da 0x2c006803d015e 0x262778001000e 0x2ca002c1930009) (w 0x2427c80af0bce 0x1e263800d000e 0x169c0858041011d 0x2e04485d28013)))))) (q (q (q (q (q (w 0x128a006c40f0a0d 0x2aa008c6e9040a 0x10ca009c0e9003a 0x43c314401581de) (w 0x3600680008033 0x6e24a82bd0949 0x7600385ad0d95 0x752005c00b000d)) (q (w 0x174c027806d0a7e 0x6c198843b00d6 0x7400c800d0016 0x4a005c001000e) (w 0x2c00383a3021a 0x3bc219801c8017 0x1c01a80070016 0x2e0458188800f))) (q (q (w 0x10441f7803d0021 0x14f40c9842105ea 0x1b404e80a88023 0x294000802301b6) (w 0x294000803d000e 0x2009c155000e 0x131c00081bf03ba 0x2dc13d83628033)) (q (w 0x46c077835b068a 0x2c0398019000e 0xc4c26b400b800e 0x131c00580010022) (w 0x97414e4011881e 0xf94039840f0952 0x4400780af09ae 0x3da005c0010016)))) (q (q (q (w 0x1c1b680950042 0x6628380008023 0x6e00580130742 0x4052803d0009) (w 0xfc00380bb02a6 0x6c057835b0952 0x32005c00b0022 0x7fc00c40118142)) (q (w 0xc1200cc4b7093a 0xcc40d4843b09a6 0x2bc03984f505f2 0x12dc0ff8019001e) (w 0x460038011093a 0x3c00981f30a0d 0x44003805d0002 0x1c04680a88033))) (q (q (w 0x29428280008037 0x7ec253401d800e 0x3e407a804b0956 0x294000801d015e) (w 0x6400d809d000e 0x2e263800b0022 0x10841a1822f00d1 0x2c00680ef05f6)) (q (w 0x24a00cc40f0002 0x1c051822f0b5a 0x6400580350002 0x1c1ab80988037) (w 0x6400d80ef006a 0x294006400b8016 0x36003800b0546 0x2c15180a50021))))) (q (q (q (w 0x540064011800e 0xd0a005c00b0022 0x70c04e80b90402 0xcac20982fb0842) (w 0xc26b80af00fe 0x5c00080670002 0x2c00180ef06b6 0x131c00180fb0932)) (q (w 0x2008c013001b 0xd6c05d8153000a 0x294000803d0022 0x62638007001a) (w 0x1b2c00780350011 0x43421980010006 0x2a2001c0010016 0x40018083006a))) (w 0xb000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568065 : (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) p2568065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h40 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h112 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u60 (R u32 Z1401 32) 60),Z3498,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z532,Z1854,Z3883,Z532⟩,⟨(R u32 Z791 32),Z2205,(R (R Z4166 u62 62) u126 126),(R u32 Z791 32)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1473 u31 31) u61 61),Z3614,(R u69 (R u65 Z237 65) 69)⟩,⟨Z622,(R u98 Z1948 98),Z3924,Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u112 Z2267 112),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,(R (R Z2752 u119 119) u125 125),Z1211,Z1211⟩⟩,⟨⟨(R u69 Z328 69),(R u32 Z1617 32),Z3739,(R u69 Z328 69)⟩,⟨Z704,Z2077,Z3975,Z704⟩,⟨(R u82 Z997 82),(R u112 Z2356 112),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u60 Z2968 60),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1769 u33 33),Z3830,(R u1 Z421 1)⟩,⟨Z751,(R u98 Z2148 98),Z4060,Z751⟩,⟨(R u69 Z1065 69),(R u128 (R u112 Z2480 112) 128),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1341,Z3328,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 (R u32 Z1412 32) 60),Z3540,(R u1 Z102 1)⟩,⟨Z557,Z1881,Z3895,Z557⟩,⟨(R u112 Z807 112),(R (R Z2221 u111 111) u123 123),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 (R u56 Z2652 56) 60),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1496 u95 95) u125 125),Z3620,(R u69 Z275 69)⟩,⟨Z634,(R Z1984 u55 55),Z3934,Z634⟩,⟨Z935,(R Z2299 u61 61),Z935,Z935⟩,⟨Z1235,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1235,Z1235⟩⟩,⟨⟨Z335,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3771,Z335⟩,⟨Z718,Z2091,(R (R Z4033 u62 62) u126 126),Z718⟩,⟨(R u82 Z1007 82),Z2364,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1789,Z3849,(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2157 98),Z4108,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1094 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3339,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1446 u96 96) u124 124),Z3572,Z187⟩,⟨(R (R Z564 u67 67) u73 73),(R u69 Z1894 69),Z3902,(R (R Z564 u67 67) u73 73)⟩,⟨Z814,(R u60 Z2231 60),Z814,Z814⟩,⟨(R u32 Z1190 32),Z2700,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z300,(R u32 Z1501 32),Z3642,Z300⟩,⟨(R u69 Z652 69),(R u56 (R u40 Z2014 40) 56),Z3945,(R u69 Z652 69)⟩,⟨Z948,Z2309,Z948,Z948⟩,⟨Z1251,(R (R Z2934 u59 59) u61 61),Z1251,Z1251⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1735 98),Z3787,(R u69 Z342 69)⟩,⟨Z725,(R (R Z2112 u73 73) u97 97),Z4040,Z725⟩,⟨(R u82 Z1011 82),(R u63 Z2394 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z519,(R u40 (R u34 Z1800 34) 40),Z3861,Z519⟩,⟨Z778,Z2179,Z4114,Z778⟩,⟨(R u82 Z1113 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3465,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1455,Z3589,(R u69 (R u65 Z227 65) 69)⟩,⟨Z616,(R u40 (R u34 Z1916 34) 40),(R (R Z3917 u62 62) u126 126),Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2254 112),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2745,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z317,Z1534,Z3706,Z317⟩,⟨(R u69 Z659 69),Z2064,Z3965,(R u69 Z659 69)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2326 u111 111) u125 125),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1265,(R (R Z2960 u123 123) u125 125),Z1265,Z1265⟩⟩,⟨⟨(R Z404 u104 104),Z1746,Z3813,(R Z404 u104 104)⟩,⟨(R Z747 u31 31),(R u34 Z2122 34),Z4053,(R Z747 u31 31)⟩,⟨(R (R Z1044 u5 5) u17 17),(R u63 Z2401 63),(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u82 Z1329 82),Z3321,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z528,(R u98 Z1829 98),Z3875,Z528⟩,⟨(R u32 Z783 32),(R Z2195 u59 59),(R (R Z4132 u62 62) u126 126),(R u32 Z783 32)⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z1129,Z1129⟩,⟨Z1394,Z3491,Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u60 Z1403 60),Z3500,(R u1 Z99 1)⟩,⟨Z544,Z1866,Z3884,Z544⟩,⟨(R u32 Z794 32),Z2211,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2642 u119 119) u123 123),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1481,Z3616,(R u69 (R u65 Z238 65) 69)⟩,⟨Z628,Z1958,Z3928,Z628⟩,⟨Z917,Z2276,Z917,Z917⟩,⟨Z1214,Z2753,Z1214,Z1214⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1618 32),Z3742,(R u69 Z329 69)⟩,⟨Z707,Z2080,Z3976,Z707⟩,⟨(R u82 Z998 82),(R u112 Z2357 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2990 u50 50) u62 62),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),Z1777,Z3835,(R u1 Z423 1)⟩,⟨Z755,(R u98 Z2151 98),(R (R Z4064 u62 62) u126 126),Z755⟩,⟨(R u69 Z1069 69),(R u112 (R (R Z2483 u104 104) u111 111) 112),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1344,Z3333,Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 (R u32 Z1413 32) 60),Z3543,(R u1 Z104 1)⟩,⟨(R (R Z559 u67 67) u73 73),(R u69 Z1882 69),Z3896,(R (R Z559 u67 67) u73 73)⟩,⟨Z808,(R (R Z2222 u111 111) u123 123),Z808,Z808⟩,⟨(R (R Z1180 u95 95) u119 119),Z2683,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1497 u95 95) u125 125),Z3632,(R u69 Z277 69)⟩,⟨(R Z643 u5 5),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3935,(R Z643 u5 5)⟩,⟨(R Z938 u17 17),(R Z2300 u61 61),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1236,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z1236,Z1236⟩⟩,⟨⟨Z336,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3773,Z336⟩,⟨Z719,Z2093,Z4034,Z719⟩,⟨(R u82 Z1008 82),(R u112 Z2368 112),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u18 Z1303 18),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1794 u67 67) u97 97),Z3854,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2160 98),Z4109,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3341,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1447,Z3575,(R (R Z190 u66 66) u67 67)⟩,⟨Z613,(R u69 Z1898 69),Z3906,Z613⟩,⟨(R u112 Z816 112),(R u60 Z2233 60),(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2721 u55 55) u61 61),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z305,(R u32 Z1502 32),Z3670,Z305⟩,⟨(R u69 Z653 69),(R u56 (R u40 Z2017 40) 56),Z3951,(R u69 Z653 69)⟩,⟨Z950,(R (R Z2323 u111 111) u125 125),Z950,Z950⟩,⟨Z1254,(R (R Z2938 u59 59) u61 61),Z1254,Z1254⟩⟩,⟨⟨Z346,(R u98 Z1736 98),Z3789,Z346⟩,⟨Z726,(R (R Z2114 u73 73) u97 97),Z4044,Z726⟩,⟨Z1023,(R u63 Z2396 63),Z1023,Z1023⟩,⟨(R u82 Z1323 82),Z3317,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z522,(R u34 Z1801 34),Z3864,Z522⟩,⟨Z779,Z2185,(R (R Z4123 u62 62) u126 126),Z779⟩,⟨(R u82 Z1115 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3467,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1464,Z3591,(R u69 (R u65 Z231 65) 69)⟩,⟨Z617,(R u40 (R u34 Z1917 34) 40),Z3918,Z617⟩,⟨(R u82 Z906 82),(R u112 Z2256 112),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1199 32),(R (R Z2747 u119 119) u125 125),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z318,(R (R Z1549 u96 96) u126 126),Z3722,Z318⟩,⟨Z660,Z2065,Z3969,Z660⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2328 u111 111) u125 125),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1268,(R (R Z2961 u123 123) u125 125),Z1268,Z1268⟩⟩,⟨⟨(R Z405 u104 104),Z1751,Z3817,(R Z405 u104 104)⟩,⟨(R Z748 u31 31),(R u34 Z2131 34),Z4054,(R Z748 u31 31)⟩,⟨Z1051,(R u63 Z2402 63),Z1051,Z1051⟩,⟨(R u82 Z1331 82),Z3324,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z529,(R u98 Z1839 98),Z3880,Z529⟩,⟨(R u32 Z785 32),(R Z2196 u59 59),Z4153,(R u32 Z785 32)⟩,⟨Z1135,(R (R Z2619 u55 55) u59 59),Z1135,Z1135⟩,⟨(R u32 Z1395 32),Z3493,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u60 Z1404 60),Z3505,(R u1 Z100 1)⟩,⟨Z545,(R (R Z1875 u5 5) u33 33),Z3885,Z545⟩,⟨Z804,(R (R Z2217 u111 111) u123 123),Z804,Z804⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2645 u119 119) u123 123),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1494 u95 95),Z3618,(R u69 (R u65 Z239 65) 69)⟩,⟨Z630,(R u40 Z1965 40),Z3929,Z630⟩,⟨Z922,Z2281,Z922,Z922⟩,⟨(R (R Z1230 u96 96) u120 120),(R u56 Z2756 56),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1620 32),Z3756,(R u69 Z330 69)⟩,⟨Z715,(R Z2088 u33 33),Z3978,Z715⟩,⟨(R u82 Z999 82),(R u112 Z2359 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1290 18),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1778,Z3837,(R u1 Z424 1)⟩,⟨(R Z772 u111 111),(R u98 Z2152 98),Z4103,(R Z772 u111 111)⟩,⟨(R u18 Z1081 18),Z2488,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3335,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z1423,Z3559,Z185⟩,⟨(R (R Z560 u67 67) u73 73),Z1886,Z3897,(R (R Z560 u67 67) u73 73)⟩,⟨(R u112 Z810 112),Z2223,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2696 u114 114) u120 120),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1499 u95 95) u125 125),Z3639,(R u69 Z282 69)⟩,⟨(R u69 Z646 69),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3939 u62 62) u126 126),(R u69 Z646 69)⟩,⟨(R Z940 u17 17),(R Z2302 u61 61),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1247,Z2912,Z1247,Z1247⟩⟩,⟨⟨(R u69 Z340 69),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3774,(R u69 Z340 69)⟩,⟨Z721,Z2096,Z4038,Z721⟩,⟨(R u82 Z1009 82),(R u112 Z2370 112),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z512,(R (R Z1795 u67 67) u97 97),Z3858,Z512⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2161 98),Z4111,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2525,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1381,Z3385,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1452,Z3577,(R (R Z191 u66 66) u67 67)⟩,⟨Z614,(R u40 (R u34 Z1906 34) 40),Z3907,Z614⟩,⟨(R u112 Z818 112),(R u112 Z2250 112),(R u112 Z818 112),(R u112 Z818 112)⟩,⟨(R u56 Z1192 56),(R (R Z2726 u55 55) u61 61),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z308,(R u32 Z1503 32),Z3686,Z308⟩,⟨Z654,(R u56 (R u40 Z2021 40) 56),(R (R Z3960 u62 62) u126 126),Z654⟩,⟨Z952,(R Z2324 u111 111),Z952,Z952⟩,⟨(R Z1260 u17 17),Z2958,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R Z401 u104 104),(R u98 Z1739 98),Z3803,(R Z401 u104 104)⟩,⟨Z729,(R (R Z2115 u73 73) u97 97),Z4045,Z729⟩,⟨Z1025,(R u63 Z2398 63),Z1025,Z1025⟩,⟨(R u82 Z1325 82),Z3318,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z524,(R u98 Z1827 98),Z3866,Z524⟩,⟨(R u32 Z780 32),(R Z2191 u59 59),Z4127,(R u32 Z780 32)⟩,⟨(R u82 Z1120 82),Z2594,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3488,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1470 u31 31) u61 61),Z3596,(R u69 (R u65 Z232 65) 69)⟩,⟨Z618,(R u98 Z1936 98),Z3919,Z618⟩,⟨(R u82 Z907 82),Z2258,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2748 u119 119) u125 125),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z320,(R (R Z1550 u96 96) u126 126),Z3724,Z320⟩,⟨(R u69 Z664 69),Z2067,Z3970,(R u69 Z664 69)⟩,⟨(R (R Z967 u67 67) u81 81),Z2329,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1274,(R (R Z2964 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R u1 Z417 1),Z1763,Z3823,(R u1 Z417 1)⟩,⟨(R Z749 u31 31),(R u34 Z2134 34),Z4055,(R Z749 u31 31)⟩,⟨(R u69 Z1063 69),(R u128 (R u112 Z2473 112) 128),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u82 Z1332 82),Z3325,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z530,(R Z1850 u104 104),Z3881,Z530⟩,⟨Z788,Z2198,(R (R Z4157 u62 62) u126 126),Z788⟩,⟨Z1141,(R (R Z2620 u55 55) u59 59),Z1141,Z1141⟩,⟨(R u60 Z1398 60),Z3495,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u60 (R u32 Z1407 32) 60),Z3524,(R u1 Z101 1)⟩,⟨Z548,Z1880,Z3886,Z548⟩,⟨Z805,(R (R Z2219 u111 111) u123 123),Z805,Z805⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1495 u95 95) u125 125),Z3619,(R u69 Z244 69)⟩,⟨Z631,Z1971,Z3930,Z631⟩,⟨Z934,(R Z2297 u61 61),Z934,Z934⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2778 u50 50) u62 62),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z334,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3763,Z334⟩,⟨Z716,(R Z2089 u33 33),(R (R Z3980 u62 62) u126 126),Z716⟩,⟨(R u82 Z1000 82),Z2362,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1293 18),(R u60 Z3086 60),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z497,Z1780,Z3847,Z497⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2154 98),Z4104,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2499,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3337,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1442 u96 96) u124 124),Z3560,Z186⟩,⟨(R (R Z562 u67 67) u73 73),(R u69 Z1893 69),Z3900,(R (R Z562 u67 67) u73 73)⟩,⟨(R u112 Z812 112),(R u60 Z2226 60),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1182,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1182,Z1182⟩⟩,⟨⟨Z288,Z1500,Z3641,Z288⟩,⟨Z647,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3940,Z647⟩,⟨(R Z941 u17 17),Z2307,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1248,(R (R Z2933 u59 59) u61 61),Z1248,Z1248⟩⟩,⟨⟨(R u69 Z341 69),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3784,(R u69 Z341 69)⟩,⟨Z724,Z2102,Z4039,Z724⟩,⟨(R u82 Z1010 82),(R Z2380 u126 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z518,(R (R Z1796 u67 67) u97 97),Z3860,Z518⟩,⟨Z777,Z2170,(R (R Z4113 u62 62) u126 126),Z777⟩,⟨(R u82 Z1109 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),Z3445,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1453,Z3579,(R u69 (R u65 Z225 65) 69)⟩,⟨Z615,(R u34 Z1910 34),Z3908,Z615⟩,⟨(R u112 Z821 112),Z2253,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u32 Z1196 32),Z2736,(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨Z309,Z1532,Z3696,Z309⟩,⟨(R u69 Z658 69),(R (R u40 Z2033 40) u48 48),Z3964,(R u69 Z658 69)⟩,⟨Z961,(R (R Z2325 u111 111) u125 125),Z961,Z961⟩,⟨Z1262,(R (R Z2959 u123 123) u125 125),Z1262,Z1262⟩⟩,⟨⟨(R Z403 u104 104),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3806,(R Z403 u104 104)⟩,⟨Z735,(R u34 Z2119 34),(R (R Z4049 u62 62) u126 126),Z735⟩,⟨Z1038,(R u63 Z2399 63),Z1038,Z1038⟩,⟨(R u82 Z1328 82),Z3319,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z525,(R u98 Z1828 98),Z3868,Z525⟩,⟨Z782,(R Z2193 u59 59),Z4128,Z782⟩,⟨(R u82 Z1121 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3489,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1471 u31 31) u61 61),Z3613,(R u69 (R u65 Z233 65) 69)⟩,⟨Z621,(R u98 Z1937 98),Z3923,Z621⟩,⟨(R u82 Z910 82),(R u112 Z2262 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2750 u119 119) u125 125),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1552 u96 96) u126 126),Z3735,(R Z323 u5 5)⟩,⟨Z671,Z2076,Z3971,Z671⟩,⟨(R u18 Z972 18),(R (R Z2355 u48 48) u62 62),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2965,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),Z1764,Z3826,(R u1 Z420 1)⟩,⟨(R Z750 u31 31),(R u98 Z2145 98),Z4059,(R Z750 u31 31)⟩,⟨Z1064,(R u128 (R u112 Z2477 112) 128),Z1064,Z1064⟩,⟨Z1337,Z3327,Z1337,Z1337⟩⟩,⟨⟨Z531,Z1852,Z3882,Z531⟩,⟨(R u32 Z789 32),Z2200,(R (R Z4161 u62 62) u126 126),(R u32 Z789 32)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2630,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1400 32),Z3496,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568065 ok2568065)
