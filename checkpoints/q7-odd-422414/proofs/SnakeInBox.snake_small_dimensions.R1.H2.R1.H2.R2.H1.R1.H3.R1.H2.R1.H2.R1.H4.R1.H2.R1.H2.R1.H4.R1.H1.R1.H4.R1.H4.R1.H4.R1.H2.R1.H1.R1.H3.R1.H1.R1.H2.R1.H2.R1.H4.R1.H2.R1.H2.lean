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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16242221170) (lf 155655) (lf 155655)) (lf 1417261) (lf 1728595) (lf 3260709)) (node (lf 792721505079378056) (lf 133603213615283) (lf 14564384921) (lf 3490135)) (node (lf 102815008792731) (lf 103916399583387) (lf 1908965) (lf 86871082516496)) (node (lf 352291) (lf 126457663258823) (lf 134706483716275) (lf 15435874339))) (node (node (lf 110512261243017) (lf 1433647) (lf 133055538430163) (lf 3522863)) (node (lf 1237015) (lf 12685090997) (lf 121510733439131) (lf 3260771)) (node (lf 8117288054694580748428) (lf 499765) (lf 1044962122311188646) (lf 10200834072)) (node (lf 56628540203047) (lf 50033081294923) (lf 134706483601589) (lf 113261912113206))) (node (node (lf 13758505101) (lf 1450033) (lf 16443416725) (lf 3522875)) (node (lf 100066162573463) (lf 100617327796375) (lf 14832853149) (lf 3441009)) (node (lf 10551960965571011592206) (lf 175925887369248) (lf 58830516477995) (lf 100066027552796)) (node (lf 3825606697) (lf 1679437) (lf 208914457788476) (lf 133053390143546))) (node (node (lf 96217938927759) (lf 97318457376912) (lf 119311441649815) (lf 3211591)) (node (lf 7969714099905612644488) (lf 466969) (lf 14765719712) (lf 3219847)) (node (lf 18143888220177) (lf 125358554317000) (lf 892973) (lf 113260301500446)) (node (lf 58827026571307) (lf 6375989319) (lf 3383707) (lf 119861129461846)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 63228026216531) (lf 3211559)) (node (lf 5570224147) (lf 133053390684339) (lf 1794139) (lf 3359067)) (node (lf 120409073885339) (lf 103366643826842) (lf 57731273482311) (lf 102264245534736)) (node (lf 1417385) (lf 5973286983) (lf 134156727894194) (lf 102266258800686))) (node (node (lf 1171597) (lf 25841409253391) (lf 7852433491) (lf 3391797)) (node (lf 30238650327059) (lf 16443220149) (lf 120960977617050) (lf 3408231)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 860263) (lf 10201096216)) (node (lf 88859811084653856798556166) (lf 12175328513094859710530) (lf 7852466233) (lf 15369420854))) (node (node (lf 1171471) (lf 3288719401) (lf 48934106587159) (lf 3440961)) (node (lf 1253401) (lf 101167352037526) (lf 14832738461) (lf 3359091)) (node (lf 720663361889681550) (lf 614467) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 12416524455) (lf 893005) (lf 3195139) (lf 827459))) (node (node (lf 13892837519) (lf 63225610018867) (lf 118761685827734) (lf 3342667)) (node (lf 7969822190145161560200) (lf 101717040857256) (lf 106994141352965631956762658) (lf 3441021)) (node (lf 10625473221738958618640) (lf 56630687899719) (lf 130307430383788) (lf 15369224222)) (node (lf 10994736874783114616866) (lf 52232104534031) (lf 3244315) (lf 128657222615126)))) (node (node (node (lf 4764917767) (lf 12684992683) (lf 102158438002440724053245970) (lf 3162411)) (node (lf 15944596496403) (lf 4094107701) (lf 51133398278171) (lf 3539291)) (node (lf 14698373275) (lf 4094124085) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 1876141) (lf 14564270279) (lf 2007157) (lf 119858445107246))) (node (node (lf 1269903) (lf 1360112928808026126) (lf 14564368595) (lf 3473719)) (node (lf 47830836371463) (lf 31339772698647) (lf 6241869909) (lf 3539303)) (node (lf 52229017165851) (lf 103916332482716) (lf 860233) (lf 10201374744)) (node (lf 127005875314855) (lf 129207314784459) (lf 206715971371064) (lf 12482797626))) (node (node (lf 43433863553039) (lf 401453) (lf 52232641470487) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 3825655861) (lf 6376087583) (lf 3252619)) (node (lf 87421510402190) (lf 630851) (lf 129758144512202) (lf 126454307012636)) (node (lf 11879653513) (lf 15906611405) (lf 3293443) (lf 16241279043))) (node (node (lf 2214731791) (lf 63225878470707) (lf 5973401673) (lf 3244369)) (node (lf 50029725442067) (lf 33539064487963) (lf 133056343867619) (lf 3383707)) (node (lf 88521357598865) (lf 56630687883271) (lf 860209) (lf 11677319203)) (node (lf 129204361732267) (lf 13893157006) (lf 3490079) (lf 126458467762266)))) (node (node (node (lf 40133852274697) (lf 15906250925) (lf 133605361361107) (lf 3359023)) (node (lf 99516339658901) (lf 12416622771) (lf 12765570287955625000986) (lf 3211615)) (node (lf 121508719730843) (lf 4094124085) (lf 128108608413863) (lf 128652524994576)) (node (lf 30239724216359) (lf 14564270217) (lf 7852679253) (lf 128654538260526))) (node (node (lf 1663131) (lf 96768768688294) (lf 14832836821) (lf 3391803)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 6241755165) (lf 3539307)) (node (lf 17044242358287) (lf 4094042145) (lf 1049465172316979368) (lf 133051108442136)) (node (lf 126456052383911) (lf 14698537163) (lf 7852499005) (lf 12483076154))) (node (node (lf 9961593105863934074886) (lf 97318524526737) (lf 12617996333166656798742) (lf 3260741)) (node (lf 119307280490633) (lf 3825655849) (lf 12913148743045081579550) (lf 3449251)) (node (lf 2214846493) (lf 1876169) (lf 129207784521898) (lf 95668115193886)) (node (lf 15637749897) (lf 1695823) (lf 3449251) (lf 15369617486))) (node (node (lf 6493974569610265067656) (lf 92487031301390908245950482) (lf 12691760790363645214744) (lf 3277139)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 860261) (lf 3506559)) (node (lf 10805813401) (lf 127007486189767) (lf 1666395641519816786) (lf 13825064995)) (node (lf 12550791339) (lf 647185) (lf 3326241) (lf 15436914790))))) (node (node (node (node (node (lf 548871) (lf 128658296356966) (lf 548871) (lf 548871)) (lf 3288703019) (lf 50033618231379) (lf 3309861)) (node (lf 792721505079361672) (lf 133603213631667) (lf 119311441666201) (lf 3539287)) (node (lf 120407194837147) (lf 102816351084699) (lf 1941733) (lf 9663963152)) (node (lf 417827) (lf 126458200129735) (lf 134706483585203) (lf 15704342563))) (node (node (lf 109961364504713) (lf 26941189349415) (lf 1744981) (lf 3162419)) (node (lf 30238650343447) (lf 12416622741) (lf 121510733373595) (lf 3309923)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 127558852591782) (lf 95667712540696)) (node (lf 56628003266567) (lf 58829979623499) (lf 134705476960436) (lf 117659958689846))) (node (node (lf 11611119757) (lf 3288719405) (lf 1761367) (lf 3350935)) (node (lf 117658348617879) (lf 828762948696850582) (lf 121510733455517) (lf 3457393)) (node (lf 88521357615255) (lf 175925618933792) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 7046897705) (lf 630859) (lf 3129438) (lf 13825065027))) (node (node (lf 113810124972175) (lf 97318323159184) (lf 118211661586583) (lf 3342663)) (node (lf 7969822190145161576596) (lf 3825541145) (lf 1859683) (lf 3375485)) (node (lf 2214830105) (lf 1630279) (lf 130307900154029) (lf 117658348077086)) (node (lf 58827831877675) (lf 5302181903) (lf 3244303) (lf 14362124374)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 50033618214931) (lf 3309863)) (node (lf 3422773267) (lf 1482805) (lf 52233044189267) (lf 3391835)) (node (lf 12550660251) (lf 103366643761306) (lf 57731273252903) (lf 9664225296)) (node (lf 1482921) (lf 7047028807) (lf 134156727763122) (lf 11677491246))) (node (node (lf 1269901) (lf 1360113478899417126) (lf 6241853525) (lf 3359031)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 120960977551514) (lf 3424615)) (node (lf 1302559) (lf 103916399599773) (lf 7047274537) (lf 113259898847256)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 7047159865) (lf 126456051843126))) (node (node (lf 17043571204103) (lf 3288719377) (lf 52232775721031) (lf 3473729)) (node (lf 48930482233367) (lf 100617260679318) (lf 995415378645057692) (lf 3391859)) (node (lf 87971601793174) (lf 680003) (lf 130307900334283) (lf 119857237147676)) (node (lf 11342766217) (lf 7315628109) (lf 3227907) (lf 1876035))) (node (node (lf 13892968591) (lf 32439150206995) (lf 118211594469526) (lf 3408207)) (node (lf 1269787) (lf 101716906541208) (lf 106994141370980030466244642) (lf 3473789)) (node (lf 88521357631641) (lf 56630687948871) (lf 893033) (lf 126454441230366)) (node (lf 10994736881380184383522) (lf 12322848423038629232654) (lf 3359007) (lf 133055269191766)))) (node (node (node (lf 4765048839) (lf 15906218155) (lf 102158438020455122562727954) (lf 3244331)) (node (lf 46732801122323) (lf 7852204085) (lf 52232909905995) (lf 3244381)) (node (lf 981886983952629915) (lf 4094124077) (lf 1612345848116068390) (lf 9664503824)) (node (lf 1876149) (lf 15638012103) (lf 958579) (lf 11677769774))) (node (node (lf 1400975) (lf 97318524510375) (lf 14832804051) (lf 3506487)) (node (lf 47832447049751) (lf 1396146674501828646) (lf 6241869901) (lf 3359083)) (node (lf 18144022421519) (lf 103915929829532) (lf 860201) (lf 15369175064)) (node (lf 127005875364007) (lf 14698520779) (lf 206715166064696) (lf 113262180548666))) (node (node (lf 25840603750407) (lf 3288670225) (lf 47834326425623) (lf 3178821)) (node (lf 101715094462613) (lf 3825655849) (lf 6376054863) (lf 3375481)) (node (lf 1318945) (lf 11953940565911115726914) (lf 129758144512170) (lf 128653330300956)) (node (lf 15637815465) (lf 14832738445) (lf 3326211) (lf 117661569302606))) (node (node (lf 3288473615) (lf 63225610002451) (lf 5973401625) (lf 3293521)) (node (lf 50031738724379) (lf 33539064422427) (lf 133056612303075) (lf 3408255)) (node (lf 10805829785) (lf 98530627489893313900199942) (lf 202317388120112) (lf 12214255651)) (node (lf 12550774955) (lf 113813011087502) (lf 3522847) (lf 128657491050586)))) (node (node (node (lf 92919001391241) (lf 15906349229) (lf 133605361377491) (lf 3408175)) (node (lf 117108525703317) (lf 12685058227) (lf 12765570287955624935450) (lf 3318163)) (node (lf 103914654638221) (lf 4094124077) (lf 127008828350631) (lf 133050571571216)) (node (lf 56628003282983) (lf 15638012041) (lf 958549) (lf 133052584837166))) (node (node (lf 1663147) (lf 96768768688270) (lf 16443449557) (lf 3440955)) (node (lf 118208171548823) (lf 101717107957927) (lf 12839352759550854397980) (lf 3285391)) (node (lf 10551960966121102983190) (lf 3825606689) (lf 128108407095464) (lf 86871887822876)) (node (lf 1384489) (lf 15772278987) (lf 208914994790492) (lf 15369453626))) (node (node (lf 10671497359) (lf 97318524493969) (lf 12617996332616565440534) (lf 3293509)) (node (lf 119309428007061) (lf 3825655833) (lf 1810649) (lf 3473785)) (node (lf 18144022437905) (lf 1745101) (lf 1941613) (lf 100066161770526)) (node (lf 8560118009301034123400) (lf 5302214727) (lf 3482023) (lf 126457662455886))) (node (node (lf 720655664502898824) (lf 92487031319405306755432466) (lf 14564384981) (lf 3342675)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 893029) (lf 3539327)) (node (lf 10805813393) (lf 127008023060679) (lf 1666395641519816754) (lf 14362001443)) (node (lf 129205167055019) (lf 630801) (lf 3178789) (lf 15704342629))))) (node (node (node (node (node (lf 548883) (lf 133056342933606) (lf 548883) (lf 548883)) (lf 4094009387) (lf 63227757764691) (lf 3326245)) (node (lf 1812127763) (lf 102266796671155) (lf 14564368537) (lf 3178841)) (node (lf 12550643867) (lf 846779546229620890) (lf 2007269) (lf 95667175669776)) (node (lf 811043) (lf 1646665) (lf 133605898215603) (lf 16241279011))) (node (node (lf 109962438246537) (lf 26941189349391) (lf 5973385299) (lf 3277107)) (node (lf 47830836387863) (lf 16443187381) (lf 120960977617098) (lf 3342691)) (node (lf 8117414157133615939724) (lf 499757) (lf 127008761233574) (lf 100065759117336)) (node (lf 56628540137479) (lf 58829979639883) (lf 7852597337) (lf 119858981978166))) (node (node (lf 13758603405) (lf 3288719405) (lf 52232775721043) (lf 3375425)) (node (lf 117659959230615) (lf 101167352135846) (lf 121510733389981) (lf 3482023)) (node (lf 88521357582479) (lf 1441184869865881632) (lf 1630362445917470762) (lf 10469531676)) (node (lf 89464347826477860678582280) (lf 6241755211) (lf 3162371) (lf 14362001475))) (node (node (lf 113811198713999) (lf 1466419) (lf 118761685926086) (lf 3162443)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 63229100089443) (lf 3391869)) (node (lf 2214830097) (lf 47834058006599) (lf 130307833233612) (lf 119857371365406)) (node (lf 58827831894059) (lf 6375989263) (lf 3211543) (lf 15369683030)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 63228026183699) (lf 3326247)) (node (lf 5570256915) (lf 3825639475) (lf 52233044189259) (lf 3473755)) (node (lf 14698143899) (lf 102816283967642) (lf 56631493189671) (lf 113259361976336)) (node (lf 1876137) (lf 729161) (lf 1099011914909499570) (lf 113261375242286))) (node (node (lf 1400973) (lf 1360113478899417102) (lf 7852466261) (lf 3408183)) (node (lf 47832446984211) (lf 1499191) (lf 120410617757850) (lf 3457383)) (node (lf 18144022454295) (lf 103916332548268) (lf 7047274569) (lf 117657945423896)) (node (lf 100617059377319) (lf 129206509478091) (lf 206715971502168) (lf 128655075131446))) (node (node (lf 25840603766799) (lf 401455) (lf 52232775720983) (lf 3506497)) (node (lf 48932092911641) (lf 1515577) (lf 6376087639) (lf 3424627)) (node (lf 87971601793166) (lf 811075) (lf 130307900137643) (lf 10469810204)) (node (lf 15637749927) (lf 14832738507) (lf 3260675) (lf 15435874371))) (node (node (lf 113811198828687) (lf 63225878454323) (lf 1777753) (lf 3457359)) (node (lf 32437673631771) (lf 1531963) (lf 133606435250403) (lf 3539325)) (node (lf 88521357631633) (lf 47834057990151) (lf 7315726385) (lf 128653464518686)) (node (lf 102816082665643) (lf 13893189830) (lf 3408159) (lf 14630559834)))) (node (node (node (lf 13745036271623) (lf 12685025453) (lf 120410953392339) (lf 3309867)) (node (lf 29139004497941) (lf 7852236853) (lf 50033349713947) (lf 3293533)) (node (lf 1286173) (lf 4094124061) (lf 1612345298024710182) (lf 15369109520)) (node (lf 125356406571176) (lf 13490512009) (lf 7852679253) (lf 15369355310))) (node (node (lf 1663119) (lf 97318524477583) (lf 16443416787) (lf 3522871)) (node (lf 47832446984199) (lf 1396146674501828630) (lf 6241869853) (lf 3391851)) (node (lf 52229017165847) (lf 4094107697) (lf 128108608430249) (lf 126454038577176)) (node (lf 100067236446375) (lf 15772262603) (lf 7852630109) (lf 117660227125306))) (node (node (lf 43432789794823) (lf 401449) (lf 12617996333166656897094) (lf 3195205)) (node (lf 119307280507029) (lf 3825655833) (lf 6376054815) (lf 3408249)) (node (lf 18144022470681) (lf 1679561) (lf 129758144315562) (lf 133051376877596)) (node (lf 12416524425) (lf 15906480269) (lf 3350935) (lf 119860592590926))) (node (node (lf 79724190736521) (lf 63225878437907) (lf 5973385241) (lf 3162451)) (node (lf 32437673615379) (lf 32439015923739) (lf 1876069) (lf 3441023)) (node (lf 10805829777) (lf 98531217785703672605851654) (lf 1990771) (lf 12482723875)) (node (lf 129205167038635) (lf 647245) (lf 3178785) (lf 133055537627226)))) (node (node (node (lf 110511187435657) (lf 15906218125) (lf 119861130461395) (lf 3440943)) (node (lf 116560313385109) (lf 12148170901) (lf 12765570287405265141786) (lf 3514795)) (node (lf 121508719730837) (lf 4094124061) (lf 127558852821190) (lf 85772107743256)) (node (lf 56628540153895) (lf 1044953874296258696) (lf 958517) (lf 102266795671606))) (node (node (lf 909820593553129612) (lf 96768768655502) (lf 16443482325) (lf 3473723)) (node (lf 118209782161559) (lf 101717107957911) (lf 14832853205) (lf 3375473)) (node (lf 10551960966121102983182) (lf 175925887434800) (lf 1925227) (lf 10469269532)) (node (lf 3288670247) (lf 15772377291) (lf 208914994790460) (lf 126456320278586))) (node (node (lf 11745239183) (lf 97318457409704) (lf 119311441748167) (lf 3342661)) (node (lf 119309428007049) (lf 466997) (lf 1810593) (lf 3539321)) (node (lf 2214846489) (lf 1876173) (lf 893035) (lf 102265185058846)) (node (lf 1400875) (lf 6375989323) (lf 3514795) (lf 128656685744206))) (node (node (lf 792713258540826760) (lf 102816619602099) (lf 119311441764505) (lf 3359063)) (node (lf 10404369013426366930962) (lf 1414162721943142426) (lf 958565) (lf 83572547584016)) (node (lf 10805780625) (lf 127008023109831) (lf 1666395641519685682) (lf 14630469667)) (node (lf 15772016811) (lf 598033) (lf 3195173) (lf 15705350250))))) (node (node (node (node (node (lf 1161964990027153414) (lf 133056611369066) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 7315234859) (lf 63228026200147) (lf 3162407)) (node (lf 3422740499) (lf 133053122248883) (lf 14564270233) (lf 3342681)) (node (lf 14698127515) (lf 103366643826858) (lf 1892455) (lf 100065222246416)) (node (lf 10773348927599370633250) (lf 598087) (lf 134156727894226) (lf 100067235512366))) (node (node (lf 109962438312073) (lf 26941189316623) (lf 6241820755) (lf 3309875)) (node (lf 47832447000599) (lf 12685058197) (lf 990912328639266970) (lf 3359079)) (node (lf 8117414155484147122316) (lf 499741) (lf 1908841) (lf 102264782405656)) (node (lf 88858040197222780681601030) (lf 12175256455500821782594) (lf 7852597305) (lf 12214640694))) (node (node (lf 112710479126669) (lf 3288719401) (lf 48934106587207) (lf 3408193)) (node (lf 117659959279767) (lf 101167352135830) (lf 14832803997) (lf 3539313)) (node (lf 87421577519247) (lf 581699) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 11879653543) (lf 761933) (lf 3187075) (lf 14630469699))) (node (node (lf 11745353871) (lf 32439284441139) (lf 118761685926038) (lf 3244363)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 2214797329) (lf 56630151028807) (lf 130307833233580) (lf 10604027934)) (node (lf 10994520702001000833058) (lf 43435743043599) (lf 3424537) (lf 126458199326806)))) (node (node (node (lf 2617434119) (lf 11879686315) (lf 102157552558725185994768402) (lf 3424553)) (node (lf 5570453523) (lf 4094074931) (lf 51133398278219) (lf 3490139)) (node (lf 120409073901723) (lf 1548349) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 1482925) (lf 860233) (lf 133605831098546) (lf 117659421818926))) (node (node (lf 1663117) (lf 1360113478899384334) (lf 7852499029) (lf 3424567)) (node (lf 30238650327047) (lf 31339772796951) (lf 1810525) (lf 3506535)) (node (lf 18144022454287) (lf 103916332548252) (lf 7047274537) (lf 119856968712216)) (node (lf 127005338443943) (lf 13893214411) (lf 206715971502136) (lf 133053121708086))) (node (node (lf 43432789811215) (lf 3288719377) (lf 48934106488855) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 3825655861) (lf 6376087631) (lf 3539315)) (node (lf 87971601760398) (lf 598083) (lf 129207851638955) (lf 15369207836)) (node (lf 12416589993) (lf 15906480331) (lf 3285391) (lf 15704342595))) (node (node (lf 1187857) (lf 32439284424723) (lf 5973401685) (lf 3490127)) (node (lf 50029859676187) (lf 33539064487979) (lf 128658297356515) (lf 3359103)) (node (lf 10805829789) (lf 56630151012359) (lf 892977) (lf 133051511095326)) (node (lf 11745468587) (lf 13893189774) (lf 3473695) (lf 15369715802)))) (node (node (node (lf 22541666230281) (lf 11879686285) (lf 133605092925651) (lf 3326251)) (node (lf 46731190542357) (lf 93091568025198314593337364) (lf 12765570287955625001034) (lf 3342685)) (node (lf 51129505521691) (lf 499771) (lf 128108608643271) (lf 126453501706256)) (node (lf 1368103) (lf 15638143177) (lf 7852679221) (lf 126455514972206))) (node (node (lf 1400987) (lf 96218744414351) (lf 14295916693) (lf 3359035)) (node (lf 84023517546404981246148614) (lf 1396146674501730326) (lf 6241820701) (lf 3457387)) (node (lf 52229017165839) (lf 4094107681) (lf 128108541542600) (lf 128653061865496)) (node (lf 126455515512999) (lf 129207314800843) (lf 7852630077) (lf 119859250413626))) (node (node (lf 43433863667727) (lf 401425) (lf 12617996333166656897046) (lf 3227973)) (node (lf 119307280507017) (lf 466999) (lf 6375989279) (lf 3424633)) (node (lf 18144022470673) (lf 1745097) (lf 1062978719843958954) (lf 10603487262)) (node (lf 15637881001) (lf 1062970472097464460) (lf 3416479) (lf 13825253454))) (node (node (lf 97316511015049) (lf 92484965266054652776169490) (lf 5973286937) (lf 3195219)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 827491) (lf 3473791)) (node (lf 88521223381137) (lf 118211393167559) (lf 64329148424243) (lf 548899)) (node (lf 15772000427) (lf 647241) (lf 3293473) (lf 15435874405)))) (node (node (node (lf 110512261177481) (lf 8707709976289488486540) (lf 133055269994707) (lf 3457327)) (node (lf 116560313417877) (lf 16443154611) (lf 121510733439179) (lf 3162467)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 127558852821158) (lf 86871619387416)) (node (lf 30239724199943) (lf 1663051) (lf 7852433461) (lf 12214362166))) (node (node (lf 10537279629) (lf 96218677297294) (lf 14832803989) (lf 3506491)) (node (lf 118209782210711) (lf 101717107859607) (lf 14832853197) (lf 3408241)) (node (lf 10551960966121102950414) (lf 175925887434784) (lf 59930564976683) (lf 95667980976156)) (node (lf 3825541159) (lf 1053962173398221003) (lf 208914994659388) (lf 128655343566906))) (node (node (lf 13892722831) (lf 97318457409680) (lf 119311441748119) (lf 3162439)) (node (lf 6789122479188201341064) (lf 466985) (lf 1777825) (lf 3187075)) (node (lf 2214846481) (lf 1876181) (lf 893005) (lf 10603749406)) (node (lf 32438747504683) (lf 5302214671) (lf 3547567) (lf 133054732320846))) (node (node (lf 792721505079378060) (lf 133602945179827) (lf 14564384969) (lf 3424599)) (node (lf 10671595675) (lf 103916399648923) (lf 1876195) (lf 85771570872336)) (node (lf 319523) (lf 117661570236615) (lf 1666395090623021106) (lf 1876003)) (node (lf 15772115115) (lf 1513252360850833424) (lf 3227941) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c12404c41b08c9 0x143a405c257049a 0x119a406c347069a 0x14422c1c2c70b06) (w 0x8b2407c17f030a 0x1bc43534811809a 0x17ae37885ea9027 0x1b6430e48158c8a)) (q (w 0x206601983ee902f 0x20761d6881b8aaa 0x4ea40fc6f10c89 0x1941f7482181f2) (w 0x193e2ef864e9047 0x17c41a185dd0c99 0x209e0758308904b 0x1924414c6d90dad))) (q (q (w 0x1b5c36c86c09057 0x20b612b83428daf 0xd82417c4ed0a39 0x1bc430c48318906) (w 0x20d629485ac9067 0x20de3f880f90f79 0x177441cc6f90b85 0x20f609f883b8be2)) (q (w 0x20fe2f086ef0b85 0x1bc436948418da6 0x211637886ee9087 0x143c423c8130da5) (w 0x18da424c529106a 0x1a6c30146378de2 0x212e1a981870cb6 0xd0a426c8410b61)))) (q (q (q (w 0x1ab2427c5b11056 0x211436948518bb6 0x214e4208834908b 0x186242ac6d30b5d) (w 0x210c3154619903e 0x215e1db84a49087 0xfb242cc46307d9 0xb34163485b86c6)) (q (w 0x217e1be83ec90bb 0x1292430c1cd0a75 0xd41f848638836 0x219e37886bc90cb) (w 0x21941f648698dde 0x532436c37d10d7 0xc41f7486f8072 0xee4439c4ab10e3))) (q (q (w 0x21de1dd881a90eb 0x17ca43cc3ad07dd 0x7742a945f38bbe 0x21f60fd823e90f7) (w 0xc2a43fc1a10455 0xa0c163488183ba 0x221641986bc9107 0xd0a443c283060d)) (q (w 0xd8c1f84889849a 0x22361b184549117 0x223e19f83150e95 0x22463ac81fb0eb9) (w 0x8f2449c0a1058d 0x3e409e489580da 0xa4130821e912f 0x654019806b00be))))) (q (q (q (q (w 0x226e0eb82c49133 0x8b244ec1b10a46 0x5d40a7489f83ca 0x188e36f86229143) (w 0x228e0c382790bf6 0xaca452c0bf02a1 0x10ec2c348a785ae 0xcf2454c41708ce)) (q (w 0xa942d148ab862e 0x167418c85bc854b 0x9242998572915b 0x219e43386a6915f) (w 0x16cc458c6d70ae5 0x22d62ae85291167 0x22de11d80350aa9 0x1912413c30f104d))) (q (q (w 0x1b4432b48b98c6e 0x12ec1a986931177 0x22f60d9851e8d27 0x52a45fc0bb029d) (w 0x2ec3d148c18176 0x532461c14b0172 0x178437148c580da 0x19b6362866c918f)) (q (w 0x18ba337c69d0cdd 0x1b9c32348c98bb2 0x23361a088cb8dca 0x1a22467c4cd0ec9) (w 0x1b9c31c48d18de2 0x41408387b691a7 0x235e46886e291ab 0x170a46cc5d50cb9)))) (q (q (q (w 0x11f441848db8dea 0x1e4403687d49063 0x133c26987e091bb 0x23862ed861e91bf) (w 0x1f4a471c8330dc5 0x1d8a472c76109aa 0x239647284d709a6 0x239e3d184cd0f49)) (q (w 0x133c269810d0fc1 0x23ae378862a91d3 0x1912476c82b0b61 0x23c615b88ef91d6) (w 0x19f233fc6d90cfd 0x1b1437b48f38de2 0x187e2e1861f11eb 0x177c31048f7845e))) (q (q (w 0x7be0f7823a8c43 0xb2a47cc2d70f45 0x1b9c37248fb8366 0x17762ee85f091fb) (w 0x5322f8c81f0cf9 0x1b411d48ff80d2 0x9ec2e786249203 0x1f940ca45cf8c02)) (q (w 0x241632983529207 0x17560c385d50c09 0x8fa302c06b047d 0xee425549078062) (w 0x242e033814c9213 0x13fc486c5050b11 0xc2401b8306921f 0x244e019830c9223)))))) (q (q (q (q (q (w 0x42c48ac06702a1 0x24660fd8554922f 0x154a48dc06d02a1 0x1b9c345491d89da) (w 0x24861be83f0923f 0x17ba491c6ab0a25 0x176449145ef8cda 0x18be40b862e8bb3)) (q (w 0x205e3ac84d50f1d 0x1f92491c03507d9 0x1d62492c76909aa 0x1d8a493c78d09ae) (w 0x13443f048cf919e 0xfba467c8cf09aa 0xee42524929875e 0x24b60d985229257))) (q (q (w 0xec497c1b3047d 0xfc41f783831263 0x10243f8493380d6 0x1bba49bc805126b) (w 0x207e2e18341103e 0xc543a84939864e 0xc543e0493b8f7a 0xc9c39f493d8eaa)) (q (w 0x25062948512927f 0x1db2412c825027d 0x25163b7894389ca 0x161a4a3c29d013d) (w 0x8ea4a4c4ff0a0a 0x2536035894b83f2 0x1ef43b580ed0ea1 0x1be634e86f8929f)))) (q (q (q (w 0x13ca4a8c5db0d85 0x1aca4a9c0390aaa 0x255636986b38de2 0x255e18e81e505f5) (w 0x15ca4acc24b0685 0x1b643664885910a 0xb401980788d9b 0x25764aa85ae92b7)) (q (w 0xba24afc6f10d91 0xcfa4b0c189031e 0x25962df89639196 0x6843f84967864e) (w 0x1acc37149698f4a 0x18b24b6c54312d7 0xc1a4b7c6cb0dce 0x25ce0ee897184ca))) (q (q (w 0xc22463c8c70d91 0x1b524bac2990542 0x16bc2dd897791fa 0x25ee087814c92f3) (w 0xcfc4bec8b905f1 0x18be317823092ff 0x17ec4c0c6df0b89 0xc224c1c187000e)) (q (w 0x1b9c3654985861e 0x26264af86d2930f 0x25be2bd896f0569 0x18b42d8844d0569) (w 0x1b2c2f085d70da6 0x210c2d845d78d92 0x15f42288445056a 0x65c28a44458bae))))) (q (q (q (q (w 0x1b2c37386a888a3 0x8b430c83408baf 0x65c13282c28c5b 0x171c2e280068587) (w 0x171e1dc83ee8b8b 0x15f2364c8fd0d7d 0x1b9c30d46cb8b26 0xbea421c6390c37)) (q (w 0xb5c3c3498b9172 0x177e2ef8640931b 0x14524c7c0a102a1 0x13fc27849918342) (w 0x264e31b86e289e3 0x15624cac5db0c61 0xfba4cbc0370072 0xd42ac4999876e))) (q (q (w 0x164c222499b8066 0x267616b8342888b 0x192a4cfc5290b65 0x7ec11d45db8bb6) (w 0xd0c2ed86c29343 0x1b0e1f787d28bb7 0x8b24d1c2710afd 0xddc1f649a5910a)) (q (w 0xcfc47782b4934f 0x1ade36286b69353 0x85411d49ab8c7a 0x71c11d49ad8422) (w 0x26564ca86ac935f 0x1ad24d8c27105f1 0x26ac2a249b38dce 0x177c17b49ab85f6)))) (q (q (q (w 0x186e30d86b4936b 0x194c33ac6df0ce9 0x26de1a9840f0d6b 0xe9c32986df0cc9) (w 0x15742e0466586a6 0xddc23d83609373 0x11a24ddc46b08ce 0x12b24dec47f06ee)) (q (w 0x1b6435549bf8836 0x2216442822e9383 0xb1a4e1c4df0295 0x12aa4e2c1b70392) (w 0x12fc1b049c7897e 0x272e25f84a49393 0x273611d80370299 0xfba4e7c43906c1))) (q (q (w 0xe4423349d180da 0x27560c7826293a7 0x275e23d847f06c1 0xd824ecc18905d5) (w 0x18c40549db8866 0x277e25e89c893bb 0x97a4f0c4730b61 0xc3212fc2610312)) (q (w 0x13740a6426184ca 0x434256803513c7 0x279e47586bc93cb 0x278c4f4c03907dd) (w 0x144c4ca82b693d7 0x27b60fe823e932b 0x151a4b6c96d0b81 0x238c2e049ef8d6e))))))) (q (q (q (q (q (q (w 0x238e0f2855d045a 0xb2a4f8c1c9036d 0x133c3f749f3938a 0x1b8c2e049f58fb2) (w 0x260432949f78bc2 0x544c0c353000e 0x34404b80910032 0x260a00ac161019e)) (q (w 0x168a00cc26704de 0x16c0a640918552 0x1e9426787a0812f 0x1cac267872e819f) (w 0x27e6271858881a3 0x1f4a4fdc2830595 0x27f646f87d5099a 0x27fe3f284d30fb1))) (q (q (w 0xc3200ac3fb0029 0x134c3f44a018506 0x134c3864a038fba 0x134c3c74a058e1e) (w 0x6843cd4a078f1a 0xad415b8271100a 0xd0c32285e10c56 0x1e3c26687908bc3)) (q (w 0x1cb4266872e8c57 0x1e1c16a87229413 0xb540d087349417 0x282e15a82b91416) (w 0x28362ae84b50b81 0x16c507c1750299 0x13be27f84ee9423 0x53a509c39106fd)))) (q (q (q (w 0x106c2334a1580d2 0x286621e8586942f 0xd0250dc4190952 0xedc1f6497d92fa) (w 0x1e5c1b5878d143b 0x11aa50fc36309da 0x23bc1a149d393a6 0x173c0c34a21856a)) (q (w 0x90411d880a8b9f 0x12b41e684a89447 0x289e141858e944b 0x17b2514c51b09e1) (w 0x164c4264a2b8dce 0x28be48f86f2945b 0x2602518c5c3092e 0xe42524a338742))) (q (q (w 0xc9c19f4a358952 0x23b6476833e946f 0x1a2624b89f70d11 0x43c256854f0619) (w 0x28e62ae854293ef 0x1a2a51dc395004d 0x22ec338468b9456 0x109445dc3ff06a6)) (q (w 0x100c4c04a2b871a 0x12141b04a3d8816 0x3bc24d4a3f890e 0xaa41834a41874a) (w 0x3b409d4a43853e 0x1bf40ab871c948b 0x26be4d7823e82af 0x92438c03910e1))))) (q (q (q (q (w 0xb842d94a4783aa 0x5c40a74a498e46 0x27a64f4814c9497 0x15ca526c3ab07dd) (w 0x61c2958a4f84aa 0xd4c32d869b0c06 0x17042168295064a 0x14ae35e86e30b76)) (q (w 0xcfa528c2830b11 0xc842de83210526 0x293e2998a4e94a7 0x162a52ac1030299) (w 0xc2a52bc59104ca 0x7fc5004a59861e 0x297601f807a94b7 0x1cfa52fc1c7036d))) (q (q (w 0x16f425a830f024e 0x1be43404a618b76 0x298e22c86f98b86 0x170a532c83b1041) (w 0x1b9c3794a678de6 0x1bce2e186e58dca 0x19741a94a698b76 0x29ae37185bc8cbb)) (q (w 0xbac2ac85810589 0x15a40c481f7036e 0x168421d8467017a 0xfba0fbc35b0f2a) (w 0x23d43564a6d80d2 0x29be28788f58b86 0x1d642688a718a52 0x26ec23280bf06c6)))) (q (q (q (w 0x26ee3cb879513ae 0x26ea539c0bd0e45 0xd6c0fb858709c6 0x26ee438830a83ef) (w 0x1bc4369898d0b5d 0x1564271850f0d4e 0xd8c2b485290426 0x1e542c8843b08ca)) (q (w 0x16ca53ac79706b6 0x1e5c294850f108e 0x29e6034815094ef 0x170a53dc8cb0b81) (w 0x29c43cb4a7d8dee 0x29fe02f83ee94e3 0x29b43ac84d114e1 0x138c4eb846506c6))) (q (q (w 0x1e540fb8a750b0e 0xfb20fbc79106b6 0x7de0fb8a758706 0xd6c3ca89d708c9) (w 0x2a0e0a9814a9503 0x298a542c69d0d01 0x1b942e04a638166 0x12d439f4a878b86)) (q (w 0x2a2e2718a709513 0x138c5374a8d8b0e 0x15a429482130ab2 0x1e34267835b0f2a) (w 0x1384257852a951f 0xfe41fa870502fa 0x14a428786a70de2 0x11b43c987710f16)))))) (q (q (q (q (q (w 0x1e3c1b58a8e9523 0x7dc3c683811502 0x1bea0fbc7970f22 0xbf62e182fd0bbe) (w 0xc7417c89930b81 0x3ac13281110f12 0x10f42c581070e7e 0x7dc25684a5095e)) (q (w 0xeec1c041f78ab6 0x24fc4764a8188ca 0x2a4e3738a66951f 0xbc01c86f314c1) (w 0x16442ad87910c56 0x152c2c3843d0882 0x161c21d8a81077a 0x28da0fbc1f70a96))) (q (q (w 0x54c0a6454b8c9e 0x2a56328863494c3 0x2a5e2e182b50df6 0x2a5a54cc0350299) (w 0x138254dc0a705b6 0x21142d74a9d82fa 0x16f254fc98d0b86 0xbe2372c5c30dca)) (q (w 0xc1c3c44aa1863a 0x147c16081b49547 0x15a2552c4ed0a76 0xd6c2338aa50312) (w 0x161c2c7843b0f2a 0xdfa552c1f709da 0x14ec2ac851d0776 0x13b4553c1890426)))) (q (q (q (w 0x1e541ad8aa50ad2 0xe0423241f783ee 0x2aa62368464954b 0x170c26889dd0eb1) (w 0x1b1435e86f70ae6 0x143c35386ad0de2 0xcc2ac84e30a52 0xfb41f783630f2e)) (q (w 0x1ab614f85a28d4f 0x119c3c746c58f2a 0x16cc287846d06d6 0x1bc436c86d30d56) (w 0x2a5c37786f50142 0x14a43c3898d0b86 0x1d640b681248def 0x12d407580f90e7e))) (q (q (w 0x15cc2e082f91016 0x194435e86e30c82 0x170c37786fb0de2 0xa0c3c4832d062e) (w 0x138c29486f704fe 0xf5413286c50b0e 0x1a9c3c684cf0f2e 0xd841e783d10ac6)) (q (w 0x158e2ad81f70f2a 0x1b162948591153d 0x1b1437bc1b70589 0x162c15285a30316) (w 0x1a9c3c684cf0ac6 0xd843cb83cf0ab6 0x6da2b1c79503ee 0x1e42353c2c50316))))) (q (q (q (q (w 0xf3c2b186c5894a 0x1e540fb836107a2 0x161c356858e8ac7 0x158c4eec4ed0d5b) (w 0x2a8a0fbc79503ee 0x4ea2b1c30f062e 0x21042d94a9f8166 0x2a8e3c382db1083)) (q (w 0x2aae0be83f90e09 0x15cc26888690b85 0x17c034880b0eb2 0xb84420486987de) (w 0x2ab623684810e46 0xb84557c17d0e45 0x15cc2d98ab19016 0x11a2559c6bd0da6))) (q (q (w 0x2ade05f8ab58702 0x202c295817b1511 0x1af45598573071a 0x13842e186ef0de2) (w 0x21a43c684cf155a 0x1dc43c5841b0f22 0xf043cb85290f26 0x1a7c36f865290d3)) (q (w 0x166c2758a8986a6 0x1abc41a850f07ee 0x1a04378869d0da6 0xdac29484550cfa) (w 0x138455587228cfb 0x1abe23684730d03 0x29d43c68a070cfa 0xf3c1e888690f1e)))) (q (q (q (w 0x1e4c3b8878b0782 0x10042ad853d0aea 0x29d233ec79703ee 0xd8420b88698776) (w 0x2aae3ca867d03ee 0x2ab622a88f31565 0x156425a839f0d11 0x5e4271873f127e)) (q (w 0x11c423987231522 0x2aac3c6836b155a 0x14a427085690426 0x1e4420b862b0f1e) (w 0xd8421884330832 0x10043cb867d0f2a 0x143a33ec55b03ee 0x5f43824a918a52))) (q (q (w 0x2ab60e782c89557 0x12aa55cc1b10a3d 0xf4455dc559006e 0x2af620c8361079e) (w 0x1e4232bc65706a5 0xdfc28e4abd957a 0x1492560c527157f 0x18e2430c51d10c2)) (q (w 0x2a4e17d86399526 0x5443ac831701f2 0xcc0ff80370f12 0xf3c267855903ba) (w 0xdf423183610f1a 0x13b40fb8795082e 0x2b1615483089587 0x2b0c244841d03ed)))))))) (q (q (q (q (q (q (q (w 0x19f43ca84ed10c2 0xd6c5538568958f 0x13b44308ac3158e 0x1e5455e867d0f2a) (w 0x7de33e84ed03ee 0xeec33ec8190ab1 0x29d2553c4ed1033 0x2b0e1b08abd875a)) (q (w 0x1e444e5c3b11395 0x14e60e68538958f 0xd4a564c0f90935 0xb84391465b8cb6) (w 0x2b3626885c29597 0xb6c56688450b65 0x2b3e2718586908b 0x1ab427182e114ed))) (q (q (w 0x23643064a778f2a 0x166c17181a706a6 0x1aac41a85b30a22 0x1bd437886d90da6) (w 0x1d644228acd0dde 0x14a43c987710f16 0xb8e3ca86ad09c6 0x11ac17180bf1545)) (q (w 0x29dc1b1836706de 0x2b1c3cb8529099e 0x2a9423684810e46 0xf040fb881d0f1a) (w 0x29ba171c79506c2 0x1334561878d06d6 0x1ab427187970a52 0x2b1c171878f0f2a)))) (q (q (q (w 0xcfa171c79506c2 0xd4a306c2e102c6 0x2a0440d46b58d6a 0x1a3e34e868e9037) (w 0xad234ec1110959 0x2a042a8481d8166 0x23664298796908b 0x281c537c47b1549)) (q (w 0x1e5c1b58a7094ef 0x16ca551c78f1503 0x1e1c4c682b5089e 0x7741dd8554958f) (w 0xa0c3c4831705ee 0x1b4c31a8641158e 0x1bbc37d86f10ca2 0x1e5c53885290b86))) (q (q (w 0x21a43c6463584ca 0x19062c384e31546 0x154c328c03b0aa1 0x1e341b58a8b1547) (w 0x12cc2dd4ac78f2e 0x1b8c32983530abe 0x1bbc34f86f10dbe 0x23642e184eb08e2)) (q (w 0x1e4c3b8878b0c6a 0x52a31ac53d0aea 0x65c16246538216 0x16bc28882cd131a) (w 0x1bc436c86d30d56 0x138c2e186ef0dea 0x14a456386350b1e 0x16443cb842303ee))))) (q (q (q (q (w 0x18d63c7864105c6 0x211231cc63905f1 0x2a2c2c745818b02 0x11941b18a8d0b02) (w 0x160617181f708f6 0x18d2355ca910f2d 0xb8453945818b02 0xdac5464635931a)) (q (w 0x1e5c25e88570f1a 0xfe455584e08ddf 0x11cc1708a8e8de3 0x1c14391815302f6) (w 0x1e341fc86f109c2 0x19042c8843d10ae 0x1e3c2c0879105c6 0x190421d86ee8c83))) (q (q (w 0x16043c882e30f1e 0x12f442b8aa48c83 0x16043c8864108f6 0x12f442b458185c6) (w 0x11ec40d46418c56 0x7dc2c08a770c82 0x3ac24c42e385c6 0x170c51784988b03)) (q (w 0x247427686508c83 0xb8e0fb82e30ca3 0x1942377c37d08c9 0x65c28846f583ee) (w 0x2116018814e9037 0x4f2517c2e111d9 0xb541a14a73809e 0x7dc2c28aa2951b)))) (q (q (q (w 0x219453a4a8f85c6 0x2a043c68a7106c6 0x1624271862b0f1e 0x1e541b08435151e) (w 0x72c013486585c6 0xa9628282a4951f 0x14da2d1c5050b45 0x140429d45378a02)) (q (w 0x15a628185688a77 0x159a2b2c5030ac9 0x10f404845678a06 0x7a60c081e88123) (w 0xe9a1d4c3490751 0x6040f543a78692 0x9ee0c1827a83d7 0x9da13cc18304f1))) (q (q (w 0x5fc0d342778306 0x104e1a58412834f 0x1042207c34b081d 0x6040f344118696) (w 0x6ae0bf81aa83cf 0xdd20d4c17f0351 0xd1c1b94375868e 0x13a60c284e886e7)) (q (w 0x13aa273c18509cd 0x134441044eb830a 0x27b603389ec9043 0x27aa451c1831145) (w 0xd2c51549eb80d2 0x28ce1a48a329457 0x1a51ec34b1479 0x174c00345d18ba2)))))) (q (q (q (q (q (w 0x17262e480068ba7 0x1a2e5c5cb000d 0x17ec0c340078b9a 0x17ee2fe81868b9b) (w 0x61a2fec5ff030d 0x180c0c345ff8c02 0x71630781c4830f 0xd4a14bc629052d)) (q (w 0x19641a946018caa 0x136634c84d886a7 0xa5a2e1c6fb0b85 0x1b642f342978dce) (w 0x71636c81c48bcf 0x197a301c6df0d3d 0x1b7c303460f8dbe 0x184636f86108c0f))) (q (q (w 0x1722314c6e10ced 0x1b842fd45c98dc2 0x180637086008bf7 0x17f22e5c6d10b95) (w 0x1b4432b45fd8da2 0x195e35d86a08cab 0x17fa003c6bb000d 0x1aec1a945ff8d76)) (q (w 0x17de34d85f686a7 0x1a5232cc69b0ce5 0x1a6c2e8465f8d36 0x196e34d865a8ba3) (w 0x185a2fcc6430bf1 0x190c2e946178c86 0x13a61a684e88ba7 0x13aa273c34d09cd)))) (q (q (q (w 0x13dc27444eb869a 0x139e27b84e689d3 0x13ca275c4f709d5 0x141404844f389fe) (w 0x190e26a8a9e8123 0x298a339c03712a5 0x1064432467789aa 0x1e541718361082e)) (q (w 0x11c4237865a8d2b 0x19fc35184550d33 0x1e4c53888db09d6 0x100429e85750f16) (w 0xdac17186950782 0x18ac3c78ac30f1a 0x1a541ad87970f2a 0x1d641d68a6c8d37))) (q (q (w 0x1a7e26784d10f1a 0x1a862c283b50aa1 0x126439f80f11465 0x1e4c25784c9092e) (w 0x16e429546bb8ee2 0x13840a9833f0b6e 0x16cc2d7842d0d76 0xd9c1b784690c6a)) (q (w 0x16242718a7106c6 0x1dc43c587930d42 0x20fc29483c10802 0x170c3278a67123e) (w 0x1e5c34f88db1052 0x11b42408a4886df 0xeb442d8a708a57 0xdbc2c4878d09c6))))) (q (q (q (q (w 0x236c414852b0d42 0xdbe34f87970a52 0x16bc31a85831319 0x14ac1b78591054a) (w 0x1e5c29488db1052 0xb8c34f81f706b6 0xdbe3c8869b0d2a 0x127422d813907d5)) (q (w 0x29f448f867f0cda 0x1542295ca6711b6 0x287c50383b11516 0xec43c78ac30aa2) (w 0x7dc3ca836f0836 0x1bd434a835b05c6 0x1a560798aa086df 0x16f434dc3350b5d))) (q (q (w 0x254447e86d30ae6 0x1a7e53e8a67107e 0x1e1c36e8a951415 0x18d405f80bb0b5e) (w 0x134445487590142 0x14a42ae869f0c56 0x163c2c382650b22 0x1e541b0879709de)) (q (w 0x1a861b787990f22 0x15cc2398aaf1015 0x20fc27089511566 0x18ac2ae852914fa) (w 0x10cc20b84310f1e 0xdbc3cc87970d42 0x28d2350c79506c2 0xd843508419097a)))) (q (q (q (w 0xc5419f46a18f2a 0x1b461708a368d77 0xd0a36cc38d1095 0x20fc32246df85c2) (w 0x16fc41384988dc3 0x20fc53386e3123e 0x1bd617985468dcf 0xb2237dc5d10c4d)) (q (w 0xb344c68635032e 0xe341c385b30a26 0x9542ea841d0cba 0x16742cd857304a2) (w 0x1a7c35e86d310a2 0x1e2c3c9883f14fa 0x24a2432c5290ee2 0x13443c6875900d2))) (q (q (w 0x1ab42ae8865099e 0x1e5c27787950f22 0xf041ad836f0f32 0xecc25548658d42) (w 0x94412a81869153 0x2acc2ce85730d32 0x1e4c41f869f0d7a 0x29d2494c7710f16)) (q (w 0x11b422a49538756 0x20e44948a8509c2 0x254c3c68a0706d6 0x100420d85290f1e) (w 0x219425f86ad0aba 0x1e54350835b0782 0xdbc3cc879709de 0x21962198a188d43))))))) (q (q (q (q (q (q (w 0x10d62c484350b1d 0x1e324c6c0eb0299 0x1adc53e4a198dde 0x1e42524c7991472) (w 0x281c2678417146a 0x105c3154a638f1a 0xe944b64a9f8832 0x21943c8893f09c6)) (q (w 0x157425784bd098e 0x1644293869e9543 0x29242718587157e 0x147a555c7990aba) (w 0x1a7c3c385270582 0x164413280a1152e 0x292427184350b0e 0xe9455584670c6a))) (q (q (w 0x2a842ae8a350f22 0x1a843ca83610f1a 0x2922559c36f0f32 0xdfc4304ac389c6) (w 0x105c3c883a51586 0x1a843c687950832 0x2aaa563c36f0f32 0x2acc3c8847b074a)) (q (w 0x1e345508ac7146a 0xd84350836f0f32 0x24fc5434aab8f2a 0x2b1e25784c71567) (w 0x4fc05880ab0ba5 0x2b340348758959b 0x24a402485310cba 0x1e4c1cf83a307de)))) (q (q (q (w 0x177421187710f16 0x2b360a9855d1072 0x14cc568c3250ba9 0x1a942c8869f0b7a) (w 0x138c274858714a6 0x19142ba87710f26 0x1b12529c83f0dc6 0x294c524839f159a)) (q (w 0x1bbc3c784e102a6 0x1e642ae8ac70a0e 0x1d640588a3c8d8b 0x14c41d1845508b2) (w 0x16cc3c8836300d2 0x19fc25283ed07de 0x20fc46d839f0da6 0x161c17084e31492))) (q (q (w 0x121421d878f0e46 0x2b1c362846d08f6 0x1e642ae87710f26 0x2b1e1cf83ee8d8b) (w 0x158c2de85a7067d 0x15141d181dd1252 0x157427185851586 0x1adc41f86e30c8a)) (q (w 0x24a60a9879914fa 0x2b36405893f0681 0x11cc391817d02f2 0x24a4430836308aa) (w 0x191433f84e102a6 0x1e443c7883f11b6 0x106421984170862 0x1a8455586c50802))))) (q (q (q (q (w 0x1b161b7879506c2 0x1e643c68aa114c5 0x12f4377862a9253 0x24ac3154a638872) (w 0x2a8423d86ee9543 0x1b1454f892914c6 0x1e541b086a106de 0x170446b849a8d8b)) (q (w 0x24a618e84b501e6 0x298e1b683651301 0x2a7e29985311095 0x2b3a520c4b51481) (w 0x1a44904aa18802 0x12bc2648ab29557 0x24fc25a8a869567 0x1b841a14acf8e7e))) (q (q (w 0x202c56ac2e115a7 0x2b5e0bc817b0e46 0xd02567c153159e 0x2b3c2704ad994f6) (w 0x1e64362855d1566 0x138c5604ab386de 0x494153809c9583 0x244256dc121159f)) (q (w 0x1b242de4add8552 0x12d41938a868d93 0x1e240ee89ba95bf 0x138c18783170a8a) (w 0x100424786ad0b82 0x1e341f6836308aa 0x26ee3ca839f074a 0x1ab443084011119)))) (q (q (q (w 0x26ec51c8ae189c6 0x20e44d988fd150a 0x15743ca878f14ce 0xe9442f878c9377) (w 0x11744304ae3873e 0x1e5452484e314a6 0x5743cc855d0a0e 0x2b6a529c79915c6)) (q (w 0x137c1ad8ae3808a 0x2b9607f848109b6 0x1c8c5728a530eb1 0x2b7c39f89bb0902) (w 0x11b4362835b0d42 0xdbc3cc855d1566 0xd0c41585b29377 0x2ace2e9867a94a7))) (q (q (w 0x148a56fc4010b15 0xd8c2938ae5832e 0xc8c16f898295cf 0xd0c00480ab063e) (w 0x191409e813b0682 0x202c41c883f0bba 0xc8e13289f8863f 0x1e644fcc55d150d)) (q (w 0x2176132885c950f 0x13a41fb83a70a85 0x175435286690cba 0xb7c16e84b704a2) (w 0x24fc51b85c10682 0x1dc43c587930e7e 0xf6c2a14ae98aba 0xfb4430878d09c6)))))) (q (q (q (q (q (w 0x1294200845506c6 0x2922575c55d0f2a 0x1e54575839f15c2 0x2a1453389b30f1e) (w 0x2ba2570c7991072 0x1384391815302f2 0x1914570846d08e6 0x299c41f89b311fa)) (q (w 0x1a8428385750f1e 0x1e4425f83c106b6 0xdbc3cc86c51376 0xc5c084878895c3) (w 0x2ba651b833f0e7e 0x57439f81030eb1 0x2ba61708ae902c6 0x1294356839f1585))) (q (q (w 0xdbc3ca8ae10836 0x26ec3c884bf06b6 0x10bc425436f8d8a 0x1e3455587589377) (w 0x1e4431584cf09a2 0x281c1d58a6c9557 0xecc25243ab902e 0xeac575c41b15c3)) (q (w 0x1b141b78aab097e 0x177409d436f8d42 0x103451943ab9072 0x1a8637985be881b) (w 0x131c25786c5927e 0x1e541b0879b0b26 0x27ac3ac4aab86de 0x10cc5558a7709a2)))) (q (q (q (w 0x1e541b084bd0f22 0x2bb6327833e94ef 0x2862577c8d70931 0x28663c8862b099e) (w 0x10cc21c8a771556 0x29de3ca8361097a 0x1a262ae83a50d11 0x16fa555c6e1067d)) (q (w 0x2bbe18e80f315de 0xd16376864f0689 0x2bc601a838307e1 0x16fc34a85770931) (w 0x261c132857c8d2b 0xd0a373ca670dce 0xb8405284570be2 0x202c391875908e6))) (q (q (w 0x54c0bd817902de 0x2bce2ad85508be3 0x16fa57aca7709c1 0x164c25a8327119a) (w 0x84c2b185bc95ef 0x138c551855b0ad2 0x158e2be857904ca 0x15a257cc16515ed)) (q (w 0x2bf62ac8afb8426 0x1b443914aff8aa2 0x202c376817d0c9e 0x12d41938af70b7e) (w 0x1cfa368c1530b26 0x2bd40a986d115ae 0x1e5a56bc36f0f36 0x9944494abf957e))))) (q (q (q (q (w 0xb2c43089f095ef 0x9942718787058e 0x15e405080a706c6 0x257c22b84550afa) (w 0x164c2d886d311e6 0x1214391846d05c2 0x2b5c23d878f0812 0xdbc3cd879506c2)) (q (w 0x2b5e1b28a3293e3 0x2b062bc8ac10b59 0x12aa54cca990955 0x255451c4b01876e) (w 0x25562c984e5106a 0x1cfa581c6e115d1 0x5cc0bc8759063e 0x54c3b8878b0f26))) (q (q (w 0x2c1601c84a8863f 0x1a02583c4151469 0x24e2340c4a91606 0x17c439f8a371562) (w 0x20fc32286810802 0x5f418f468182a6 0x12a40758b030e46 0x1e642ae86e4863f)) (q (w 0x21c425583b70dcb 0xc7c20085f1127e 0x1e3c57a86810f1a 0x1e541b08593160e) (w 0x1e441b7879b14ee 0x2c0c254431f93e2 0x10c424287230d03 0xd844f88791063e)))) (q (q (q (w 0x1e6218fca770f2a 0x1aac27283ef0776 0x1a42d786d31026 0x119c1b186350b26) (w 0x28643cb852908ca 0x1e3426887590c56 0x22fa242c791099e 0xe41f9463582e6)) (q (w 0x1a40a6814f08c6 0x5bc368873e8d57 0x1e343ac84850d56 0x1e4431584cf09a2) (w 0x1aae03485c6890b 0x12145838817140e 0x24ac50344858f36 0x121423d84310c56))) (q (q (w 0x1e541b0836f063e 0x12d4577431f94ee 0x15842af884a890b 0xb8418b88ec8da3) (w 0x24ae1938a2e917f 0x2bfa4f8c4090f1d 0x10042334a19876e 0x12d40798694945f)) (q (w 0xc9c4668a0c8d2b 0x3bc25a8498919b 0x202c36f8722941b 0x1b7e0bd815302f2) (w 0x3ac53bc2650611 0x1b344148ac09563 0x1042560c8d911b6 0xe9451846b58d6a))))))))) (q (q (q (q (q (q (q (q (w 0x2bbe0cb851e9463 0x125a57ac0bb08cd 0x77448e4b038802 0x2c2647e85ba960f) (w 0x1192585c55d0b75 0x138c2bd4b0d8842 0x2c4605d8468961f 0x11a2589c4ed0aa1)) (q (w 0xef42554b15817a 0x9da58cc107162f 0x9945874b1b855e 0x2c7601a84aa961f) (w 0x99415782c70f0d 0x2c7e16680a10afa 0x15ec2bc808f081d 0x28d2591c95f1643))) (q (q (w 0xd8c2344b258836 0xf2c1e28542964f 0x2c7e58f84569653 0x1192595c03100f5) (w 0xd5c1714b2d86f6 0x2c2a171c79513ba 0x41c4df4b2f8b26 0x2cce087814a9663)) (q (w 0x39259ac111162d 0xd542b44947928e 0x2c4c2ac81f70426 0xef455d41f789da) (w 0x14941c9851e966f 0x168c15286a69673 0x2cf615485a29677 0x2cfe185829b050d)))) (q (q (q (w 0x99415a4b41861a 0x2d16082830a9687 0x19141a14b4783fe 0xd6c20f89ca9693) (w 0x1c8c51f86f09697 0x1a82340c7950d02 0x12bc260873f063a 0x2c7c4264b4d8b26)) (q (w 0x236c33f86cd0d5e 0x2d2c5a686810802 0x1a063cd85930f1e 0x2b04357c46d09c1) (w 0x10242c983d90be2 0x158a2f8c78f0f22 0x236c53386cd11fa 0x10242c985f106aa))) (q (q (w 0x158e39f878f0f22 0x1e442048593090a 0xbc42df45f18f1e 0x247c47e857d0932) (w 0x2b0646d8a670d9a 0x1e4420485f1095e 0x1e6c2c9878f0d02 0x157418b85bc8be3)) (q (w 0x299c47e879b0b26 0x17c63c485f10f32 0x13b429383630a39 0x109c46c85ad08aa) (w 0x16fc2af869308de 0xe143c587930b7a 0xfd4349468186de 0xe143c58793163f))))) (q (q (q (q (w 0x22aa5a6c48906de 0x16ba5a7c25505be 0xb7419e8b518ada 0x157c25b865d0baa) (w 0x16f42df86810ac2 0xe143b8878b0f26 0x169c2b9468186de 0x19742ea82511156)) (q (w 0x1b442e08b4d0972 0x2d3c340859d0b36 0x20a447e8951062e 0x299c53e864f0cfe) (w 0x1e2c3c985c311b6 0xdbc1c2878f0ee2 0x45c1a046818912 0x17540f1825105f6))) (q (q (w 0x10bc1fa86930cba 0xc5c5a78a870b7a 0x177c47e855d115a 0x1e642e18a670c9e) (w 0x1dc43c587930d02 0x17c4244836f070a 0xc5c40f46818f12 0x2d4e20086ac969b)) (q (w 0xb8c581c39f1605 0x6f42ea4b5583ee 0x15a445685730402 0x144c3528aa30ab6) (w 0xdac29484e309d6 0x14f45aa87971502 0x1e243c787710f26 0x17c41b783550aea)))) (q (q (q (w 0x236c4e086810f22 0x254453388fd123e 0x1bd424d4b5794fa 0x1e6454383a50aba) (w 0x1a043c8878916ae 0x1bd653389b3123e 0x13ac540841d05c5 0xd5c2ba878f0a7a)) (q (w 0x1e4c258865b0d46 0x1e4437a84b30f16 0x17c41b783850d02 0x151c0f1818685c7) (w 0x1e641d2855d115a 0x1e243b88b4f05c6 0x23f44d985c30c9e 0x1e4c258865b14ce))) (q (q (w 0x1e4437a84b30f16 0x17c41b783850d02 0x17c62718b5285c7 0x1152340c0b11465) (w 0x14a455f46f586d6 0x13cc2ae869f0a4e 0x2a063cd85930f32 0x1b9c25784b50ac5)) (q (w 0x2a045a587910812 0xb8c3c783d9063e 0x28b22b1c79b0b26 0x11b42438a819596) (w 0x1cfc4058938957f 0x2b2e0a9817902fa 0x2d4e23982e11459 0x1c8c5658abf09c1)))))) (q (q (q (q (q (w 0x16fa565c78f16a6 0x2b2c25784c1127e 0x1e6c2c98a6711fa 0x12bc3784acb8ac6) (w 0x2b2c3c884090dce 0x158c55f8b530e46 0xb8c3c7879b0b26 0x1cfc49f860c8ac7)) (q (w 0x1cfc0b28acc8c1b 0x183455746f18e0a 0x180c27446f18de2 0xc941d285cd1492) (w 0x1b445aa85c10f32 0x14cc2ce859b0f2e 0xb842d9884d0a52 0x1e4c23684870e46))) (q (q (w 0x236c41487710f16 0x15d453388fd123e 0x1472524c36f070a 0xe7c3cb882f1586) (w 0x2ba42d984ab0a52 0xe441cb872305c2 0x2abe1b7846d090e 0x196c19e8251030d)) (q (w 0x12c42dc85330b3a 0x29242d9884d0966 0x2abc391879105c2 0x1e4c270846d090e) (w 0x170c32787710f16 0xdbc1c288db1052 0xb7c12a833c8b73 0x16fc2ce859b0da2)))) (q (q (q (w 0x17c451c4a498b82 0x299c4d983a51462 0x17c45a387988be3 0xc3c49f84c10f22) (w 0x1e4c3ca84af1492 0x170c32787710f16 0xd5c1718a6711fa 0xb8e2b1836f070a)) (q (w 0x16e4378c6df0de1 0x170c327856305c6 0x164c20486e685c7 0x7dc24f89dc8ac7) (w 0xe5c27041f78f2a 0x1b9e24084e08b73 0x2a0623684811501 0x2a04557c6f109c1))) (q (q (w 0x1e6c17185c30c9e 0x12bc26086c4957f 0x1b163cd8593157e 0x2c32557c64f155d) (w 0x2a8a561c35706f6 0x132418f8ac309e2 0x16ec3cc893f0ab6 0x2a0447e8b2f0b7e)) (q (w 0x1b1455f84af14ce 0x1b16171879b0b26 0x1bc627086e10de1 0xb8c362836f08fe) (w 0xd8c1bd8a8a957f 0x1e5420d88090d5a 0x2a2e1b7847f06ae 0xc3c18b8b470f11))))) (q (q (q (q (w 0x193c47e87991492 0x1e542e18a670be2 0xe143b8878b0f26 0xd541ab84cb095e) (w 0x2afc1b78a8b0f22 0x2442171c2e30d8a 0x139c2bc45f18506 0x2a2e14182c48d8b)) (q (w 0xd8255fc1dd05ed 0x2bea261c4c50986 0x2b2e2a8855907a2 0x2b362fe861303d1) (w 0xa22574c1b50a3d 0x2bee16582c90532 0xcfa5a9c41f0949 0xc5c1a04b55862e))) (q (q (w 0x173430881e696af 0x236c366857883cf 0x2d6e027882496b3 0xbea579c39f15e5) (w 0xd6c18f4b5d83d2 0x101c2064b5f86ae 0x1bd620486f4881b 0x1bd25b0c0eb0295)) (q (w 0x117c16346f58df2 0x2d96050846a96c7 0xc225b3ca8909d1 0x21442874b698506) (w 0x2a242754b6b89c6 0x2db620e85869513 0x17325b7c21900f9 0xfb25b8c4eb0c06)))) (q (q (q (w 0xe7c42d4b73875a 0x1a5618e869496eb 0x2dde031816d0299 0x234422a8b75092d) (w 0xd6c5a94b7991e6 0x14725bdca191596 0x18c0a64b7d86fa 0xfb41c88a7496ff)) (q (w 0x2e0e1dc83ec9703 0x2dea5c2c0ff0299 0x130c2554b7b876e 0x2e261dd885e970f) (w 0x2e2e1ab83771619 0x21ca5c6c4f11031 0xee442f4873876e 0x2e462c985be971f))) (q (q (w 0x1752330c6010cc1 0x14425c9c25104aa 0x4fa297c52f033a 0x10245bc4b958166) (w 0x2e5e14688a296f3 0xfba5ccc1b70591 0xf344e74b9b8776 0x2e7e2938522973b)) (q (w 0x296a1d3c3a71471 0x17c5cd4ba18222 0x2e9622e83ec9747 0x21aa55ec3551579) (w 0x2e41634ba786ee 0xfce1cf83f29753 0x276a5d5c5910b15 0x2b043c449db879a))))))) (q (q (q (q (q (q (w 0x189413b45638ac6 0x2b0613285888f13 0x21825d6c2711351 0xfc25d7c51d072e) (w 0x71c0da4bb180be 0x2ed620484569767 0xe7c1be89f10939 0x1e3a4f8c3ef07e2)) (q (w 0xd8c1be849108aa 0x1a3c54283f113e2 0x27c64188b108923 0x1e62588c40908a9) (w 0x2de41d686e3165e 0xdf41c8878f063e 0x17c23683f107de 0x1384236859311b2))) (q (q (w 0x2de6171878d02f6 0x1e6c1b783911761 0x1e340bd84e116f2 0x20e25bcc79105c6) (w 0x1e6c2c988d90922 0x1e341f8839106de 0x23b2248c46d05c6 0x17c2484bb18b26)) (q (w 0x5ec270879116f2 0xc7a248c2e30f1a 0x17c1f88a4d0722 0x1e340bd84e10922) (w 0x1b8c524449185c6 0x2de641f8645149b 0x157c2db8a2b11b1 0x1a3c2b98a49092e)))) (q (q (q (w 0x90432286bd0dc6 0x204294883f1072 0xde41ca839f0f2e 0x1e2c3c983f107de) (w 0x1bc171878d0ee2 0xc7c3c8805f070a 0x124425784c90982 0x1246171878d02f6)) (q (w 0x21841f683ad09e5 0x1be4588477186aa 0x1be62ba877106c6 0x1c8c0b382e1109d) (w 0x2a043c786f9147e 0xb8c3c6846d11b2 0x158a37cc5930f2a 0x2e2c3c784090b26))) (q (q (w 0x138425784c9063e 0xb8c3c685750df2 0x158e3c8880b0e0a 0x121c391816715a9) (w 0xb8c435878c8df3 0x138c20e86ac8ee3 0x1dc41b1837914e2 0x158c3cd836f174e)) (q (w 0x1e54171878d16be 0x1b8436f45638922 0x1e3a2b1c5630ee3 0x14742368427111a) (w 0x13841e386931502 0x14c436f8b2f0f2e 0x1b8c54285270a52 0x20fc41c869f0c8a))))) (q (q (q (q (w 0x1e4c2ba859309e6 0x1e642ae81150f16 0x1be43b884e08dbf 0x21cc36f879b06de) (w 0x202c2b184890982 0xb8c3c684910e0a 0x1e4425a86a08923 0x164c248893f0e7e)) (q (w 0xc7c1bc84f08ac7 0xedc25f83ed1596 0x164c2b186e510e6 0xb8c3c68575127e) (w 0x287c538431f8922 0x7de0fb8a1909c6 0x121c39186e10c19 0xc7c3cd836f0922))) (q (q (w 0x2d7c26586f08ac7 0xc7c3cd836f06aa 0x2022306c5630922 0x7dc43946a186ee) (w 0x1a843c7835516be 0x1e6c1b785630c1a 0x7de171878d063e 0x2a1c2e184af155d)) (q (w 0x124449f856303ee 0xb8e13282c483ef 0x144218fc0b9029d 0x1512248c19709c6) (w 0x74c29d456383ba 0x166c368460d872e 0x3cc24c46df8b3a 0x1bc627688608dcb)))) (q (q (q (w 0x1be62d1818f0ad1 0x15523b8c3170f39 0x7e4185479583fa 0x21ce02d8b84909f) (w 0x156c2ae85550f59 0x23660ee822c911b 0x1c1a49fc48108d1 0x28ae3d08a1f87f2)) (q (w 0x1e82538c315103d 0x2844383806907f2 0x7ec1864a818062 0x2abe2768558950f) (w 0x1c9405d88e714cd 0x23f43278b5702c6 0x12d444685c10dda 0x1e743a087a5062e))) (q (q (w 0x3fc01b8039021a 0xac03f48e78216 0x2ede18e85c095ab 0x50c473824115a9) (w 0x1c1c45087071502 0x14cc36848e79502 0x267c3d54ad58a62 0x223453d8b569773)) (q (w 0x42c01b80390f3a 0x1e9425a88e704ae 0x3fc3a08327021a 0x3fc0b28740911b) (w 0x542446c8e7111a 0x7fc18648e7818a 0x1eb446687a49777 0x1e841f78b9b0772)))))) (q (q (q (q (q (w 0x1c1c3a0825707f2 0x5340a9817502de 0xfba446ca81111a 0xca40ca48cd80d6) (w 0x3d42e94a818656 0xb74190833e977b 0xcfc14985be977f 0x91c2e64bc18642)) (q (w 0x3dc2e84bc38486 0x13242638360978b 0x90c1238186978f 0x2f2e1d688229793) (w 0x2f36185829b0619 0x1d025e7c7a90329 0x2eca5e8c4c9064e 0x10c42c34bb3846a))) (q (q (w 0x10725e9c4ed0876 0x6e411f4bd58862 0x15d45144bd7935e 0x10e621c89c897b3) (w 0x4044e4c16f0299 0x2f7603683f097b7 0x1ec03f81d11475 0x2f86032823c97bf)) (q (w 0x934529c52914a5 0x16cc423851297c7 0x2c4c2768afc908f 0x2a865508a3895fb) (w 0x8fa5f2c1af0471 0x264c4dc4be7832e 0x8ba4abc31d12ae 0x27042884993832e)))) (q (q (q (w 0x2fae138857a97d3 0x15e22ebc5d70af1 0x15124c4c8351312 0x1adc2b985110446) (w 0xd02111c95110a2 0x26a24c5c3151316 0xa6c19949a985aa 0x27425f7c21517db)) (q (w 0xb545104bf18772 0x2fce47883429443 0x163c2c3829f0509 0x2fde01b823e97eb) (w 0xb54478c8f1067d 0x4340a64bf9862a 0x119c1c8838097f7 0x106c2c74bfd88d6))) (q (q (w 0x161c14f858e97ff 0x8144c1429f8836 0xa7c142858e9803 0x7e45a0429f8836) (w 0x301603388a49807 0x23c2603c1b30591 0xc243da48f185ae 0x2f5a604c30f062e)) (q (w 0xfc41f7837d0076 0x303616a8bf29817 0x147429281cd0369 0x30460f2822a981f) (w 0x304e18a81650681 0x15a260ac1671059 0x210c17b4c1787a2 0xe5c2914c19845a))))) (q (q (q (q (w 0x30761be85249837 0x15fa60fc37d181d 0xa241634c218802 0x2bec0db818b0392) (w 0x68c0cd89829847 0x309e2728578984b 0x15f2614c24f0e11 0x156c2aa4c2b84e2)) (q (w 0x30be30885cc985b 0x19861a3866106e5 0x8aa618c9870af9 0x9c41594c338c42) (w 0x14045be87f8986b 0x9345464c3789fe 0x30e622e83f0951b 0x260a30cc6190455))) (q (q (w 0x148a61dc34d09ee 0x11841f84c3d86fa 0x31061bd8c0e987f 0x310e109821d0079) (w 0x2c9a622c21b0ad1 0x164c2d74b2788da 0x31262938572988f 0xc32625c37b08d1)) (q (w 0x1914132883311b2 0x23661268a8d1442 0x2a3620f84330955 0x9c42224c4d8d3a) (w 0xbdc0cb82e2888b 0x313e31085df0456 0x25b24bbc9770b79 0xc6417b4c518aba)))) (q (q (q (w 0xde460d431984ce 0x31562c987f498a7 0x16f262bc21f0329 0x263c00a4c598aba) (w 0x1f1c3be87ed10e2 0x27f42398069099a 0x19242f3816f0e96 0x1c4412581530686)) (q (w 0x282426682e102ea 0xe0a00ac8cf02e6 0x1a443745e78722 0x1a41f789fd119e) (w 0x5600a89fd119e 0x237c26688dd13d1 0x263e4fe8015119e 0x2ec44768bab0fe9))) (q (q (w 0xb84266832708e6 0xb044998357083a 0xec0a8823f018a 0x237c46e83ef0072) (w 0x54c4fe80150c56 0x2824266816f0e96 0x56467898f02e6 0x18ae170847314a5)) (q (w 0xf3e2a983cf0ab1 0x23763d983f90e11 0x1c0246fc24d1349 0x1c32499c05100ae) (w 0x24ce4998761009a 0x20f24c7c92703ed 0x2cc22b49a580ae 0x271e1d889c69413)))))))) (q (q (q (q (q (q (q (w 0x1ecc3b080ed0e8d 0x154c622830a94a7 0x26d42e14bab879e 0x652622c317136b) (w 0xc411d4c5b9002 0x7b462fc30b18bb 0x1d82630c769032a 0x10cc2104c6387f2)) (q (w 0x652633c4a118cb 0xd144dc4c698ed2 0xd161938165096a 0x1c024bbc9770b5d) (w 0x10d41524c6b87f2 0x2ce41bf42a58b12 0x31be276852498db 0xc1a638c4ed0a3d))) (q (q (w 0x72411c4c738542 0x10cc20e4c75839e 0x7b44d6830a98ef 0x31ce14c8c7298f3) (w 0x2e463dc173029d 0x31fe35284e898fb 0x43c1854c818baa 0x32164af857c9907)) (q (w 0x321e05f803302a1 0x201a644c5930fbd 0x164c38d4c8b8b26 0x534019830a991b) (w 0xdac3d04c8f8216 0x324e27287aa9923 0x28f264ac035137d 0xfe439543a18742)))) (q (q (q (w 0x2b7e2c88ade992f 0x1d1c64cc3f90dfd 0x1c541fc87d89937 0x327e0e58080993b) (w 0x32861aa83570995 0x119a651c55d0ed9 0x17411d4ca58182 0x63c6304ca783f2)) (q (w 0x318610d82190312 0xc1c186821518b9 0xa441e386d89953 0x16f42dd82090382) (w 0x41c25542098ae6 0x32ae29485728db3 0x21c58d4cad849a 0x26cc2a24b1b851a))) (q (q (w 0xe943b24caf94ce 0x32ce1d2849a9963 0x143a65ac1090951 0xe0458645d78bae) (w 0x32e60f28544996f 0x32ee1cb8391105d 0x229a65ec1b10509 0x330654a8cbf832e)) (q (w 0x87410d81270e75 0x24a62ad85691252 0xb22661c53b15d1 0xef420e4cc583ae) (w 0x1da41ab837b0d5a 0xa0c5744cc789da 0x14ec494875d18c2 0x10d4432855318d2))))) (q (q (q (q (w 0x13b43b483cf06c2 0x24a40c485689253 0x105c2c385a10882 0x1d94267803906fe) (w 0xf3c6638361077a 0x1da41cf803b0aa6 0x1106553876109da 0x160a2d0c35b15f9)) (q (w 0x2ba413f8589054a 0x147a2c1c18b0a76 0x162414281b1198a 0x11742c185a318d2) (w 0xdfc2d086ad08c6 0x2a9c3b481fd03fe 0x11042ac8b130426 0x90403e458389da))) (q (q (w 0x187c118822b1266 0x266c0fe802d0eb2 0xe54220855903ba 0x65c1bd8aa711ca) (w 0xb627685831672 0x2bf2220c2c90509 0x73401d853b06aa 0xb441784ed0a4a)) (q (w 0x16861108c0e8b07 0x63c0d98c610509 0x24cc12788849253 0x266c1dd807d0e02) (w 0x14940cb882f0a4e 0x154c2ad8559005a 0x24a43ac84ed0b06 0xd5c1cd85a30b12)))) (q (q (q (w 0x20bc29281cd0a76 0x87410c818f005a 0x160c2a983cf0ad2 0x63c198402d89da) (w 0x11cc393432f865e 0x160e23987248663 0x2a92442c8c70b79 0x8e2463c4650726)) (q (w 0xa2416249298066 0x302e0358c0a954f 0x8f245bc1fd116d 0xb43b749299252) (w 0x331608588a498c3 0x1e824a5c0671295 0x11fc21c4cc780ae 0x5622180148873))) (q (q (w 0x14e2664c45f17a9 0x134456445398a02 0x282626a8a089593 0x19ca5dac4cd1769) (w 0x1344506467389fe 0x29ce26b8a72941b 0x225a520c4cf1481 0x13545ca489789a2)) (q (w 0x30ee0c28c3a972b 0x1ad2356c9490d59 0x133c37a46b58696 0x282e1568a0a8deb) (w 0x1b424a9c35512a5 0x13e456a46d189f6 0x1b7e27d86de95ab 0x14aa612c17f1849)))))) (q (q (q (q (q (w 0x1334588452b89ae 0x28c62678a30899b 0x1621a2c2570689 0x162202cc5cb0bc6) (w 0x208a2f1c4350b46 0xdfc4174b11876e 0x333627285109997 0xaaa667c013034d)) (q (w 0xdac28942ab865e 0x1240cb823c99a3 0x335635284ea99a7 0xfba66bc5031545) (w 0x1746354cd98076 0x337601b8c5c99b7 0x337e28f8b390a75 0x2732631cc630e01))) (q (q (w 0x161427849cd80ce 0x338e05c814a99c3 0x16c508802b00f5 0x339e03088a099cb) (w 0x33a62a983cf0ad1 0x200a675c5291009 0x31b42924ced8a52 0x31b62c987ea8a4b)) (q (w 0xb1a677c3a50a91 0xa0c1524cf1817a 0x178c0d884ee99e7 0x15e267ac2831516) (w 0x13244eb4cf78812 0x33ee2c9880099f3 0xfe43ef4cfd832a 0xff432d4cff8e36)))) (q (q (q (w 0x340e27f81949a03 0x1fd2682c27d0329 0x79a683c755096a 0xe41854d09840a) (w 0x160e2c187a29a17 0x317a686c5290b5d 0x106c2c34d0f83f6 0x344e08484aa9a23)) (q (w 0x1a7268ac58b0edd 0x9f41824d17877a 0x7b411c4d198652 0x11ac1c889ce9a37) (w 0xfd432e49cf88ce 0x347e18783069a3b 0x3462690c031125d 0x2f438f4d19820a))) (q (q (w 0x349610a82389a47 0x154a693c9870af5 0x1c02694cce90432 0x74c66f4d2b849e) (w 0x34be0d982c49a5b 0x2e4266cc03319b1 0x2b7c2df4d318de6 0x1a3c3718adf8932)) (q (w 0x1d82699c839107e 0xb43b64d3586d6 0x16b269cc76f1a6f 0x34ee3688ad508e2) (w 0x1b8c40983e11521 0x301a69ec5930b7a 0x9c415a4d3f817e 0x2216442857a9a83))))) (q (q (q (q (w 0x31ce6398c751a05 0x221618b82711109 0x26fa562cac514a1 0x17026a1c0370076) (w 0x1bba6a2c55d064e 0x12fc1f689d7093e 0x1344396872f06fa 0x1c7a6a3c73309aa)) (q (w 0x351e6a38d4993d6 0x1c9c0ee830f1905 0x23f444f822d0b82 0x15cc36386bf0c42) (w 0x1bf4294855d049e 0x12403680630e46 0x1cb426a871f0e6a 0x128c1db89e30e6e))) (q (q (w 0x135438f8d47095e 0x135438f8a6d0e5a 0x127c1f64a6d8e5a 0xddc4eb8d4788ca) (w 0x352e25f84bd06c2 0x3522536c73314da 0x29b6536872f09a2 0x28446a4c3f90df9)) (q (w 0x135c38f80d10942 0x1c7c4f28a6d0e56 0x29b439580d109ae 0x29b63fe819493cb) (w 0x1e826a6c7d90329 0x1d2a6a7c7db0342 0x8e26a8c0f901da 0x1443ef4d5383ba)))) (q (q (q (w 0x2cc051872c9aab 0x26560d089949aaf 0x356607980f90e75 0x356e26784d10ec1) (w 0x1e8a6aec0ef0e85 0x2966ab8725014a 0x6526afc9b30a8d 0xe7c2a34d618ff2)) (q (w 0x30ce61985c29ac7 0x106c51289cf0951 0x359e1e389809acb 0xe5e1c983971011) (w 0x202428b83b9118d 0xe5c1b08b9d10ca 0x106c2548a25137e 0xdac02b83ea872f))) (q (q (w 0x231e05982b68a2f 0x7fc2ac8ce10619 0x32b234ec69d0222 0xc8a2edc24d0bb6) (w 0x16bc45385110b22 0xc8e41488c91382 0x31ca670c1dd0455 0x9341a04d259a4a)) (q (w 0x17542b085bc9ad3 0x13ac2c486a50b22 0x7a417b4d6b89c6 0xf561ea85689adb) (w 0x30aa6b7c5610ae5 0xa462b4c2b8812 0x6844014c578066 0x35c6117889f0f5a))))))) (q (q (q (q (q (q (w 0x32e253dca7b1155 0x74412e4d738aba 0x1daa6bac07f00f6 0x2b4a6bbc73502ba) (w 0xa0c2c54ad385ae 0x35ee0b988e49af3 0x1fa4ecc18f13b1 0x1c3a6bec21d0432)) (q (w 0x35fe0a9807100fe 0x1b0a6c0c4af0249 0x237c024883f07d2 0x178a1f4c39f0a52) (w 0x32b2353c2a50d4e 0xfa62a083e90d7a 0x229a361cabd1431 0xa0c35348df952a))) (q (q (w 0x1b40a746a78f6a 0x16745b84d838172 0xc845684b718b26 0x13842578b7895a3) (w 0x193c1a0838d02a6 0x2a225bcc46d0b86 0x164c2cd838d0abe 0x20a44a885af0ae6)) (q (w 0x2a2619e86490c96 0x10ac6c2c38d0da1 0x191c47e85bf0b7a 0x233c36188e49b0f) (w 0x230c47487d28d87 0x54c474c6c31b06 0xb743968d870682 0xb7c47c82e10b52)))) (q (q (q (w 0x1f145bc8a8905ae 0x1fa4271877b0fc6 0x16cc415833c8b53 0x15cc2b08b709057) (w 0x192c4148951106a 0x35ba6c1c5290c92 0x214c53e8b7112a2 0x54c4748d6f8a52)) (q (w 0xb843968d830682 0x20ac16b82df11f2 0x138c3bd87e30b52 0x16a629487e90a0e) (w 0x1ed40fd8d2918bd 0x16a4474c30f062e 0x361a2d4c7e909c6 0x360c5b88a8905ba))) (q (q (w 0x15840ee822b0336 0x2544656855b0aa6 0x1f14322864b1066 0x1fa4271877b0fc6) (w 0x16a62d4878f0a52 0x230c05c803118f5 0x1f145bc8d838d86 0x2de60a9877b0fc6)) (q (w 0x1dec3f18d831add 0x1cb45bc815305be 0xcf416b88f905c2 0x141c3f485a90682) (w 0x2d1c3a445a989c6 0x1ed45bcc30f064e 0x1fa42d48d6f862e 0x20ae544882a8b53))))) (q (q (q (q (w 0x2732458c8b10b5d 0x20fc19f86c302a6 0x16bc36e86d30c9e 0x138c3bd87e316e2) (w 0x2dec47246c38fd2 0x15bc34f4a89919e 0x2dc40be89cd1512 0xb8439687e909c6)) (q (w 0x2e4c35284eb0aea 0x95c38786c305ba 0x94412a824d0f1e 0x1dec28385290482) (w 0x138c47485a90fc6 0x16a4126878f0fd2 0x34a410d8c5e8b53 0x1b0e0fd855319d2))) (q (q (w 0x360e2c88a5118d9 0xad409a8c8f0ec5 0x54c2c487a304ca 0xc3c3da85911b06) (w 0xcf445585af0686 0x4c446187629b0f 0x162413282f901d6 0x2d5c2de81530b22)) (q (w 0x21c44724d89862e 0xa0c05c85e3158a 0x1cb46c487b51106 0xb3416b88f905c2) (w 0x20fc47e88291b0e 0x1b043278a950bbe 0x15cc36386bd0d7e 0x363625786ae9b17)))) (q (q (q (w 0xcfc2e085b302a6 0x236c32788fd1052 0x2afa6c7c5c314ce 0x17c376823b0bbe) (w 0xfd41e387d31372 0x1f4c5788822957f 0x2afc32d838507ee 0x166c2c4818704ca)) (q (w 0xc5c4bb85910b3a 0x1dec3f187c50f6a 0x2afe2ae85290a0e 0x27f40ba806112f5) (w 0x363c4a6c94d11ca 0xc3c0fc8c5e92f7 0x15742948abf12f6 0x8ec030876292f7))) (q (q (w 0xbdc17c81dd0262 0x1f4a55fc317067e 0x28fc5ea83f712a6 0x12bc1e384e10cb6) (w 0x16442cd85c10b0e 0x1f14533869f11fa 0x208a6c7c7e50fc6 0x363c46788e50772)) (q (w 0x1cb40c3817d139a 0x25ec19a82e105ba 0x95c12882550e1e 0x1dec3f18d8b0482) (w 0x25ee2ae85290a0e 0x151c47c81e50d4d 0x1acc41f88291b0e 0x1af4360864f152a)))))) (q (q (q (q (q (w 0x93465683e90d8e 0x141c271897b0f1e 0x157429484e50fd6 0x7746b143e98b52) (w 0x16a6032823b07de 0x2a8a353c0371485 0x361e2b98d638ab6 0x1f4c37186b30b51)) (q (w 0x364616f85ae9b1f 0xbdc10081dd19d1 0x7f46744d939ada 0x2d3c16e85d50402) (w 0x138c3bd87e31156 0xfa427386a50fd2 0x365e6b185bc9b2b 0x36426ccc4e30b26))) (q (q (w 0x16441458d6b0a66 0x36643f585890bc6 0x23f44148d9304ca 0x191432386490c6e) (w 0x1dec3f182211b2a 0x1a9430b87e909c6 0x1ed418b83e909ce 0x14c41e3865a9ad7)) (q (w 0x16f42e085730b36 0x23f44a88aa30ab6 0x23926c8c6470c96 0xdc2e183ef1186) (w 0x33a4627803b1336 0x1754396820103be 0x23e417082dd02a6 0x2d5c5a782cd05ae)))) (q (q (q (w 0x35ac3c78d911156 0x1f8c3e287b5062e 0x1a8c3f484e30ef6 0x35ae1f484e70d4a) (w 0x16f26cac4e31545 0x36542ad88af15a2 0x139c352877b0fc6 0x35ac361878f07d2)) (q (w 0x191c47e84e30fd2 0x20aa6cac64b12a2 0x2dc428f83250a4e 0x9941598199032e) (w 0x360c2c487a311f2 0x1f8c3e2859118da 0x1e3c1f487e70ef6 0x138c3f48d6b0d86))) (q (q (w 0x36661de85589057 0x1914475882b1b29 0x8040ff8ce89b2b 0x1f8c16f82dd0baa) (w 0x1a943f484e30ef6 0x8aa6cdc3e909ce 0x20ac2d74d9d83d6 0x367430e88291192)) (q (w 0x6ec2998cdf032e 0xcf419083250baa 0x1b0c3c78d951b36 0x1dec3f18d6b05da) (w 0x185c3f487e709c6 0x20ae1f484e70d4a 0xa0c2f181ff1485 0x3fc4614a4394a2))))) (q (q (q (q (w 0x7740c78ce89187 0x162413282f7050a 0x36560cc88a69ad7 0x366e2c487a304ca) (w 0x22b25bccb790681 0x2e4c5b882dd16a2 0x1dec3f1825104aa 0x20ac1f484e70d4a)) (q (w 0x1924414864711fa 0x1b0c126878e9b3f 0x138c3f4882b1b43 0x1e8a6cfcd9f0f6a) (w 0xc6428f82651136 0x240c2ef81af1b26 0x16bc0ee81f10dba 0x138c2ad856d0aa6))) (q (q (w 0x1a9430b87e90fce 0xa2c3c783e909ce 0x364c13387a29137 0x1bb429385df117a) (w 0xb7444d88ad12ee 0x2d3c1288b9316e2 0x1f9c271877b0fc6 0x367c18b86170fd2)) (q (w 0xfa427386a51056 0x6cc494489b8f1e 0x20ac126889a96e3 0x226c6d087b49137) (w 0x20ae41587e909c6 0x13a244dc575154d 0x164c5b34d938d46 0x15cc1c783c7085e)))) (q (w 0x2d9e2ae89b90b7a 0x16f45c9859318fd 0xc5c2ae8b67115a 0xfa43bd87e30f8a) (w 0x192c4a8864711fa 0xd9f9056 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741134342),(10,14630510679),(12,2028404386284037923462673126932486),(22,1094503917570736158),(44,193138595101796551330933891078),(72,16443482301),(75,87971601793169),(82,963870386016215063),(103,981897980679020598),(104,981897978665754648),(171,5756068777307792465944),(195,14905419600110310195234),(211,10846928735012546469894),(212,10847144907794660253702),(213,10847144912192706764806),(226,127243279689435022388150280),(243,247605539200129040543652315170),(244,1342130966160048171),(245,1342130966965354539),(247,96768768712846),(251,11677712430),(260,517290344560659511102323449399971143950370),(273,128452353312716612721983535),(303,11879694480),(304,102815746965555),(315,11289668611578937106450),(316,11289920813158069854226),(317,11289920815357093109778),(331,126034796609696959604080660),(335,8966135553749580988598),(338,133605830893746),(341,73751338014049648795418772),(353,828762946816860199),(369,101167352037427),(382,423370803921633306),(396,1414162722278776874),(399,824246703410585742),(401,127248408100490533333819430),(407,12685099164),(408,837753099548024890),(418,481935191666040849),(425,14794739153262386675778),(439,133604085973038),(441,12027664488512367419398),(442,12027736546106405347334),(459,8966167083895043580058),(464,2028466291749516073564784185065478),(467,109419962008151630853816396),(468,1486246156383649867),(469,423355959239458838),(487,129207784546474),(490,15906209933),(500,117654657196118),(505,113812742193227),(518,2332724719933924086383570313297926),(519,12470404365078758055954),(520,12470512451469814947858),(521,12470512453668838203410),(538,133605831123122),(540,1026942225773961431),(544,6863017556719449718934),(546,4243179026750512758839),(552,1612380482732572742),(578,4280068013498871275549),(584,1612413472376422503),(609,1026942225773822109),(614,12618090910408166268998),(620,14462675245236683915294),(627,194620672491619),(628,194621209362531),(629,194621209395299),(631,15705358563),(632,16242229475),(633,16242262243),(651,826975079550868842794516340767),(658,1040455773099507878),(661,27506272499040244306853919),(663,1612345298024587305),(667,15638249672),(668,128108541313191),(669,15638003880),(677,238048025772061),(689,1630397080600928354),(690,15906717900),(691,15906717868),(692,15906472108),(704,12765845008632473411666),(705,963870386016690230),(720,1040455772025569327),(721,16443408564),(724,109415424419900207481585771),(732,128107870232736),(737,3539038),(738,1751936541212688390),(739,14698537102),(740,1769950939722170374),(741,1787965338231652358),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,35063091988392191936053318),(748,1896072624640409638),(749,486445388363325472),(750,3514655),(751,3547451),(752,4908912629092225638790574159167510),(753,133605830852786),(755,126458401571015),(757,3383583),(759,2744607),(760,133603280773303),(761,3547423),(763,3318049),(764,3350817),(765,14499591230488700059682),(766,14647165183078376472610),(767,14794739135668052885538),(768,14499591248083033849922),(769,3187043),(770,113811198918822),(771,3186983),(774,15638143153),(775,3187015),(776,3186987),(779,3350827),(780,1445681871819456550),(781,2973999),(783,2482270),(784,3547439),(785,3186995),(788,3219795),(789,463918593596456985),(790,2213825487468602064910),(791,1400645325454360590),(794,118208171548814),(795,3383611),(796,423371354281492506),(800,423388948615282714),(801,10551929453568162258970),(807,3547457),(808,133606502392039),(809,102815075917974),(810,14647165200672710262850),(811,3285347),(812,3318097),(813,14942313105852063088706),(814,15052993570294320398402),(815,3318109),(816,247614002861602096447494873094),(818,247615211787421711076870914114),(822,3481935),(823,3514703),(825,133056746512539),(826,3187027),(827,396364600662482975),(830,129207784562890),(831,3449175),(832,136128068501605072126751667825461470355474),(836,32342234076958386819817532),(837,2842911),(839,3514715),(841,247616118703174372530829410332),(842,940939013525358918276846411805),(844,14942313108601580388418),(845,1693417238545539121),(846,1058472370967756987),(847,63778923020382),(848,8966104026902922125513),(851,134702725243035),(853,14698537119),(854,133605831114962),(855,14765260889),(857,3383659),(858,282280555275775397087943393298),(859,3481963),(861,1441184320109936669),(865,129207784399023),(866,111838699131638170830815314),(868,202867680837692),(869,203417369329714),(870,3449203),(872,32946327961798488759795746),(875,3088753),(876,120960977551517),(879,4317029045194266574882),(880,2629726),(882,104575551798932480008347677),(883,120960708771993),(887,1040450275608510671),(888,8966176092744169619654),(889,3121246),(890,4243215057748501389391),(891,8486331036855090659496),(892,134706080940236),(893,1382641371768307718),(952,102266795696182),(964,14757656497436332810258),(970,129758144315567),(1028,1094495120471548102),(1029,11678122033),(1030,196819561537603),(1031,196819561537571),(1032,11142049619144025038865),(1033,3383655),(1034,2629919),(1035,963865988372881454),(1036,15772434639),(1037,1612380482799722594),(1038,11437373169657520209951),(1039,51681073430560),(1040,10551947470165694996502),(1041,113813010899089),(1042,28411823012470417455759374),(1043,102816283074587),(1044,3449209),(1045,117654858522710),(1046,175925618802705),(1047,1094503917638443206),(1048,1026940026482163865),(1049,3383599),(1050,206715971493976),(1051,8486484160886587252763),(1052,3506270),(1053,2351198),(1054,423355959239426062),(1055,3383390),(1056,57180913598520),(1057,2580783),(1058,87971601801366),(1059,3837386686476415598630),(1060,522474188201197638),(1061,2028448957264014187371642338213922),(1062,63777983365176),(1063,103366643802266),(1064,3481959),(1065,63778587394136),(1066,226507180802104),(1067,1058466873409683663),(1068,968389932254576791),(1069,13893189703),(1070,100615380738099),(1071,127008023109834),(1072,1040456873416392902),(1073,1094495670428688586),(1074,133605831188693),(1075,3023207),(1076,1058472370632253640),(1077,1695942),(1078,15503909071),(1079,111611168940174),(1080,1695899),(1081,87971601817745),(1082,14765744335),(1083,15839617231),(1084,129206509478030),(1085,129758144512043),(1086,1058448728514674830),(1087,11142297321521979711530),(1088,103366643630123),(1089,1094477526137757846),(1090,4280162598437968633911),(1091,1094478076094898346),(1092,175925618925600),(1093,13892698183),(1094,12215115830),(1095,96722109052197495193927712),(1096,8670739917045080899614),(1097,101167352135703),(1098,932341891634348191),(1099,10551947470165694996494),(1100,71335036004909221902876815),(1101,6863017558368784269427),(1102,1040440377856114857),(1103,11142315338119512449038),(1104,87421241925774),(1105,282280554095039643588122443794),(1106,968374535870169230),(1107,170427993702438),(1108,120960977576090),(1109,175925820325936),(1110,208914457518133),(1111,202317387653161),(1112,522476937382658096),(1113,486445940266696752),(1114,481941790883512368),(1115,129758144102575),(1116,2629947),(1117,30226244894692669781458960),(1118,1044962122311065775),(1119,522465939246284825),(1120,968361891486449817),(1121,5903674262249739567158),(1122,932341340871843994),(1123,11437373169657520111647),(1124,3449143),(1125,3121473),(1126,13893189807),(1127,119861130018911),(1128,3383643),(1129,3416379),(1130,86322065391674),(1131,3121499),(1132,463036120366140920919899684878),(1133,3440734),(1134,113262181089338),(1135,238047958810662),(1136,3481903),(1137,32342160145849309437747214),(1138,117661569892447),(1139,7896026206101379940494),(1140,8670987645818763919421),(1141,3383607),(1142,522465939313590304),(1143,2629943),(1144,270246216762392598),(1145,3383639),(1146,2941022),(1147,423364756406321166),(1148,117659958689849),(1149,1040432131183337622),(1150,3416445),(1151,113810192195738),(1152,932341891634380959),(1153,963869287847886934),(1154,14315123807345938333762),(1155,96218677297307),(1156,120960977592474),(1157,96218006151322),(1158,133606032556210),(1159,16309330098),(1160,12617998514),(1161,102816283836559),(1162,96217939001494),(1163,102816082550934),(1164,1062978718233223343),(1165,932341340804694166),(1166,1094504467595583658),(1167,3416411),(1168,127008023109774),(1169,13893157007),(1170,125908443971679),(1171,927837191353917486),(1172,11812593830),(1173,522465937434320921),(1174,1044962120432017583),(1175,1040432130981970062),(1176,1040443126635159694),(1177,927828394320977935),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,51680267993117),(1181,1035930179346415677),(1182,1089973374874959933),(1183,118210788794518),(1184,196819494158374),(1185,8633787858466026315806),(1186,8929278060856559296542),(1187,534854176828931903333271257224),(1188,16309330130),(1189,102816149790879),(1190,7896048733446774857823),(1191,8486340030308973068315),(1192,3481969),(1193,1035948325181448397),(1194,517972787932627018),(1195,3948017595378309505050),(1196,1441182670238515217),(1197,792727553399988360),(1198,199569145921592),(1199,3383667),(1200,12416630957),(1201,209460992081952),(1202,522468138336845856),(1203,522468138068213789),(1204,8486484158686758821927),(1205,3121515),(1206,3984978658963636174908),(1207,35063091961344752762634262),(1208,103366643761203),(1209,103366642786347),(1210,102816753819802),(1211,522476937382690872),(1212,522476937382953016),(1213,73450582433776573786939478),(1214,2213875028714173235226),(1215,2213875032012842336282),(1216,247613398103517356855681761286),(1217,247607957051759260403119570950),(1218,102816283836477),(1219,3416435),(1220,4280162595689189802066),(1221,2176931996571732779034),(1222,87971601694747),(1223,113261375897646),(1224,13208332681418425950255),(1225,1360178899908419598),(1226,31435871654542306642878486),(1227,15772434587),(1228,129207314800782),(1229,15772434575),(1230,175925551824928),(1231,206715098955832),(1232,1058448728581857422),(1233,13651108582383788974135),(1234,3468343696068628963350),(1235,118211393175753),(1236,2213857014314589954070),(1237,32644945174212514352021530),(1238,103915594293390),(1239,96218677321870),(1240,11585073225236054728730),(1241,3416427),(1242,423371354281492522),(1243,2028463815567242959403672777801746),(1244,208914390679612),(1245,19441987909594579362542394847122489378),(1246,118211393167510),(1247,1094495120404332698),(1248,3449191),(1249,119307683184790),(1250,8486326530506415726742),(1251,129207314784410),(1252,87421711761550),(1253,129207314825421),(1254,96768768606367),(1255,8412710711340798935190),(1256,113813010899103),(1257,118211594494102),(1258,99517681959056),(1259,125358889951436),(1260,12416557208),(1261,1026942225236975816),(1262,8966176092744169717970),(1263,125359158419656),(1264,1693417237404647449),(1265,121506706440334),(1266,121506236194840),(1267,3023159),(1268,113810192195726),(1269,14832754847),(1270,129204361674911),(1271,1914089222441615402),(1272,8412683683694915084441),(1273,1035928531555958934),(1274,125908712800351),(1275,71032767710572707816292511),(1276,58830181072956),(1277,1094477526070509718),(1278,119861130412127),(1279,125908444364895),(1280,1094477526070542490),(1281,1053959974374162527),(1282,963883579619401744),(1283,963883581632667694),(1284,12617969311018801094687),(1285,93700237306117569171046422),(1286,1558295504352436253),(1287,87421510361230),(1288,10671571089),(1289,119311374598343),(1290,113810192195734),(1291,1094495120471548054),(1292,1058470171944542412),(1293,1094498968963555482),(1294,129207314800838),(1295,100065222451254),(1296,2029367054479845957654),(1297,93468153200689),(1298,120410617782426),(1299,1094498968359362743),(1300,133056142303399),(1301,113261912653878),(1302,63228227551288),(1303,118761685434451),(1304,481935743771099215),(1305,2028466290842674116885172300431366),(1306,14765744338),(1307,175925618802717),(1308,199018786078794),(1309,109412682498185),(1310,247615514129579597174357114886),(1311,125358889861273),(1312,12765628834200219279389),(1313,1094503917235429559),(1314,86441664356061815668711446),(1315,109963579097225),(1316,940931147612221364751787589666),(1317,716156463458951310),(1318,1020159310126485702345331540002),(1319,24696946729),(1320,1099011914909311159),(1321,7600896314770914394139),(1322,986376289995956366),(1323,133604756594739),(1324,102815746965565),(1325,1094503914618151066),(1326,720662261774008456),(1327,126455716888743),(1328,87421510336545),(1329,2028456387322359838346025126608914),(1330,3468397745861227175958),(1331,3407966),(1332,63778922938460),(1333,226507180834876),(1334,1053941280395296874),(1335,8486470664938361307336),(1336,423370803787333661),(1337,10551893412126692425745),(1338,1035945575932575944),(1339,103366643630131),(1340,113810125045910),(1341,3984911084076289949744),(1342,3473502),(1343,13893189777),(1344,1026924631440031901),(1345,87421510402081),(1346,3514711),(1347,1058448728716075162),(1348,8929282601847031578719),(1349,1094477526137757862),(1350,8929210537655722918042),(1351,109962371203209),(1352,196819494387782),(1353,423371354281426970),(1354,3547447),(1355,423369154989801494),(1356,990912325283471514),(1357,423386197420032025),(1358,120960775823505),(1359,259997634494815537700442308642),(1360,13356541721272637874250),(1361,15839617250),(1362,8486475169637500305608),(1363,8929061902373466046630),(1364,118211594469465),(1365,51681073496096),(1366,824256049930616982),(1367,1094503917571096746),(1368,103366642786331),(1369,1526756559844163590),(1370,8486475169637231820950),(1371,69521204589668203077492895),(1372,1044962122311065769),(1373,1058470172011749578),(1374,1058472370632253645),(1375,435613606198507254152271488331905304559666),(1376,134156727894067),(1377,8929264583050610270409),(1378,73450582312183786861117594),(1379,13892698187),(1380,12765561280205473407007),(1381,129207784677578),(1382,262473513392659557448776220706),(1383,544757696257672149703024877708),(1384,1842027227269890082),(1385,51680737886240),(1386,4021863132213474132002),(1387,16617195862012337906097615151594356742),(1388,486439341317816352),(1389,66498742218954119836795020),(1390,134702725243058),(1391,7708172377343631250118097261527066),(1392,120960977617101),(1393,66498742421617752537251992),(1394,127558852591655),(1395,127000640020519),(1396,8560329705972183711912),(1397,1094495670428688589),(1398,238048294404128),(1399,127558852821031),(1400,1035945575932584136),(1401,129207783759947),(1402,972895731106177177),(1403,101167351095319),(1404,517963988148133905),(1405,1089973376687325334),(1406,1094503917571113162),(1407,129207784538314),(1408,1058466873409659034),(1409,12766097270135124099163),(1410,120960977617099),(1411,1094504467595583531),(1412,229255959904348),(1413,208914994782300),(1414,8929206035155875692742),(1415,1666456668710273139),(1416,1058466322848276625),(1417,1094504467595583690),(1418,972895730301067417),(1419,129207382007962),(1420,129207382007965),(1421,1378133375638200343),(1422,120960977158287),(1423,247616118703174374180096851996),(1424,916177787583101432530488442964),(1425,1022640630961644136171813126228),(1426,133605428519127),(1427,118207567044679),(1428,1630361895557636173),(1429,720661162262364296),(1430,1040450275608510665),(1431,208914927673436),(1432,1094495120404332701),(1433,986391133470056598),(1434,129207382007995),(1435,129207784669403),(1436,127008761258150),(1437,9039940540592490430638),(1438,16443408573),(1439,8929066404873313271962),(1440,1089973926376063130),(1441,1396214294534086678),(1442,103366643761309),(1443,129205234262173),(1444,226503153811488),(1445,1090000317138518221),(1446,51681006321696),(1447,21475319849),(1448,1693417238881042481),(1449,8929215044004330766538),(1450,175925820325920),(1451,175925820260384),(1452,522480785271013458),(1453,232756605736840407239085965329),(1454,777516413555760094552913182746),(1455,14295613486),(1456,87971601760283),(1457,8006855317920656318642),(1458,118211594469399),(1459,7708226805599078061879041408335920),(1460,1094478076094898330),(1461,1914154643182379078),(1462,9003105606939157643476),(1463,8744535893397986181256),(1464,127005875372207),(1465,129206509478086),(1466,13892149319),(1467,932332544577454225),(1468,96722736502758107831992352),(1469,8929282601847367581903),(1470,1044962122311327951),(1471,932333094467485841),(1472,1035947225669820618),(1473,14698537158),(1474,87971601817742),(1475,8412701696994047139994),(1476,129208120172751),(1477,8929206035155875651785),(1478,133056679428303),(1479,127008291610831),(1480,208914927550524),(1481,1842027226665984034),(1482,10551929453568162258958),(1483,282280554205729115229634494482),(1484,8486331036854822174870),(1485,15772278926),(1486,1026942225639629000),(1487,127006881923177),(1488,1094503916765667511),(1489,15772278929),(1490,977399330801049802),(1491,14430101705),(1492,828762948696793241),(1493,1058470169796755610),(1494,34758831188952601950683158),(1495,1040456873416532166),(1496,517962339686219808),(1497,100067437764751),(1498,12618090910408166268950),(1499,1711427238203187229),(1500,13872987471405342195766),(1501,129205167079578),(1502,123615100291544634567647238),(1503,21475270688),(1504,1711543786435682336),(1505,14315123789751940145186),(1506,122407096840658888262115334),(1507,125359158263965),(1508,14905419600110645796898),(1509,1058459725644292241),(1510,102816485294234),(1511,819754099772031030),(1512,995408229805039670),(1513,1094503917571219669),(1514,119861331804371),(1515,1035927981598785678),(1516,124807925784691),(1517,102815008792718),(1518,113812742463647),(1519,7342524800849396482188),(1520,932341891634348177),(1521,463919143889264672),(1522,1040428282691272873),(1523,96218677100583),(1524,1896072624640639014),(1525,13651113095330338922551),(1526,103915862720668),(1527,103915862761628),(1528,120410416210079),(1529,2066283060625804623894),(1530,1094498968359354550),(1531,96218408771726),(1532,17833685152318268350078998),(1533,120407261962382),(1534,1035946125889749142),(1535,1094498968963571890),(1536,2028404386888390116774549011972102),(1537,1089973926376104090),(1538,968374536943952026),(1539,1040432681274695830),(1540,963868187127627837),(1541,118211393011887),(1542,2029358041783033077782),(1543,1040455772025569454),(1544,11142315338119512449062),(1545,1441184319573041169),(1546,175925618745361),(1547,15906611372),(1548,18136064235226508149735438),(1549,1040450824424702118),(1550,1040455773166624934),(1551,8523413693780991590574),(1552,1666447868322136114),(1553,8929260061856581927062),(1554,255045873673483133110347685906),(1555,13651113095330943262802),(1556,837748699420827695),(1557,111829918476942290041921591),(1558,129206173646957),(1559,11031603344631304355874),(1560,1878064824006098994),(1561,423364756406353958),(1562,11437499272096421175334),(1563,125908511481958),(1564,977399330801049742),(1565,3652689537967054798854),(1566,1044962121573064870),(1567,977399330532155534),(1568,8523413693780588937390),(1569,1067464173972308110),(1570,51681006338090),(1571,206715904393272),(1572,202325776760880),(1573,1040450275608436886),(1574,8929210537655118815386),(1575,1072111691360620170398830813226),(1576,481939042373025852),(1577,1040450824827379878),(1578,133055537651802),(1579,71335035919336430667890831),(1580,208914994782268),(1581,1089970077414260850),(1582,96768768688283),(1583,846779546095444138),(1584,1058472916629209118),(1585,113260302041118),(1586,133055739805907),(1587,133055739748507),(1588,810742502202261534),(1589,86871082917918),(1590,133055269216342),(1591,1094503917571063974),(1592,1094503917638443174),(1593,8375664084311025746090),(1594,101716571013289),(1595,121510666354899),(1596,842269349196808334),(1597,87421443293326),(1598,100615985504398),(1599,224308023312483),(1600,282281160255261575416230772770),(1601,986391685037899935),(1602,1860050425496617010),(1603,968374536675516570),(1604,133054732345422),(1605,133056611393642),(1606,133050571595792),(1607,103366643679391),(1608,7600878270131204579382),(1609,8486321992267675230262),(1610,1094495120403939471),(1611,113259898404881),(1612,85771571290140),(1613,113260167823388),(1614,15369617552),(1615,6494015114102747308174),(1616,121510666248348),(1617,128653464543262),(1618,7969961829223346978968),(1619,102816149790865),(1620,842270998598623402),(1621,202317388111920),(1622,202317388111919),(1623,486447590205538346),(1624,8043492043707663343646),(1625,104576031423286146071388186),(1626,990912328639144093),(1627,599232500292505206097327014088),(1628,13355929156955920621615),(1629,1094503917571219657),(1630,8523233530552564129959),(1631,170435509936178),(1632,238055475044402),(1633,8523413685532976595112),(1634,968376736504078478),(1635,7600878243190485016591),(1636,119861331779735),(1637,73450914556265487358607560),(1638,13208386729564038815782),(1639,10847005300604660940839),(1640,13208337187767973437478),(1641,96768767614991),(1642,224308023345251),(1643,15772459234),(1644,1695915),(1645,788216805805645854),(1646,11812593819),(1647,127008760987814),(1648,1360181098931675174),(1649,824246703410593945),(1650,87971601719432),(1651,96217938968721),(1652,129207784276138),(1653,133056342933609),(1654,128658296356969),(1655,13355924648408021327914),(1656,968375087236792473),(1657,1094498966815842487),(1658,73450877460089516103991465),(1659,13651113095330339184727),(1660,1026942225639727261),(1661,16242221173),(1662,1089970077414260853),(1663,133054732566642),(1664,14942313105852063039505),(1665,124806650757288),(1666,8412557571359201657000),(1667,1089990967061004381),(1668,247606446115881703097323814946),(1669,111613048217770),(1670,206715971493944),(1671,1058449279075877039),(1672,1099011914909573335),(1673,990912328102273181),(1674,9002956961759147999262),(1675,129207314825403),(1676,842273747780321437),(1677,842269899086995622),(1678,15052993570294521724994),(1679,102816283967549),(1680,1040432130981970075),(1681,7932924197298468274200),(1682,68613513974664914764382374),(1683,1878064824006230066),(1684,129207784317098),(1685,711647909250457630),(1686,1049465721938387110),(1687,1040432681274720431),(1688,63228227584060),(1689,73448811005867911578877978),(1690,7600770183740147687454),(1691,1094501713648107550),(1692,1040418382992457758),(1693,7626473246008580983934069625913378),(1694,34760602274565154100863036),(1695,8523364137141049614495),(1696,11437499272096421175318),(1697,133605361377451),(1698,208914390679581),(1699,8154447287659701854406),(1700,83572548034584),(1701,1026942225773945039),(1702,927840490828922958),(1703,8486430115490425069607),(1704,981870484633411611),(1705,96768768655403),(1706,8929151935873978343439),(1707,963853886832238615),(1708,711654509138894875),(1709,113260301639771),(1710,6862891406993494630427),(1711,1878060425422651434),(1712,1035926881885814886),(1713,15772434541),(1714,8966144560948835467414),(1715,247616118481759394950677676038),(1716,175925887361056),(1717,6369280803736710307912736110510139),(1718,777516413555760094553181634604),(1719,129206978265149),(1720,747786514375139103323181146126),(1721,1630361895557357615),(1722,6420241644757493858444),(1723,1035914785915191329),(1724,1099011913835569335),(1725,963883580760727647),(1726,1067448230181216398),(1727,64684025242884725281136655),(1728,6936696433977169379421),(1729,8338892194453593694294),(1730,32946512483282421383757858),(1731,1657453870656061488),(1732,34714232433275741944465292429062488966896615342128),(1733,73450582433739739945943088),(1734,10738180185),(1735,7728127950527293650832368373252174),(1736,1002828456789169679798846849072),(1737,222109000056931),(1738,1396146124410445865),(1739,1711497066184605756),(1740,129207784661162),(1741,6288151165321771530778219339178025),(1742,747805852612901954708832616486),(1743,1445773134774583355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa43f187c516cd 0x192c4a8864711fa 0x16746404da19056 0x9542de8da38b26) (w 0x36846d2c55d04a2 0x23f41f4877b0fc6 0x15f26d0c82b0c8e 0x12c421388d514ee)) (q (w 0x2cbc2c983c70cba 0x14cc2ea86a509d2 0x15f62ae85730a62 0xf1421585310cb9) (w 0x164c2a385b10b5e 0x317c27481dd165e 0x9345c9878f0d4a 0x15742be8241066a))) (q (q (w 0xc8419383250e92 0x367c3da8da1061e 0x257c47e882912a2 0x191c324864b0d66) (w 0x1dec3f187c50c8a 0x20fa6cfc82b07d2 0x1b1c35e85df1b12 0x1f142de8b6718da)) (q (w 0xc5c1f484e30fc6 0xb8439682d70aba 0x2d9e6cf88ab1056 0x22f40cb8c110f1d) (w 0x25442b985270a3e 0x2d9c37686eb0c42 0x1f9c27188ab11f2 0x20ac2ae8d9f07d2)))) (q (q (q (w 0x99c5c986a496cf 0x23e461a88a709d2 0x24a40cb81b30f46 0x1e3c6d286ed152a) (w 0x1f8c5b38241049a 0x20ac1f487e70ef6 0x25a5b3c7b5062e 0x1d8c3878c1190e2)) (q (w 0xf9409b80710fa6 0x22f40cb878f045e 0x25442b985270a3e 0x1b8c3758621107e) (w 0x23e46c185bd0dda 0x138c1a0833d02a6 0x367c5b383e90fce 0x1d8a1f2c82b0aba))) (q (q (w 0xadc050813519ce 0x25dc293851f032e 0x2dc43d188f9067e 0x1bb43718a95107e) (w 0x36943c7870f1b46 0x93412b825504a2 0x1f8c2ae83e50482 0xfa43f384e30ef6)) (q (w 0x362a1f2c82b1b3e 0x1f8c6368da30a66 0xf9419284e30ef6 0x3686415855d07d2) (w 0x1a1c15b80cb08f1 0x22f42ea81970f46 0x149c29885330a3e 0xcdc2d885af0856))))) (q (q (q (q (w 0x1f9c271877b0fc6 0x6cc6964da587d2 0x3692696cb71117a 0x15f42dd86c11052) (w 0xbb43bd87e30f8a 0x23e41a18da10aba 0x1d2427187e71a5a 0xc3c1908325064e)) (q (w 0xfa44158b6707ca 0x36964af88eb1b3e 0x13041b0837913f9 0x147427084c70992) (w 0x15cc2d8852708da 0x1bac37489511052 0x36842ae883f1b4a 0x34b447c834302a6))) (q (q (w 0x1d243f284e30fce 0xfa441583e5064e 0x36342dd4da59b3e 0x369436986e30b62) (w 0x34b447c834302a6 0x367c3f384e31b42 0x3686415855d07d2 0x31b46c18d9b1b45)) (q (w 0x138c3bd87e30b22 0x1abc2d84d9b87d2 0x16ec2578153066e 0x36843c788eb1b36) (w 0x15f436088290aba 0xc94193874905da 0x2d9c1f2830f0642 0x1dec1f4882b12be)))) (q (q (q (w 0x107a357c7c50fc6 0x32d42ba81230136 0x1a9446784e90212 0x1cb42ea8179191e) (w 0x1abc1a182e105be 0x1dec3f185bb095e 0x23ac6cd883f0aba 0xc9c3a48da10f1e)) (q (w 0x20ac6cf830f0642 0x2d9c1f2832507d2 0x366e08888ce8d5f 0x1240ee8bdb0616) (w 0x147c0cb822f0456 0x1bac4a885730a4e 0x138c419883f0d5e 0xc3c19387490fce))) (q (q (w 0x15741f48b6707ca 0x1abe6d0878f1056 0x77425888d50615 0x65c1e3822b0cba) (w 0x1b3c28f85bb0c42 0x149c2988da30baa 0x1b8c2b988af0afa 0x36843c786af0d7a)) (q (w 0x1dec3f187c50aba 0x1d2417687e709c6 0xc3c1908325064e 0xfa44158b6707ca) (w 0x8b400581aa8afb 0x1845ed46af8456 0xe7c2608d1297b7 0x1acc41f8547119e)))))) (q (q (q (q (q (w 0x368625784e09b3f 0x1b8c2d88d8d165d 0x7745ed8d9f0da6 0x1a9462f817b09d2) (w 0x2e4c3c7870f1b46 0x1574126825704aa 0xc9c3a4877b0fc6 0x2d9c1878321064a)) (q (w 0xcd412083e91056 0x6a21f2c3e50afa 0xad430383e9801e 0xb442ea457d914e) (w 0x149c6c3482b85b2 0x7e46544b678a3e 0x15cc63686c897b7 0x23a4551855b1b16))) (q (q (w 0x1b2669687e70a52 0xe7c25784a50fc1 0x28e459784010926 0x1acc4af88fd184e) (w 0x31b435e86bf0d3e 0x15744bd85730fd6 0x14a41f286c90fd2 0x31b2249cd2d0fce)) (q (w 0x1b263da85911ad6 0x1b442a981dd0631 0x14c4299855b0856 0x16bc2de85bf0b62) (w 0x18dc47e88290d92 0xcf432286470c92 0x1f1436188e90f6a 0x2a7a474c7a30ef6)))) (q (q (q (w 0x22b42b981e30b36 0x25442a28b290b7a 0x191c32586b311fa 0xc5c4558a7b0c8a) (w 0x14c43324a9f8aba 0x12341e2859b07ba 0x28e44dc85bd0ae6 0x1acc41f88fd12a2)) (q (w 0xcf432286470c96 0x42446746658aba 0x15140ee830b0202 0x1512654c6b3107e) (w 0x24426b5c55d03ce 0x2a541598d8784ca 0x147c0cb8d6b0d72 0x149c29485330fce))) (q (q (w 0x1d2465486bd0ae6 0xc3c1908327064a 0x157454f87b50cca 0x1f8c3e288e90fd2) (w 0x1e8c11083e50ef6 0x61a249c49311f2 0x191c47e88ad1b22 0x23a63258951115e)) (q (w 0x23a43da80391755 0x7742ac8ce90402 0x1f9c5b381970456 0x1f143258951195a) (w 0x23a63c7877b0fc6 0x65c11780491afd 0x2d9e65687e716ce 0x1cb42de8d8918d9))))) (q (q (q (q (w 0x2d9a6bfc33d05c2 0x34a42a98ce9043a 0x1bac627895103ba 0xab441f8d7f0dda) (w 0xd046b186371066 0x2a225b3c33d059a 0x15ec41f82651752 0x1ed46c18a430fd6)) (q (w 0xb34170872d16ce 0x257c6b188e9067a 0x23a63c783e51066 0x15cc5b3c5a70b79) (w 0xcf4551855b1753 0x23a432286bd0dc6 0x5bc64748e99ade 0x23a624988e89adf))) (q (q (w 0x6240cb8ce119d1 0x1b7a670cae90a3e 0x149c2d785b3071a 0x6840cc87e719c2) (w 0x156c2a981dd0456 0x1e8c3c7877b0f8a 0x33826bfc6491052 0x32b42b987e70a4e)) (q (w 0x1e3c32589511afe 0x13040848b009aff 0x20fc580c8cf11ca 0xc9c3da87491ade) (w 0x35fc19e88ab061e 0x16dc2b94d7f9066 0x187c6704d898b5e 0x362429385290fce)))) (q (q (q (w 0x1ed43a48d6f1602 0xcf4455830f064e 0x35fc32286bd0da6 0x1e3c3f488e911f2) (w 0x1c44c948e98926 0x14c43f383ff0a3e 0x32b41e183dd0a4e 0x254432c83410ae6)) (q (w 0x1bb437581870c9e 0x19942de82dd05be 0xf943bd87e30f8a 0x32a43a443dd8aba) (w 0xf7432cc30f064e 0x15143da81e11b06 0x1acc41f8a391ae6 0x7862ae83e51066))) (q (q (w 0xf762ae8b670cc9 0x302465a8283083d 0x108c25887e111aa 0x16ec25783c70cb6) (w 0x61c3da87491b06 0xc8418b8327064a 0x15cc457853107ba 0x1f140f086bd0dc6)) (q (w 0x1e3c1f2877b0fc6 0x786474855d0926 0x71c04180290101 0x1cb4574851f0036) (w 0x54c29387e70e1e 0x15cc656815f02ba 0x191435e87631112 0xc9c3a48ca91ade))))))) (q (q (q (q (q (q (w 0x2a7c33287b5061e 0x1dec3f187c511f2 0x1574249878f07ca 0x1aba0f0c1e111d2) (w 0x1442249c5cd0c0e 0x1abe3f385290342 0x2b52474c06b10f9 0x2d9e2de85af084e)) (q (w 0x192447e88291722 0xb14166833d0c8e 0x15e42bd826504da 0x13b40d987eb18da) (w 0xc5c1f2877b0f8a 0x2f7450e88ce9953 0x2f761b183e10fa6 0x2e417c81310ec5))) (q (q (w 0xb14164872d04ca 0x338619e82cd05c2 0x1f9c5eecbdd1521 0xf9441f8ca91aff) (w 0x27da654c95f1026 0x23944fe840104ca 0x31b447485790af6 0xf9427681b30fd6)) (q (w 0x21f40a388e493ef 0x2a1c0cb89fb11d2 0x13c429482830a22 0xf9441f89f70fce) (w 0x32a43da895f1026 0x2faa0a3c78f0fd2 0x35fa474c7eb18da 0x20fc47489f789da)))) (q (q (q (w 0x257c40981e107ca 0x4243a44beb8f46 0x20a45b385be9953 0xcf4323864911fa) (w 0x9941348307061e 0x1fac63685790af6 0x2d9e1f2877b0f8a 0xc9c3a48d6f1601)) (q (w 0x27dc5b34b01861e 0x257c40983e5107e 0x2fac3da88f903f6 0x1e3c0a387a303c2) (w 0xd4a0a3c7e903c2 0x215c33c87d307ee 0x122c21387e1081e 0x16f42df855f095e))) (q (q (w 0x1f8c3e2864711fa 0x4dc3b143538802 0x1cb40cb80b9045e 0xb3417082c5058e) (w 0x9941a98b57067a 0x31b42bc857b011e 0x257c41983e50fd6 0x16fa09bc317107e)) (q (w 0x1b7c33085ad0856 0x32b42af838707c2 0x192c47e882912a2 0x1f8c3e286470c92) (w 0x2d5a1f0c5290ef6 0x65c0cd83e119c2 0x14a454885110026 0xc5c09b84ed0fce))))) (q (q (q (q (w 0x20fc409863707ca 0x122c21389b6826f 0xb7416f86d0881f 0x16bc2b98425071a) (w 0xf1c207448b8b5a 0x122c298856b0b76 0x192c47e882912a2 0x103e04786470c92)) (q (w 0x1cb405c8d17119d 0xcf416682e1058e 0x15ec2008265081e 0x1f143f58c6d0af2) (w 0x2c041f2877b0fc6 0xb3419e440f8f6a 0x65c0cd8a8b07c2 0x14a454885110026))) (q (q (w 0x2c0420784ed0fce 0xf9441f81370f6a 0x302209bc95f1026 0xcf21f0c3271952) (w 0x1ed40478b0106a6 0x31b447485790af6 0x1aba1a9c3e50fd6 0x20fc47c835309da)) (q (w 0x1e8c4af881307ca 0x1fa40a381e1026e 0xd041878910826f 0x19643da41478506) (w 0x1f8c3e28a9f0cca 0xd4e2ae83e50ef6 0x24bc05c806b11c9 0x2e46cd440f980e)))) (q (q (q (w 0x1ed41418883061a 0x1cb4207878f1ae6 0xd4c16688f905c2 0x157441f854503ba) (w 0x13bc27986b307ca 0x4de0f081370a7a 0xd4e4ec81f918e5 0x2392207c049158d)) (q (w 0x2d644618b53076e 0x12c421387490fc2 0x1fac1f28423096e 0xe342d6448b895e) (w 0x17542458ad50cba 0x2e442de83cb0ac2 0x1f1427687eb18da 0x21a2245c77b0fc6))) (q (q (w 0x13842578a49070a 0x1f8c3e28abd147e 0x20d231bc77b0fca 0x292436f86d10856) (w 0x15cc31b87d307ee 0x1cb424587e70a52 0xb5c5a782e105ba 0x7843bd87e30f8a)) (q (w 0xc5c37186d30d7a 0x19144558b5702a6 0x12bc5344659826e 0x54c2b5846d09c2) (w 0xd0c2d785b11602 0xcdc245456b867a 0x1cb416f82dd02a6 0x23e45bc82ad05c2)))))) (q (q (q (q (q (w 0x7842768c6d0ad6 0x4dc37186d30c8a 0x122e3f486590f6a 0x23942b5c8f50a21) (w 0x1cb405c81970c6e 0x23e417088831516 0x14a41f2833d059a 0x78432286e309e2)) (q (w 0x362231bc1370fce 0x1b4c0a98637066e 0x1f9c09b86bd0a52 0xd0c0a388f88c6f) (w 0x1ed424584f10c6e 0x4dc32281e10cb2 0x233c65741478fd2 0xa0c44383e103ba))) (q (q (w 0xc5c3da830f07ca 0x4241d287e08917 0x7741e1830b07fe 0x15741f285451472) (w 0x4d45a183e08c6f 0x26cc54a8a67119e 0xcdc0af86370d72 0x1d2418b87b5061e)) (q (w 0xd0a1f0c763064e 0x122c3d183e111f2 0x1d242fe8d6f0ce2 0xc5c19383250f6a) (w 0xf74298830f0642 0x1f142ae85730a66 0x19141f2877b0fc6 0x13cc09b86e30d7a)))) (q (q (q (w 0x4de0a381e10a7a 0x22144af856d10a9 0xf943d188f911d2 0x25da0a3cc6d0fd6) (w 0xe2454841e19ac6 0x214c428842708f2 0x2a2453e8d3116b2 0x2e4c0be8687139a)) (q (w 0x78417082dd0e5a 0x51c69687e70a52 0x1dec3f187eb18da 0x9343c7824107ca) (w 0xc5c09b82570e1e 0x20a436485ae87bb 0xf862e188db0bbe 0x1d8c245c0610299))) (q (q (w 0x4c60a980eb0262 0x16242e682650af9 0x23242d785910b3a 0x156c583457d9052) (w 0x1b2409885bd05f6 0x192431d86e9067e 0x1dec3f183e10afa 0x141c3da83170f1e)) (q (w 0x1b242de46378f46 0x170c53385df11fa 0x99446488a68cb3 0x164436485890c76) (w 0x18ee3d187b5062e 0x339c3b18135067d 0x193c54a82b70142 0x196431d85bd0dda))))) (q (q (q (q (w 0x149c2b6851f032e 0x34b43d188f90c6e 0x9343c7825504a2 0xc5c09b82570e1e) (w 0x144209ac7b507ba 0x214431bca91199e 0x184c3038d6d0c7a 0x16242fe85cd04ca)) (q (w 0x18f629485910b3a 0x286231bc5290c6d 0x29f446788e51796 0x181c4e6863710a2) (w 0xb7439685cd02fa 0xab431e81e105c2 0x9041f2877b0fc6 0x9343c7825504a2))) (q (q (w 0xc5c09b82570e1e 0x78629487e907ba 0x18ec31ec1971251 0xcfc09882fa8c77) (w 0x154c32785df03ba 0x25dc2d7855b0dba 0x78447c83e10c76 0xf7409a87e70a52)) (q (w 0x1c3c126878f0482 0xc5c3f4813704ae 0x16742fd41358f6a 0x20a431b85af0c12) (w 0x14a453e88db10a2 0x228c0458b5c83c3 0x1ac432785df157e 0x173430986070c6e)))) (q (q (q (w 0x1c3c3c782410bfa 0x9540f0831704ae 0xf9409b8251049a 0xbea1eec7e30ef6) (w 0x144409881971aa6 0x193c2ef8813067e 0x16742d786dd0da6 0x1dec3f181e107ba)) (q (w 0x954128824107ca 0x95c387824d0f1e 0x7862948317026e 0x29f44728b11119d) (w 0x181c4e6863710a2 0xb7439685cd02fa 0x13c42ba81e105c2 0x1f8c1568b710fce))) (q (q (w 0x94412083e50ef6 0x1c3c126878f04aa 0x1ed43f4813704ae 0xf1c32e41e1826a) (w 0x166c1c48b931492 0x2a442d785b30b3a 0x214432788fd1052 0x29f42e18a6711b6)) (q (w 0x2f721eec529062e 0xf861f286451026 0xd9c0cb8be10fa5 0x14a41f28a910a22) (w 0x15be2b781368bfb 0xf64309c06111c9 0x65c0d28373047a 0xf9454885110bfa)))))))) (q (q (q (q (q (q (q (w 0x36344cf43738a52 0x204c47e86d30b82 0x54c2b783730d52 0x2e4c33183e1067e) (w 0x9343c782410b3a 0x1e8c18b82570e1e 0x51c27687e707ba 0x78447c81350fd2)) (q (w 0x1dec1f281370f6a 0x198a1f0c7c50fc6 0x2afc1b982671726 0x1b4c32785df1026) (w 0xf741f085af0dba 0x51c27687e70a52 0x4d40f087a311f2 0x1dec3f187c50f6a))) (q (q (w 0x9343c7824107ca 0x1fa409b82570e1e 0x20a45a885bc826b 0x31b453388db11fa) (w 0x1e3c0d984ed11f2 0x14a42b541e1849a 0x18447281e10fce 0x8ec187819700ca)) (q (w 0x1b0c0fd8c5f0472 0x1e3c12083e5026a 0x4dc12b870f049a 0x7f411d41358fd2) (w 0x16f469e8d8e83c3 0x25ec3f58c6d0d3e 0x9041f2855d062e 0x95c387824d0f1e)))) (q (q (q (w 0xdce09a8529026e 0x9343c78d2d0fce 0x1acc6b543dd826e 0x16f44bb86e305ba) (w 0x25746b543e18aba 0x360c1f08321066a 0x9441f2877b0fc6 0xf743da8255049a)) (q (w 0x1e3c69687e70a52 0xf7609a8137049a 0x16f429883c51375 0x15f451c85c1115a) (w 0x299c46d86b711fa 0xf8618b855d14fa 0x2bb22b5c0650c25 0x15144d586b90262))) (q (q (w 0xf842b5823b03ba 0x1f142ae8317028e 0x9041f2877b0fc6 0x9343c7825504a2) (w 0x1e8c09b82570e1e 0xdcc09a83dd11f2 0xc842ce85bc8263 0x299c35b88fd1ad6)) (q (w 0x1f8c4a6855d14fa 0x9440a3c3e50ef6 0x4c43da813504aa 0x1e3c12082570e1e) (w 0x1f4a098c137049a 0x10bc411865d07ee 0x16f41cf83c51726 0x23f451c88ad0b82))))) (q (q (q (q (w 0x1f1453e8a670d6e 0x1e3c1f2877b0fc6 0x4dc12b870f049a 0xdce18b81350aba) (w 0x26ac47280eb141d 0x8ec28d81dd07e2 0xc5c1b9856b047a 0x1e3c12083e50aba)) (q (w 0x4dc12b870f049a 0x4d429e813109de 0x94412081468263 0x1c3c126878f04aa) (w 0x1ed409a813704ae 0x1740f741318262 0x4de35b8544826b 0x1a720a3c06b0475))) (q (q (w 0xb3417141ef877a 0xc3c5a342e38366 0xf761dc88cc86e7 0x8fa1f0c1f90619) (w 0x32ba1f2c1ad00ce 0x3ac48d456b8aba 0x163c21a841c8adf 0x170429f849a8afb)) (q (w 0x23f448f8ade8a7f 0x184e05785c48bfb 0x29ca31bc4ed1671 0xedc33e463b9076) (w 0x198e12688aa8cb3 0x199611881390571 0x173433cc0f50b89 0xc6c0cf81990cfb)))) (q (q (q (w 0xbf417b83190cca 0x170c2ef8a950c42 0x2a605486128633 0xcf2309c1e51369) (w 0x279c45346658c8a 0x15ea343c1a1195a 0x1a8c0c384e70b2e 0x1aa602985d08d3b)) (q (w 0x1732357c0a50ec5 0xa9416346b98152 0x83c10c85548d93 0xbdc0458b968433) (w 0x13942bf477b85f6 0x1f960eb8ab88f1f 0x20ee14d82a10589 0x225a42ac24d1699))) (q (q (w 0x1a6c655485780ae 0x103c2a3469b8a52 0x65c05082c8881f 0x227c42182fa90d3) (w 0x164c3aa484383ca 0x230e16b8740910b 0x2f3a37dc6fb04f5 0x2672474c3290656)) (q (w 0x7e45a248f58496 0x172c2f480fc91f3 0xd1c1a5845a81fb 0x89c11e81f68b97) (w 0x17a61208049032e 0x1bee0c1808b0df5 0x1d1a48dc2530685 0xdac4c8494d864e)))))) (q (q (q (q (q (w 0x25ee02a80fc92bb 0x7b44cec2590475 0x26ae663875a83db 0x26d616b82e10e49) (w 0x110c05280a70e3d 0x26ee02b813e936f 0x273612d81ad0479 0x23da4f3c24d103d)) (q (w 0x252440048f78342 0x29ce16b870693ef 0x1f3a544c3bd0aa9 0x2a7e1a587c71462) (w 0x2a9a55cc2650c71 0x89444b4abd8362 0x20e45a68a930bba 0xb2255fc0f9062e))) (q (q (w 0xd0c56fc197059a 0xe9438c4b01845e 0x1d6c16b8aaa960f 0x1f8405987a49687) (w 0x260607b8980968b 0x15ca5a8c09f01c5 0x2f1409e4b5392a2 0xfc02f807a96bb)) (q (w 0x2de607c879c96cf 0xb225cbc0470241 0x179405b4bdd8396 0x17961268ad2816f) (w 0x32b2317c62f0571 0x9c431c4be18ab6 0x30260e782e897d7 0x103624d840d0931)))) (q (q (q (w 0x33424b9c973114d 0xdac28a4ca98342 0xcac1948c688a2b 0x331e2ae87dc995f) (w 0x333e3a383291a99 0x2f3a668c2d70f41 0x10242bf4ce185ae 0x1f1c4254d3d84e2)) (q (w 0x1fa425c7ed0efa 0x72c0db4d538092 0xb9c5ee80e69ac7 0x35ae0e580e697bb) (w 0x200a107c20f0329 0x34343de4d7f9a1a 0x1ecc44f87dc9b07 0x2f44a38cf09b17))) (q (q (w 0x1ecc02b875c928f 0x3646127870c9b1f 0x65265cc4e51971 0x1c540ca4d9b8fde) (w 0x2abc1098b129b3f 0x1f5402887109b4b 0x369c127822e9b4f 0xaec66f4da78e22)) (q (w 0x2a9e41d8aa68577 0x2726d4ccc70b81 0x36ae08f8125087e 0x2b2a521c4ed1485) (w 0x36b625584ad0b0a 0x129a6d7c03f00fd 0x2e3c56144a7820e 0xdf461b8baf10c2))))) (q (q (q (q (w 0x62c55e4b8f8a0e 0x1c242ae8cb8957b 0x147265cc7190e36 0xdf42344db18a02) (w 0x36d629488409b67 0x284a15dc2bb0549 0x2f46114db788c2 0x36ee2ae8caa9b73)) (q (w 0x3162645c55d1915 0x316640288030b26 0x36f652288210e95 0x36026dfc55d14d1) (w 0x74c28f4d81807e 0x1d3c0ca4dc18362 0x23fe07f88fe9b87 0x36926e2c0ff0295))) (q (q (w 0x140c45281950072 0x9fc0d88aa31336 0x13b405f82c70592 0x371e0348b9a9b4b) (w 0x21ba5fdc05b17f5 0x2fc0a7486f80b6 0x13b415d4dc980b6 0x2fc422814a8577)) (q (w 0x35566aa871a9b97 0xe5a10ec21d07a9 0x96409a43978a02 0xf5615689b6826b) (w 0x145a0b6c16d10e5 0x9f4562451789a6 0x79e0c081e690e7 0x368a4dbc1811a11)))) (q (q (q (w 0x60c00c4ac5830a 0x269626b89a48033 0x18ea67ac18b19e9 0x13b42c3463b89ae) (w 0x32ce2678cb29a13 0x29ea562c4fd1589 0x133c2064a7b862e 0x368e01a8c4c881b)) (q (w 0x6526e6cb2f0e31 0x34d43b542138426 0x210e18e88429a6b 0x1ed26e7c2650609) (w 0x12d43a147b58662 0x56c37f4dd18f6e 0xb140e386f682b7 0x55e0ab871e9ba7))) (q (q (w 0x5560ab815502b5 0x11645da836b0fe1 0x375664b86fc82b7 0x255a2e5c5cb0f89) (w 0x86c674495781e6 0x32ac36b88349baf 0x37662c98cea8daf 0x337a4c4c4e51311)) (q (w 0x1c3c44ddb8366 0x21045168cea800f 0x1f9c23987348f13 0x316618e8c5899d7) (w 0x22126eec8850b79 0x31542e085bd096a 0x1ac5cd4ddf8b7a 0x378e2cd865c9bc3))))))) (q (q (q (q (q (q (w 0x16bc0df8291136d 0x20a428885450b7a 0x1b0440986b311fa 0x164c2b986bd0d7e) (w 0x1e64294855d09ca 0x1afe3c987970f36 0x4e28880130cc1 0x3582330c3f90e31)) (q (w 0x1b0667e85af0a52 0x1e4e3de8c590ea1 0x34023cbc1e5189d 0x275c552479987f6) (w 0x82262cc41b1396 0x3b417c42098da2 0x12d44ab4d01863a 0x1db439d876512af))) (q (q (w 0x2cb41b04de58eba 0x379e25a87d4965b 0x106c51a88650d59 0x1cec0b087009bd3) (w 0xa5a0aac15502ae 0xec11d4095812a 0x1740f0415787de 0x37b6126822a9bd7)) (q (w 0x296c27788730bc5 0x27144fd48738506 0x42c43949c58506 0x37c6033814e9bdf) (w 0x1b426f9c10119c5 0x21ca6fac7830f9e 0x1845254df7820a 0x774187862c9bf3)))) (q (q (q (w 0x1cea6fdc30d0612 0xd026fec10b020a 0x193c44446198c32 0x36660fe8d989bff) (w 0x98a700c177023d 0x90449442198432 0x38160b58ce29c07 0x2562703c36b0fbd)) (q (w 0x10c455a46e18dc2 0x25665fe842106ae 0x15fa55ac36310d5 0x8ea704c183030a) (w 0x1e3a694c99b1a52 0x381c402478f8812 0x246a703cbb508b2 0x7f4694491b85be))) (q (q (w 0x382e02b889e9a53 0x3836641803b1899 0x3961c8839501c9 0x228a707c0bf12b1) (w 0x90462e4e118406 0x38562c289f29c27 0x385e3b68cb30ec1 0x320e7068c871905)) (q (w 0x18fc19f885d05f1 0x54098463f8c9a 0x21760b7814e8c9b 0x321e3b684d50fd1) (w 0x356c3b284d70fa9 0x79418b8c189ab7 0x383623d85a29833 0x38663b484d70fb1))))) (q (q (q (q (w 0x386e3b584d70fb5 0x138270ec15d0e55 0x135c3954e1f82a6 0xc9c5d84e218e3e) (w 0x1d0a711c76f0e76 0xc5c4be4e25864e 0x1fc4268876a92fb 0x1da426887ee9c4f)) (q (w 0x1fc426787da9c53 0x38b626787109c57 0x315664484cf18a9 0x1d74257831711c5) (w 0x13542558049049a 0xee4098887107de 0xaf415248e39516 0xb040c585e2854b))) (q (q (w 0x205c15288e3036e 0x1aac2778c8707ba 0x202c60c875c854b 0xfbc26a804900be) (w 0x9941dc88170262 0x321c1ee89c513e6 0x43453c48e3854a 0xa9615288e31833)) (q (w 0x331c17084731165 0x134c3ed872b0a52 0x238e503824d0262 0x134c3ed862b0e55) (w 0x38c612b81311c5f 0x242c5088153140a 0x239405c88e3021a 0x4346714e33854a)))) (q (q (q (w 0xa9447288e31af6 0x238c086891491c7 0xa9615288e51c66 0x93426a8a7b0eb9) (w 0x205c37b8131059a 0x15a40c48069095e 0x12ac2c285550ab6 0x296c40c8033095a)) (q (w 0xedc4cc806b10e2 0x1f6a37bc2a512a6 0x95c0b384d30c56 0x12ac50289e50262) (w 0x2e41de810d1422 0x232c5db48e391ca 0x1ecc3a3855b16ae 0x4c42c284d30aae))) (q (q (w 0xcc40589f3095e 0x12ac52d815302de 0x52c0a88915095a 0x238c1de810d1422) (w 0xa9615286f711ca 0x168c0c785690aa9 0x129425e8d430b16 0x37a427789cb077a)) (q (w 0x15522abc2a50836 0x1bde1bb8e1b17c2 0x1af437b823f131d 0x155c1608a911026) (w 0xc46a1836309c6 0xd841bb8e1b137e 0x20241de84a5097a 0x272c4eb8467017e)))))) (q (q (q (q (q (w 0x106c4a48de909de 0x13443ac42a5854a 0x11841f645578f22 0x11ec66486ac88c3) (w 0x1d66231886a8def 0x13443db8d5112f9 0x3612471c24d1bca 0x16bc2d6819b05ba)) (q (w 0x203c40689410b7a 0x192440988fd1052 0x14a41a086450c8e 0x10c10f4be1849a) (w 0x76c5f08195061e 0x238c0bd802304be 0x18140a98e290aae 0x138440c8cd90aca))) (q (q (w 0x134438f40239ab6 0x14dc01140438e5e 0xd8c1bb835b0846 0x9fc16082bd0b22) (w 0x161c23286ad04ca 0x1bdc3ac858f144e 0x2fc05e8d5b1c4e 0xcf2011c2a50c9a)) (q (w 0x1af436981db9b12 0x87e35888130c9e 0x93429482e11522 0x356c7138de10aae) (w 0x21642328363057b 0x138c27783bb08c2 0x10c6ad80230847 0xa9432680bf017a)))) (q (q (q (w 0x2fc3ac8d5a8047 0x219435682a50c9a 0x10c6ad84230046 0xa9432680bf017a) (w 0xd841d78ba48047 0x8c71489bd082e 0x49a211c2a50c9a 0x5e42b3821b013a)) (q (w 0x54c26e88e307ae 0x22645ee8154824f 0x13241e8832f11c6 0xa402f812709c2) (w 0x27142ab826504fe 0x23344f9887107de 0x105c1b083af0846 0x19340118e29137a))) (q (q (w 0x9fc7064127854a 0x49c2c7858708ce 0xa9432680231032 0x120415e8042824f) (w 0xd8c0358e1508ce 0x13bc1dd83ed07de 0x1934011812709c6 0x21c44524127854a)) (q (w 0x49c152864d00d2 0x270c26f8844824f 0xa940938d5b0046 0x288c4be88dc857b) (w 0x2284075803702a6 0x108e6ad88a5029e 0x20342d786df1955 0x204c4148951101e))))) (q (q (q (q (w 0x6ec32286490c96 0xcbc1708c570686 0x54c0b9816f01a2 0xc412f880b0296) (w 0x14a4211805b00ce 0x37bc2b2826504fe 0xe041aa83850d92 0x38ac4fa82bd08d2)) (q (w 0x49c6ad80230c9a 0x265c45242bd854a 0x193415e832f9336 0xaf615281271ab6) (w 0xf9411d80390431 0x19c673891503fa 0xaf4277858513e6 0x356c011864d17fa))) (q (q (w 0x1dba011c2a5024e 0x1daa093c76b12aa 0x176a10cc7e709aa 0x44462642a58aba) (w 0xf9654684ac857b 0x8c46783b910e2 0x2164252442391ca 0xd8c2008aa888c3)) (q (w 0x20a45488c270b5a 0x1b8c374881312be 0x1fd229bc52909ca 0x389c4aa812709a2) (w 0x16a4272871a824f 0x204c35985571522 0x1b4c120824d04ae 0xfb44cf88b506c6)))) (q (q (q (w 0x49c021839f05c2 0x356c713846d0902 0x13443b645658aba 0x2334611458f8fe6) (w 0x8c255811108c2 0x2cba230c3b90846 0x1ff467d87e78a6e 0x12b2422c7f91002)) (q (w 0x108c43883ed08c6 0x14dc2dd48598772 0x22662ae880119f6 0x21644de884506c1) (w 0x118425784bf097a 0x275a230c4230046 0x1f7a42cc45f15c2 0x135c3ee48cd89ae))) (q (q (w 0x23343b748e38eda 0x263c120863c919b 0x204c11183430a22 0x1b4c36d81530c9e) (w 0xb842d784e10dba 0x216471085290b26 0x157470c8423017a 0x238c01188cd09ca)) (q (w 0x2622111c4611c36 0x175a31ec46d0b26 0x11a41b185290b26 0x88c5fe84010c7a) (w 0x8c46684e50846 0x88e2308e1b11c6 0x12bc2ebc5930fcd 0x238c46682230c7b))))))))) (q (q (q (q (q (q (q (q (w 0x108c01184611c36 0xef42788aba8447 0xef456582230046 0x88e01184f10446) (w 0x163c21180230ac9 0xc2c6dc44618446 0xd04170830f0086 0x21c466c81530bb6)) (q (w 0x193c1268d5b09c2 0x389c2ab8cad0d8e 0x25044338caa8acb 0x8ec1b181970482) (w 0x1ac66c83f1047e 0x108c6ad84610aca 0x163c2ae8e270046 0x13443b744618446))) (q (q (w 0x18f423045658fea 0x8c2b28e270846 0x356c40c82230b1e 0x88e01184f10446) (w 0x2554211cb751091 0x20043fe8cfb09ca 0x18f6086890888c3 0x54236dc4d30e55)) (q (w 0x2fc3f3c10d163a 0x4341dc83e49093 0x306242cc0230446 0x21661118859017e) (w 0x53405c81531c61 0x4345088a0502a2 0xf920a8c8590446 0x8c0868151006a)))) (q (q (q (w 0x27645cc41518446 0x27cc6418bed0312 0x5cc0b78c051846 0x54405f810d0296) (w 0x19340a8c2230046 0xe44e88c2290b3 0x2fc03488a5198a 0x2166111802310b2)) (q (w 0x14a42898b27133d 0x192441486451026 0x216470789fc92ab 0x8e011822302a2) (w 0x22a20a8c75908c9 0xc9c4764223821a 0x1d1c2c9892a8eb3 0x4c426987df0e56))) (q (q (w 0x23940a9817302de 0x2164239813090b3 0x23940b981310db6 0xecc08884aa8db7) (w 0xc5c26b87b290b3 0x23341708bb11c46 0x1ecc26787b69153 0x1ecc25a8bb69257)) (q (w 0x233a4bec7d50e8e 0x8ba4c4c8e510ea 0x205c0cb898f849a 0x1bb46968b390c42) (w 0xc9c4b685c109c6 0x157409884d50e76 0xfc4643839f0092 0xd841bc8a1d07da))))) (q (q (q (q (w 0x12bc25f84bd0982 0x239449288cf1312 0x36c45d749898046 0x27ac31e89889387) (w 0x29ea326c64d1312 0x134c3d982e1198e 0x13a41d349c58262 0x1e6432a86a30cce)) (q (w 0x1acc47e8da90972 0x191432385310b36 0x20b45d888b311da 0xb84239832704ae) (w 0x5d43958747140a 0x12240a9817302de 0x280c3e187d713fa 0x2a621d3c4d3198e))) (q (q (w 0x2c5a333c9fd021a 0x199c1d388b3821a 0x199e4fe80230a0e 0x2abc4e282831bf5) (w 0xcc4f2816107ca 0x281c4058049006a 0x242c4f18ce3140a 0x13743a3810d1422)) (q (w 0x134c33384af0982 0x27f44c480230262 0x21b401141618c9a 0x210c3d9464d82c2) (w 0x135c52987471b22 0x199e49988e318c6 0x210e22e84f310c1 0x135c3ae48618836)))) (q (q (q (w 0xb846ff49898f66 0x2f42b98e210d8e 0x8c28e84690a4e 0x1b1e126864d02c2) (w 0x5f42b38a8f16dd 0xc4015866707ae 0xecc57d84ab020e 0xdec231836110b2)) (q (w 0x13cc69689270d8e 0x137c51a841b082a 0x38640b0802302a6 0x199e32688e30aba) (w 0x1b1e23f88611469 0x584011866709c2 0xd02333c64d1c32 0x9343278b571c4a))) (q (q (w 0x164c2bc89270d9e 0xdc46684e3125e 0x106c4cb81070062 0x2cd425284ab0802) (w 0x5840118153077a 0x1ec0aa46cf8c9a 0xc40158a8f1152 0x117c20d8afb020e)) (q (w 0x388442c89c71396 0x11b4240847f13ae 0x58433386cf09c2 0x15ca333c64d1c32) (w 0x149c4a886cf849a 0x34b428e86eb124e 0x238c279855d165e 0x2b52375c8cd0046)))))) (q (q (q (q (q (w 0xc9c190873d0e8a 0x16bc2dd85bf08ea 0x257c36986e30b62 0x1bac56584e30af2) (w 0x127c710859305c2 0x119405e88cd0802 0xd841bd84691012 0x12fc25e84c113ae)) (q (w 0x8c70c8667095e 0x582333c64d02c2 0x52c26e86671092 0x58433380bf021a) (w 0x133c1fc87108ccf 0x1e3426787908dd7 0x2126716870c8f1b 0x21861fc8cc712f9))) (q (q (w 0x35540288af90e8d 0x10845af822f1b4e 0x13cc696851f032e 0x2fc26f846702de) (w 0x191441982570046 0x192441485af0a4e 0x54c0ba8849105a 0x356c0b980d105c2)) (q (w 0x1934333816118aa 0x9f410d83329153 0xd4186830b0aaa 0x9f666281ff0216) (w 0x9f457d8a29065d 0x5bc26f84691152 0x19343338d5b017e 0x5846ad8dcb02c2)))) (q (q (q (w 0x244a13ec64d0cce 0xcbe66282830216 0x13b46d287e50575 0x20b446588608577) (w 0x5d4068884905c2 0x372c0a9816f02e6 0x8c13e832f0576 0x19343338d5b02c2)) (q (w 0x1d1c267874a8047 0x9f63f28abc82c3 0x8c3ad84d70f41 0x239470c86c68577) (w 0x149c0cb8520865f 0x19364b185bc89af 0xdec088884f181d 0x28d420a885906c2))) (q (q (w 0x193418783171312 0x8c19784e102a6 0x239416b85931c32 0xcbe471855d0576) (w 0x257c61384011469 0x386c29485af0da6 0x164c47184f3065e 0xcbe15d82d7119a)) (q (w 0x272c36984011909 0x199e23689d70b62 0x119c4af84010d95 0x2eb419f80a10c8a) (w 0xc5c33384e102a6 0x199e16b859304e2 0xcbc3338b351311 0xaec4668e1911ca))))) (q (q (q (q (w 0xb5c0d08bf2865f 0xcbe43a832e8d8f 0x8c3ad84d50f45 0x164c26a876e8f47) (w 0xee415e47e598da 0x1d6c26887a490b3 0x108c09348618046 0x389c27285931ab6)) (q (w 0x123442541278aca 0x14bc51c8b290712 0x1b4c40986b30a1e 0xb5c19083250b5e) (w 0x175c29b842b0b7a 0x389c29484e5024e 0x356c4678b8f0aba 0x163c2b2859310c2))) (q (q (w 0x275a093c4f3065e 0x20b43844423875a 0x1b5c2de8339117e 0x15442ac855b03f6) (w 0x25040d085571796 0x193c40988fd13ae 0x1b4c36a82db06c6 0x20d402183ed0dba)) (q (w 0x233c23684810846 0x12366ad88611c52 0x343c3db84d10eb9 0x9042ab830f062e) (w 0x193c1a18889067e 0x54c16b85af0dba 0x13c4294848d09c2 0x356c4678b891c4e)))) (q (q (q (w 0x49c2b2859310c2 0xb5c4304127865e 0x12365928126865f 0x1236246887511c9) (w 0x16f21eac3d50d5d 0x217a268c1dd1a3e 0x30e229bc9d7075e 0x13bc356845d1246)) (q (w 0x38a46ad847b0a6e 0x14de24688cf024e 0xa94357cc0b0aad 0x54c197886d1c4e) (w 0x356c011853709c2 0xa96246858f119e 0x204c54884e30d59 0xd8c22e899f0da6))) (q (q (w 0x217c1f682db1c4e 0x120423d84230086 0xa94093886108da 0x12344678d5b1c52) (w 0x155c2ad85da8087 0x8c66c8c0b0aaa 0x389c270832f02a6 0x356c15280431712)) (q (w 0xa941dd848d119e 0xaea021c48d1ab6 0x135c2d7412785ae 0x1ba454a8829056e) (w 0x11a459780a10dda 0xaec02184af06f6 0x386a152c59311c6 0x238c09382a50bae))))))) (q (q (q (q (q (q (w 0x275c46684af09e6 0x10c25e84bf06c2 0x26145c842a59c32 0x99413886e31312) (w 0x138c2bc896f12be 0x127c25080a11596 0x12bc23284690802 0x12fc70c89d70576)) (q (w 0x2b2a197c0430b26 0xcbc1bd84f1077a 0x23341b082a5024e 0x10c25e84bf1c32) (w 0x2e3c5c484f2824f 0xd8450c8844854b 0x351c152837709e2 0x12f425f84af09b6))) (q (q (w 0x16ba093c043024e 0x2a5436982b514ae 0x138c28786b11026 0x386c35682d70a52) (w 0xd84404836306f6 0x28425e82bb13ae 0x252402184bf139e 0xd82152c1270836)) (q (w 0x106c4a489d70d42 0x12f425f8127054a 0x135439d41278086 0x49c02184c10e92) (w 0x49c16b87a2854b 0x1b542ae8b088577 0x14a45bd85af190e 0x2394257821909e2)))) (q (q (q (w 0xcbe09380430fca 0x14742ae852712f1 0xde450e84f3190e 0x12bc3f282bb065e) (w 0x12fc492836111ca 0xcbe0938043097a 0x1ab4271832712d9 0xde41f6839f093e)) (q (w 0x24941b088e5095e 0xcbc15284bd097e 0xa9602181270aba 0x2654423844d0261) (w 0xd8c1ee88170342 0x14a415d88e50f46 0xfb410cc1270432 0xa9427786ad093e))) (q (q (w 0x239402184bd190e 0x862152c127065e 0xa941db8a1d15fa 0xcbc4728043097e) (w 0x175c7134127824e 0x12bc2c784f3171e 0x10c4678d5b0aca 0x2e245c64219824e)) (q (w 0x49c4678d5b0432 0x162413286868433 0x25e460585910aae 0x389c277852905ae) (w 0x12bc011855d10da 0x8644308d5b0086 0xa96093858f119e 0x219435689db1595))))) (q (q (q (q (w 0x93410f85108577 0x87e16b85290342 0x138c2768e270d5e 0x38a402180230576) (w 0xa9410c88cf10c2 0x26f2021c1271ab6 0x10a0a8c37702a2 0x49c6ad88cf174e)) (q (w 0x32241fc8c8c8087 0x86662a8758824f 0x170410084b51095 0x379a152c55b0ace) (w 0x37d2197c5c10dd6 0x166c2ce832f0aba 0x49c47643b7864e 0x12360b286fc8847))) (q (q (w 0x326c193842302c6 0x289226ac48108da 0x1354081814b08be 0x32744eb44d58086) (w 0x2c940218bfb09aa 0x135e0b6816089ab 0x58402180ff15c5 0x14cc29883b70a6f)) (q (w 0x23f441485b30b62 0x212460a86470c92 0x34426f847b08da 0xede4fa89d70902) (w 0x10c437804107ad 0x16cc2998531054a 0x191c32488fd1052 0x23b419f859b0b3a)))) (q (q (q (w 0x344236832702c6 0x27d44eb83c10902 0xedc26b84df076e 0x223426f82d709aa) (w 0x10a152c0430046 0x13fc66b43b78446 0xa941db89d709ab 0x277422e882e89af)) (q (w 0x27d423d846d0432 0x33c24080d105b6 0x267c2938e2b0046 0x28dc32488290b66) (w 0x34416d846d02c6 0x14dc01180cf0902 0x135c4fa89d709be 0xa9623d8481054a))) (q (q (w 0x1574267c4cf0fe5 0x133c3ee44d7998e 0xa9626d82a4899f 0x10c01182d71119) (w 0x54c19384228a6f 0x201a211c04302ea 0x19d42ae84e71642 0x14a4482864d0c06)) (q (w 0x16ba2abc4f90b4a 0x1f3c2ab4565824e 0x1694326855d0abe 0x19244af88290aca) (w 0x110c51b83270c8a 0x108c23a84770912 0x108e021817502a6 0x157419385930c99)))))) (q (q (q (q (q (w 0x54c21187370e72 0x12a2211c04302e6 0x106c50b85578286 0x5bc0ba8c9b0846) (w 0xa9429b804309c2 0x1286250814a8847 0x58c39980bb15ea 0xc9c67d896502a6)) (q (w 0x13fc282874f1a22 0x12fc25e84c106c2 0x14dc0218423095e 0x49c3264423854a) (w 0x49e021817502a6 0x155e021855708cd 0xedc1b084ff1545 0x14dc19381270ab6))) (q (q (w 0x108c2708557082a 0x43c3a14127854a 0x1d541b08667138e 0x8c44681270e9e) (w 0x155c20a804302de 0x106c152842309c2 0x49e15284e10aae 0x12fc25e84d506c1)) (q (w 0x252093c423024e 0x1df43fa86d104d2 0x11dc25a85330f8e 0x8642df85af08ea) (w 0x191c47e832718aa 0xb5c51b86491052 0x2b0204ac023019e 0x31c4715421989da)))) (q (q (q (w 0x14ec0e2852f032e 0x1a8c0dd801709d6 0x16cc23b87990da2 0xb5c3e1877915aa) (w 0x20a412b8023019e 0x15d426b855d09f6 0xede1fc859d0b36 0x16bc29486511c55)) (q (w 0x156c26b8095076e 0x204c47e8829065e 0x28dc32286470c92 0x5840688849064e) (w 0x54c0b7817302ea 0x33c16b804309c2 0x25609382a50046 0x21241b780bb1bf1))) (q (q (w 0x58c0b2824d01a2 0x1bb43278a37067a 0xede02183271372 0x93405d8df90f19) (w 0x59419e80d11092 0x1bb44b2864f02c6 0x133c1db89b918aa 0x8c06782d70086)) (q (w 0x2f1c0b08327095e 0xede09389f5012a 0xd841b783d10f29 0x38ac20b89db043e) (w 0xaec27184ed154a 0x2541528023019e 0x87e1db812713ea 0x2ec57a8c670295))))) (q (q (q (q (w 0x54c0b180d1076f 0xc9c10f8c5512ca 0x2542578bc702c2 0x49c06789f505ae) (w 0x2560218023054a 0x18aa093c4191469 0xe9c3958a0504ae 0x10c0a9817302ea)) (q (w 0x88c1b0421f89a6 0x27f402189ff13be 0x277c0938223812a 0xa9604a89fd13fe) (w 0x26a471785910431 0x29c239825711da 0x1d1c3958a05064e 0x54c0b7817302ea))) (q (q (w 0x86616b84d30086 0x88c27084311469 0x27f44ef8131043e 0x1caa111c09513fe) (w 0x2cd43d943a788e6 0x134c16b87df088a 0xa941118131111a 0x2544ff89fd13be)) (q (w 0x1c5a04ac0430046 0x59c37f4223868a 0x1bdc50a42a582c6 0x108e021885f09de) (w 0x11d636380a112a9 0x323440383450fe9 0x25e21a2c8850b26 0x1d4c3a8855d0a52)))) (q (q (q (w 0x11de1a28965064e 0x1d4225fc0231815 0xdba111c7f10446 0x2222267c0231816) (w 0x22340d0824d08ea 0x200a23ac0230086 0x5bc0a984750446 0x10c44682d702ea)) (q (w 0x254267886d0046 0x11de25a8476899f 0xc9c327882d0dfd 0xd142d789770dba) (w 0x88e11185290aba 0x88c3a984770fe5 0xb5c43684cf0447 0x2540a9816f02ea))) (q (q (w 0xd160118043111a 0x11de02189eb09c1 0x11dc4eb83af0845 0x10a211c345012a) (w 0xa9411143b7876e 0x8c021888d05ae 0x14be4f48042899f 0x27942978063099d)) (q (w 0x10c2708bc7076e 0x13cc04a8b8f068a 0x123438e43b78846 0x88e2678223091b) (w 0x133e2d88dd90b65 0x14be39b88b50e69 0x305438b8cb90e09 0xcf41878d6f0a5e)))))))) (q (q (q (q (q (w 0x88e021880b0446 0x14be0218c3f029d 0x1b4c32786b30445 0x13cc5c784cf0dba) (w 0x8c021888d05ae 0x120425f852f00c6 0x25421183b708da 0x2522111c3450086)) (q (w 0x11821dbc47708ba 0x21ac1db88451b1a 0xd141118c3710da 0x259c37f4223812a) (w 0x371c0214345991a 0x18f2111c0950446 0x88c1dbc04313be 0x13945914423812a))) (q (q (w 0x200467d86d30856 0x2df4360889908c2 0x28646708d1114da 0x6441ae8501186e) (w 0x64c27f818d0a0a 0x122426c86290046 0x10c095844307b2 0x88e04a82230846)) (q (w 0x5e00b819d0389 0x4c400a83b70129 0x2fc457441c58446 0x5404a80430046) (w 0x63427f82230262 0x29d20e2c1c50a02 0x4c400a81c50772 0x24aa04ac0950446)))) (q (q (q (w 0x1e3426b88d914f6 0x19c0b3825715fa 0x3fc4248049006a 0x1374650816d170a) (w 0x34401180cf095e 0x2841aa835913e2 0x2b0c021837b08d2 0x135a0e2c9fd08fe)) (q (w 0x65c1978b3909da 0xc9c32388f111fa 0x5bc0ba8161146e 0x2840e284e102a6) (w 0x10c561837b08d2 0x11fc29b8023019e 0x3420e2c09513fa 0x1e3405d847502ce))) (q (q (w 0x3fc42480670296 0x1374650816d170a 0x1b7a111c9fd0086 0x1de42d7832f002e) (w 0x1bac47e88290f86 0xc9c12b86470c92 0x5840688849146e 0x54c0b7817302ea)) (q (w 0x14a401180cf0086 0x5c11184e0802f 0x14dc1c281c51c56 0x5e04a89fd08fe) (w 0x5404a8ba70261 0xfe46634015802e 0x192c4a883451956 0x1b1c3c940178686))))) (q (q (q (q (w 0x178413286bf061a 0x23f459c823f1416 0x1914323819711d6 0xec511834317e6) (w 0x2840a181450956 0x26d40ba816f02a6 0x8c021888d02e6 0x10c3f384f309ba)) (q (w 0x11fc26e85570836 0x5402184dd1166 0x43402140cf812a 0xc3400b879281a3) (w 0x191c1328c0f11fa 0x58c1a18a2108c6 0xcc64d880b095a 0x13cc5fd8067006a))) (q (q (w 0x279406889e3192a 0x223405080bb136a 0x10c26084af0046 0x10c2508466802f) (w 0xd0c5a9864a81a3 0x6d42918527054a 0x15542ad85690312 0x202c019846309e2)) (q (w 0x278c4df84ad1596 0x4345fd83bd1216 0x2ec00b89b513ca 0x33c27084c101a2) (w 0xd54021802308fe 0x4c200bc015012a 0x86444640cf843e 0x34602180230262)))) (w 0x50e3a484d30e8d 0x1b6c00b80d1019d 0xcf802e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,163425616602537183590800834566),(9,487301631484064890391735115939970007236679),(10,1785951),(11,14430093407),(12,247607957310063223078939590662),(17,1499231),(22,1094503917570736158),(33,1294431),(44,193138595101796551330933891078),(72,16443482301),(74,1638495),(75,87971601793169),(82,963870386016215063),(84,14351864157160289329175),(91,118477903405421912725274630),(103,13825744991),(114,7416487435122425118868),(126,222849156487367541195838472198),(147,133605428519125),(152,1753174),(154,11745468561),(155,1914089222441812010),(161,963883580424708124),(163,113811266068650),(168,118761685901513),(170,711654513233231905),(171,113811266068622),(173,6937153602757642903437406078885910),(182,10671595665),(195,14905419600110310195234),(211,10846928735012546469894),(212,10847144907794660253702),(213,10847144912192706764806),(237,13873609044021295382576),(240,129204428857486),(243,30225285546890752019488808),(244,1342130966160048171),(245,1342130966965354539),(246,842269349196734606),(247,129208053096635),(251,11677712430),(260,34714767381633774185717547384786136761868587696162),(263,1026919682966642856),(265,1067478468093370536),(270,1941645),(303,11879694480),(304,102815746965555),(315,11289668611578937106450),(316,11289920813158069854226),(317,11289920815357093109778),(318,8929264587446643253417),(331,126034796609696959604080660),(335,8966135553749580988598),(338,85771570913305),(341,73751338014049648795418772),(349,8966176091094768132296),(350,1089991520709853371),(353,828762946816860199),(369,1040432130981044275),(382,423370803921633306),(396,16617256657240110539194005292897812511),(399,824246703410585742),(401,127248408100490533333819430),(408,837753099548024890),(425,1022419932166873240),(439,133604085973038),(441,129205166907453),(442,12027736546106405347334),(459,1094502817254269082),(464,2028466291749516073564784185065478),(467,927825092095434830),(468,1486246156383649867),(469,423355959239458838),(487,129207784546474),(490,7896026205551489114135),(494,14698537135),(496,102816284008602),(498,1089991520709853338),(500,10847144907794660253719),(505,113812742193227),(518,57491443542417847953778846112267059206),(519,13356375013869389955087),(520,12470512451469814947858),(521,12470512453668838203410),(538,133605831123122),(540,1026942225773961431),(544,6863017556719449718934),(546,4243179026750512758839),(552,1612380482732572742),(578,4280068013498871275549),(581,788217906391629969),(582,702645114417455128),(584,1612413472376422503),(585,411078048925814595148352666896638757109794),(595,990912328639266973),(609,1026942225773822109),(614,12618090910408166268998),(616,14020367767013897895979),(618,1925349),(627,194620672491619),(628,194621209362531),(629,194621209395299),(631,15705358563),(632,16242229475),(633,16242262243),(650,13208332681419566997542),(651,100949106358957323512569887),(658,1040455773099507878),(661,27506272499040244306853919),(667,778297),(668,128108541313191),(669,15638003880),(671,7708172336237054321208571025776666),(677,238048025772061),(689,1630397080600928354),(691,15906717868),(692,15906472108),(693,58830449524778),(695,932341340804661275),(702,1094498968896454834),(704,12765845008632473411666),(705,963870386016690230),(720,1040455772025569327),(721,16443408564),(724,109415424419900207481585771),(732,128107870232736),(737,3539038),(738,1751936541212688390),(739,14698537102),(740,1769950939722170374),(741,1540348726613663766),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(748,1896072624640409638),(750,3514655),(751,3547451),(753,133605830852786),(754,51680737878048),(755,126458401571015),(756,51680335159311),(757,3383583),(759,2744607),(760,133603280773303),(761,3547423),(763,3318049),(764,3350817),(765,14499591230488700059682),(766,1032515441575013017177448480794),(767,14794739135668052885538),(768,14499591248083033849922),(769,3187043),(770,113811198918822),(771,3186983),(774,15638143153),(775,3187015),(776,3186987),(777,3948026603128125538351),(779,3350827),(780,2213825487468602114080),(781,2973999),(783,2482270),(784,3547439),(785,3186995),(790,2213825487468602064910),(791,16624574905800796888285198),(794,118208171548814),(795,1094503917571088550),(796,423371354281492506),(797,355801964828901393),(798,120960977592479),(799,129361814882669232803545114),(800,423388948615282714),(801,10551929453568162258970),(807,3547457),(808,133606502392039),(809,102815075917974),(810,14647165200672710262850),(811,3285347),(812,129207784661199),(813,14942313105852063088706),(814,15052993570294320398402),(815,3318109),(816,128652524994639),(817,175925820325935),(818,226503422312496),(822,3481935),(823,3514703),(825,133056746512539),(827,396364600662482975),(828,117570471193471488694116358),(830,16616688732437931716369072554770653190),(831,3449175),(832,136128068501605072126751667825461470355474),(835,486445388296241199),(836,32342234076958386819817532),(837,2842911),(839,3514715),(841,247616118703174372530829410332),(842,940939013525358918276846411805),(844,14942313108601580388418),(845,13873608931871378169917),(846,67133518563449852033142546417290903586),(847,63778923020382),(851,134702725243035),(852,122406174417886809864421391),(853,14698537119),(854,133605831114962),(857,3383659),(858,282280555275775397087943393298),(859,3481963),(860,2028404385075001391856204877389847),(861,1441184320109936669),(865,129207784399023),(866,111838699131638170830815314),(868,1094498966547349654),(869,203417369329714),(870,3449203),(871,202317388120111),(872,32946327961798488759795746),(876,120960977551517),(879,4317029045194266574882),(880,423369154452783121),(882,104575551798932480008347677),(883,120960708771993),(887,1040450275608510671),(888,8966176092744169619654),(889,3121246),(890,4243215057748501389391),(892,134706080940236),(893,34456821090472030252523526),(952,102266795696182),(957,52174511276858908223245567086349860904),(964,1089997559969808440),(967,111829881547431942942285874),(971,1072111691360831840131811246127),(986,963872585039945786),(1028,1094495120471548102),(1029,11678122033),(1030,196819561537603),(1031,196819561537571),(1032,11142049619144025038865),(1033,3383655),(1034,2629919),(1036,15772434639),(1037,1612380482799722594),(1038,11437373169657520209951),(1039,51681073430560),(1040,10551947470165694996502),(1041,113813010899089),(1042,28411823012470417455759374),(1043,102816283074587),(1044,3449209),(1045,15089887043596923011106),(1047,1094503917638443206),(1048,1026940026482163865),(1049,3383599),(1050,206715971493976),(1051,8486484160886587252763),(1052,3506270),(1053,103916131229862),(1054,423355959239426062),(1055,3383390),(1056,57180913598520),(1057,599233709697994210938191503560),(1062,63777983365176),(1063,103366643802266),(1064,3481959),(1065,63778587394136),(1066,51681006313504),(1067,86441553765684210439553055),(1068,1089991520709894331),(1069,13893189703),(1070,87421711728782),(1071,127008023109834),(1073,1094495670428688586),(1074,133605831188693),(1075,3023207),(1076,101167350997015),(1077,1695942),(1078,15503909071),(1079,111611168940177),(1080,1695899),(1081,1094501165839081626),(1082,14765744335),(1083,15839617231),(1084,129206509478030),(1085,129758144512043),(1086,1058448728514674830),(1087,11142297321521979711530),(1088,103366643630123),(1089,1094477526137757846),(1090,133051376902172),(1091,1094478076094898346),(1092,175925618925600),(1093,13892698183),(1094,12215115830),(1095,96722109052197495193927712),(1096,8670739917045080899614),(1097,101167352135703),(1098,932341891634348191),(1099,10551947470165694996494),(1101,6863017558368784269427),(1102,1040440377856114857),(1103,11142315338119512449038),(1104,87421241925774),(1105,282280554095039643588122443794),(1106,968374535870169230),(1107,170427993702438),(1109,175925820325936),(1110,208914457518133),(1111,202317387653161),(1112,522476937382658096),(1113,129207382007967),(1115,129758144102575),(1116,2629947),(1117,30226244894692669781458960),(1118,1044962122311065775),(1120,968361891486449817),(1121,100066027577372),(1122,932341340871843994),(1123,11437373169657520111647),(1124,3449143),(1125,3121473),(1128,3383643),(1129,3416379),(1130,86322065391674),(1131,3121499),(1133,3440734),(1134,113262181089338),(1135,238047958810662),(1136,3481903),(1139,7896026206101379940494),(1140,6973711533059362496566),(1141,3383607),(1142,522465939313590304),(1143,2629943),(1145,3383639),(1146,1441182120482701329),(1147,3800452647788931833870),(1148,103366643802269),(1149,1040432131183337622),(1150,3416445),(1151,113810192195741),(1152,932341891634380959),(1153,963869287847886934),(1154,14315123807345938333762),(1155,96218677297307),(1156,120960977592474),(1157,96218006151322),(1158,133606032556210),(1159,16309330098),(1160,12617998514),(1162,96217939001494),(1163,102816082550934),(1164,1062978718233223343),(1165,175924612169745),(1166,1094504467595583658),(1167,3416411),(1168,127008023109774),(1172,11812593830),(1174,1044962120432017583),(1175,1040432130981970062),(1176,1040443126635159694),(1177,927828394320977935),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,51680267993117),(1181,1035930179346415677),(1182,1089973374874959933),(1183,118210788794518),(1184,196819494158374),(1185,8633787858466026315806),(1186,8929278060856559296542),(1187,534855084556336815274632355976),(1188,16309330130),(1189,102816149790879),(1190,113260167282749),(1191,8486340030308973068315),(1192,3481969),(1193,1035948325181448397),(1195,481935191867514909),(1196,8929260079450915717270),(1197,792727553399988360),(1198,108202661326189092844003375),(1200,12416630957),(1202,522468138336845856),(1204,8486484158686758821927),(1205,3121515),(1208,103366643761203),(1209,11437828105237896192038),(1210,102816753819802),(1213,14955417426364607916704153666395979791),(1215,2213875032012842336282),(1216,16617195854582279560451134474103775238),(1217,247607957051759260403119570950),(1219,3416435),(1221,2176931996571732779034),(1222,87971601694747),(1223,166029410222094),(1224,13208332681418425950255),(1225,1360178899908419598),(1226,31435871654542306642878486),(1227,15772434587),(1228,129207314800782),(1229,15772434575),(1230,788225053955334286),(1232,1058448728581857422),(1233,13651108582383788974135),(1234,355810211233259542),(1235,118211393175753),(1237,7600878300365559554063),(1238,103915594293390),(1239,96218677321870),(1240,11585073225236054728730),(1241,3416427),(1242,12215058489),(1243,30225396254380090710122536),(1244,208914390679612),(1245,86441664446142054620454934),(1246,118211393167510),(1247,1094495120404332698),(1248,3449191),(1249,127008761389254),(1251,129207314784410),(1252,87421711761550),(1253,129207314825421),(1254,824254950418817166),(1255,8412710711340798935190),(1257,118211594494102),(1258,99517681959056),(1259,125358889951436),(1261,1026942225236975816),(1262,8966176092744169717970),(1263,125359158419656),(1264,1693417237404647449),(1265,121506706440334),(1266,121506236194840),(1267,51681073422368),(1268,113810192195726),(1269,14832754847),(1270,129204361674911),(1271,1914089222441615402),(1272,8412683683694915084441),(1273,1035928531555958934),(1275,15369650290),(1276,58830181072956),(1277,1094477526070509718),(1280,1094477526070542490),(1281,1053959974374162527),(1282,963883579619401744),(1284,12617969311018801094687),(1286,1558295504352436253),(1287,87421510361230),(1288,10671571089),(1289,119311374598343),(1291,1094495120471548054),(1293,1094498968963555482),(1295,100065222451254),(1297,93468153200689),(1300,133056142303399),(1301,113261912653878),(1302,63228227551288),(1303,118761685434451),(1304,481935743771099215),(1305,2028466290842674116885172300431366),(1306,14765744338),(1307,175925618802717),(1308,199018786078794),(1309,109412682498185),(1310,247615514129579597174357114886),(1311,125358889861273),(1312,12765628834200219279389),(1313,1094503917570973879),(1314,86441664356061815668711446),(1315,109963579097225),(1316,940931147612221364751787589666),(1317,716156463458951310),(1318,1020159310126485702345331540002),(1319,24696946729),(1320,1099011914909311159),(1322,986376289995956366),(1324,102815746965565),(1325,1094503914618151066),(1326,720662261774008456),(1327,126455716888743),(1328,87421510336545),(1329,2028456387322359838346025126608914),(1330,3468397745861227175958),(1331,3407966),(1332,63778922938460),(1333,226507180834876),(1335,8486470664938361307336),(1336,423370803787333661),(1337,100065222270992),(1338,1035945575932575944),(1339,103366643630131),(1340,113810125045910),(1342,3473502),(1343,13893189777),(1344,1026924631440031901),(1345,87421510402081),(1346,3514711),(1347,1058448728716075162),(1348,129758144454826),(1349,1094477526137757862),(1352,196819494387782),(1353,423371354281426970),(1354,3547447),(1355,423369154989801494),(1356,990912325283471514),(1357,423386197420032025),(1358,120960775823505),(1359,1053962165746786371),(1360,13356541721272637874250),(1361,15839617250),(1362,8486475169637500305608),(1363,8929075414271926919334),(1365,51681073496096),(1366,824256049930616982),(1367,1094503917571096746),(1368,103366642786331),(1369,1526756559844163590),(1370,1695815),(1371,69521204589668203077492895),(1372,806196014372839450),(1375,3468397745862233817119),(1377,8929264583050610270409),(1378,526977238139502632),(1379,13892698187),(1380,12765561280205473407007),(1381,129207784677578),(1382,262473513392659557448776220706),(1383,544757696257672149703024877708),(1384,1842027227269890082),(1385,51680737886240),(1386,4021863132213474132002),(1387,16617195862012337906097615151594356742),(1388,486439341317816352),(1389,66498742218954119836795020),(1390,134702725243058),(1391,100615380738087),(1394,127558852591655),(1395,127000640020519),(1396,8560329705972183711912),(1397,1094495670428688589),(1398,238048294404128),(1399,127558852821031),(1400,1035945575932584136),(1401,129207783759947),(1402,972895731106177177),(1403,101167351095319),(1405,1089973376687325334),(1406,1094503917571113162),(1407,129207784538314),(1408,792372905794208177751364730894),(1409,12766097270135124099163),(1410,120960977617099),(1411,8633724794875492786192),(1413,208914994782300),(1414,8929206035155875692742),(1415,1666456668710273139),(1416,1058466322848276625),(1417,1094504467595583690),(1418,972895730301067417),(1420,129207382007965),(1421,1378133375638200343),(1422,120960977158287),(1423,247616118703174374180096851996),(1428,1630361895557636173),(1429,720661162262364296),(1430,69823878770938177635631308),(1431,208914927673436),(1432,1094495120404332701),(1433,986391133470056598),(1435,129207784669403),(1436,127008761258150),(1437,9039940540592490430638),(1438,16443408573),(1439,8929066404873313271962),(1440,1089973926376063130),(1441,6715326463252474626078),(1442,8043744286519219970071),(1443,129205234262173),(1444,226503153811488),(1445,1090000317138518221),(1446,51681006321696),(1447,21475319849),(1448,534854176828936409132123234454),(1450,175925820325920),(1451,175925820260384),(1452,522480785271013458),(1453,232756605736840407239085965329),(1454,67297968288518243326667563546578108422),(1455,14295613486),(1456,87971601760283),(1457,8006855317920656318642),(1458,118211594469399),(1459,932333094333194376),(1460,1094478076094898330),(1461,1914154643182379078),(1462,9003105606939157643476),(1464,127005875372207),(1465,129206509478086),(1467,932332544577454225),(1468,6863008500583537827867),(1471,932333094467485841),(1472,1035947225669820618),(1473,14698537158),(1474,87971601817742),(1475,8412701696994047139994),(1477,8929206035155875651785),(1479,1089998118585032911),(1480,208914927550524),(1481,1842027226665984034),(1482,10551929453568162258958),(1483,66498483964537087903039633),(1485,15772278926),(1486,1026942225639629000),(1487,127006881923177),(1488,1094503916765667511),(1489,15772278929),(1492,14021182880059786469424),(1493,1058470169796755610),(1497,100067437764751),(1498,12618090910408166268950),(1499,1711427238203187229),(1500,13872987471405342195766),(1501,129205167079578),(1502,123615100291544634567647238),(1503,21475270688),(1504,1711543786435682336),(1505,14315123789751940145186),(1506,122407096840658888262115334),(1507,125359158263965),(1508,14905419600110645796898),(1510,102816485294234),(1511,819754099772031030),(1512,995408229805039670),(1513,1094503917571219669),(1514,119861331804371),(1515,1035927981598785678),(1516,124807925784691),(1517,102816284008621),(1519,7342524800849396482188),(1521,463919143889264672),(1522,1040428282691272873),(1523,96218677100583),(1524,1896072624640639014),(1525,4243174508307478405146),(1526,103915862720668),(1527,103915862761628),(1529,2066283060625804623894),(1530,1094498968359354550),(1531,96218408771726),(1532,17833685152318268350078998),(1533,120407261962385),(1534,1035946125889749142),(1535,1094498968963571890),(1536,2028404386888390116774549011972102),(1537,1089973926376104090),(1538,968374536943952026),(1539,1040432681274695830),(1540,101717040857265),(1541,118211393011887),(1542,2029358041783033077782),(1543,1040455772025569454),(1544,113810192195729),(1545,1441184319573041169),(1547,15906611372),(1549,1040450824424702118),(1550,1040455773166624934),(1551,8523413693780991590574),(1552,1666447868322136114),(1553,8929260061856581927062),(1554,255045873673483133110347685906),(1556,837748699420827695),(1557,111829918476942290041921591),(1558,129206173646957),(1559,11031603344631304355874),(1560,1878064824006098994),(1561,423364756406353958),(1562,11437499272096421175334),(1564,977399330801049742),(1565,3652689537967054798854),(1566,1044962121573064870),(1568,8523413693780588937390),(1569,1067464173972308110),(1570,51681006338090),(1571,206715904393272),(1572,202325776760880),(1573,1040450275608436886),(1575,1072111691360620170398830813226),(1576,481939042373025852),(1577,1040450824827379878),(1580,601709891971126388097375912136),(1581,1089970077414260850),(1582,96768768688283),(1583,846779546095444138),(1584,1058472916629209118),(1586,133055739805907),(1588,810742502202261534),(1589,86871082917918),(1591,1094503917571063974),(1592,1094503917638443174),(1593,8375664084311025746090),(1594,101716571013289),(1595,121510666354899),(1596,842269349196808334),(1597,87421443293326),(1598,100615985504398),(1599,224308023312483),(1600,282281160255261575416230772770),(1601,73148092607368896418406554),(1605,133056611393645),(1607,103366643679391),(1608,7600878270131204579382),(1609,8486321992267675230262),(1611,113259898404881),(1612,85771571290140),(1615,6494015114102747308174),(1616,121510666248348),(1617,128653464543262),(1618,7969961829223346978968),(1619,102816149790865),(1620,108202698242195238399959087),(1621,202317388111920),(1622,202317388111919),(1623,6973711525362110013470),(1624,8043492043707663343646),(1625,12765628834750780792858),(1626,990912328639144093),(1627,599232500292505206097327014088),(1629,1094503917571219657),(1630,8523233530552564129959),(1631,170435509936178),(1632,238055475044402),(1633,8523413685532976595112),(1634,968376736504078478),(1635,128656685768782),(1637,73450914556265487358607560),(1638,13208386729564038815782),(1639,62266653421680964301078556),(1640,113261912113209),(1641,96768767614991),(1642,224308023345251),(1644,1695915),(1645,788216805805645854),(1646,11812593819),(1647,127008760987814),(1648,819754099772031033),(1649,824246703410593945),(1650,87971601719432),(1651,96217938968721),(1652,129207784276138),(1653,1035945572240769113),(1654,128658296356969),(1655,13355924648408021327914),(1656,968375087236792473),(1657,1094498966815842487),(1658,8966171564952333508777),(1659,13651113095330339184727),(1660,1026942225639727261),(1662,1089970077414260853),(1663,133054732566642),(1664,1414162721943052317),(1665,124806650757288),(1666,8412557571359201657000),(1667,1089990967061004381),(1668,1099011915513651410),(1669,111613048217770),(1670,206715971493944),(1671,1058449279075877039),(1672,1099011914909573335),(1673,990912328102273181),(1674,9002956961759147999262),(1675,129207314825403),(1676,842273747780321437),(1677,842269899086995622),(1678,15052993570294521724994),(1680,1040432130981970075),(1681,7932924197298468274200),(1682,68613513974664914764382374),(1683,1878064824006230066),(1684,15772434607),(1685,711647909250457630),(1686,127008761110703),(1687,1040432681274720431),(1688,63228227584060),(1689,73448811005867911578877978),(1690,8486430102296889712670),(1691,1094501713648107550),(1692,1040418382992457758),(1693,7626473246008580983934069625913378),(1694,111829881506892948957519927),(1695,8523364137141049614495),(1696,11437499272096421175318),(1697,133605361377451),(1698,208914390679581),(1700,83572548034584),(1701,1026942225773945039),(1702,927840490828922958),(1703,8486430115490425069607),(1704,981870484633411611),(1705,792721505079361551),(1707,963853886832238615),(1708,711654509138894875),(1710,6862891406993494630427),(1711,1878060425422651434),(1712,1035926881885814886),(1713,126455515504777),(1714,8966144560948835467414),(1715,247616118481759394950677676038),(1716,175925887361056),(1717,65288783422209257534333078),(1718,777516413555760094553181634604),(1719,103366643671197),(1720,747786514375139103323181146126),(1721,1630361895557357615),(1722,6420241644757493858444),(1723,1035914785915191329),(1724,1099011913835569335),(1726,1067448230181216398),(1727,13873005512194010202168),(1728,6936696433977169420381),(1729,13872987473606244515896),(1731,12617998387),(1732,13873608925271153901616),(1733,747786513489713412628992614414),(1734,10738180185),(1735,7600896314764337471503),(1737,222109000056931),(1738,1396146124410445865),(1739,1711497066184605756),(1740,129207784661167),(1741,981883686357368922),(1742,747805852612901954708832616486),(1743,810742502202146832),(1744,14496825437),(1745,8929210537654111912079),(1748,14020579451587936239676),(1749,56826155070416369027842188),(1750,8966176086145354850458),(1751,792721505884709006),(1753,1040450275608486038),(1754,56631157784632),(1755,119310837670039),(1757,202317321003056),(1758,708167594684214036332414230550),(1759,63778855829596),(1760,1040455771018895529),(1761,810742502202245148),(1762,87971601817750),(1763,15772278943),(1764,968374535937319057),(1765,118209782218911),(1766,14020579417504619397136),(1767,846779545692618803),(1768,981886983817895994),(1769,8486331036855090684078),(1770,113259899387928),(1771,1067482319471222954),(1773,1040455771018879144),(1774,14020615452898238103580),(1775,14020615486986320183356),(1776,15772278959),(1777,15053070140284078719042),(1778,70730204065628346663690270),(1781,129204428857489),(1782,166029410254886),(1784,96218006151318),(1785,6899906530270782922905),(1787,1094501165839081629),(1788,788217356233130129),(1789,56523849801454888566390798),(1790,102814739316764),(1792,56825306493165181198278796),(1793,11745411121),(1794,824246153520562329),(1795,6937183316948720518830955654995990),(1796,203417369329699),(1797,91277847339953085911261215),(1800,2312442299146564760276648040136722),(1801,96218677207089),(1803,856725236946700783730016108570),(1806,927825091356794911),(1807,14765719585),(1810,102265050865722),(1815,69520835370998921882370080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x346502801d19c9 0x5160b1816513ca 0x26e4376864f067e 0x50c193888d05ae) (w 0x25401184af0982 0x5402180171406 0x2b947174161819e 0x29c0b3825717e6)) (q (w 0x28120e2c4d30e56 0xe4416b81c519ca 0x4c444684870732 0x5840e2c4e10b72) (w 0x5c04a80430046 0x2b542d94161819e 0x192447e88290b82 0x28dc2cd859d0c8e))) (q (q (w 0x866239816311da 0x2fcc3ed81970c6d 0x112c22684eb1522 0x196c12a85b30d46) (w 0x17042af86df15aa 0x167440988fd1052 0x191432386490b36 0x15d41c28a3712ca)) (q (w 0x1f0c3eb82d70a7a 0x34210fc4d30ef2 0x8644f2821f02ca 0x134c16b87c30ef2) (w 0x50c1938131111a 0x10c01184af0982 0x58400b80cf012a 0x10c01181c5002a)))) (q (q (q (w 0x3460678017012a 0x5863f584d30fbd 0xc9c29b814512c9 0x10c25784c10286) (w 0x164c0678015012a 0x107c25440cf802e 0xb5c22287b3021e 0x33c098888d09a6)) (q (w 0x10c01180d102c2 0x5c00a809506ae 0x5c4f58042802f 0x5c31e80428047) (w 0x1efa00ac023002a 0x1c7200bc7431a8a 0x7e45eb4023864e 0x2560858a108087))) (q (q (w 0x38407382a3013d 0x346152848c819f 0x43e39381630e85 0x12640a1c9b90fe5) (w 0x51600a88fd123e 0x1bfa0b0c0151685 0x1cca0e2c15f02b2 0xcfa10cc7a90146)) (q (w 0xc5c515821f85ae 0x1d84518876c8447 0xb545ad432f8eca 0x1c9c38482570146) (w 0x540a9817902f6 0x200c02b88f6868b 0xe6600a876d0f5a 0x5160508a2f0289))))) (q (q (q (q (w 0xede39781630e95 0x108e3b281590e95 0x26e2222c15d0e39 0x1b8c2a38cb305e6) (w 0x20e441f86b70d1e 0x112e00a855d14fa 0x34ca226c3170285 0x132a230c0151572)) (q (w 0x194427683d110ca 0x11de00a8b4c88eb 0x8c2246c4011461 0x8c600a81a10c3e) (w 0x1182250c3171b51 0xe9422544ad862e 0x202c69f82228897 0x193c5aa82cd169a))) (q (q (w 0x522111c0150b86 0x37244da80bb00b6 0x193c5aa822302ea 0x12bc25680eb0b86) (w 0x112c3a94223802a 0x133e12b8718897f 0x193c4da88ab0896 0x54c46080150b86)) (q (w 0x88c0a98dcb02da 0x12b407984bf01d6 0x12bc53388fd0942 0x112c3b64223802a) (w 0x299c47e84a10446 0x2cb2111c015095e 0x5434444d39292 0x88c07c84ac89af)))) (q (q (q (w 0xe145244223895e 0x1fec18b84d9978e 0xd241d287fd0f06 0x3cc24b84a1097e) (w 0x12b4327891f11fa 0x5425785c314ce 0x12b66508ab68943 0x12b425fc16f1b89)) (q (w 0x100425044ad817e 0x88c27788650d5a 0x88c379844c8447 0x1182111c015095e) (w 0x1d1a250c31d01e6 0x128432788fd09b2 0x1f5c25785c314ce 0xc5c3ec87790f86))) (q (q (w 0x69461d44d9802a 0x12b428785130e82 0x35642b0859d06ce 0x16fc524852901f6) (w 0x2d3c3a884610b82 0x1d3439e8745062e 0x128411184d908ea 0x23f42e1864f095e)) (q (w 0x5446d89c114ce 0x2f1c1c286d088c3 0x144e3fc87cd0f02 0xd9c35284eb1521) (w 0x203c4068a490baa 0x12bc5a785130a52 0x166c328856109f6 0x17042df855b0b3a)))))) (q (q (q (q (q (w 0x193c29e8575095e 0x270453388fd0b86 0x2bf21b3c01511b6 0x144e00a89dd1606) (w 0x88c26c831706cd 0xb042f1422388c2 0x15a459c8469031e 0xd9e32884ed06f6)) (q (w 0x118616c819d056d 0x193c47e83f71491 0x1f1c25785c314ce 0xc5c3ea877d0fda) (w 0x532111c223002a 0x235c65944d98066 0x564222452f9372 0x88e26d8222888b))) (q (q (w 0x1c3229bc3a51471 0x2ba22abc76102be 0x159627f818d0a02 0x31022c7c24d0679) (w 0x356417c45b989da 0x252424687fc8baf 0x26d41a1448d8fb2 0x29441418b3a8bb7)) (q (w 0x545698bd08bc3 0x1ab427185368c3f 0x1b8c20086298d66 0x1d0c193801709ae) (w 0x2aaa00bc7b30f7e 0x2f42315c015136a 0x37ea31bc0150bca 0x17040758ca300ae)))) (q (q (q (w 0x191c47e85fd1b52 0x18f600a824d0682 0x58c0b280950df9 0x37f450882a4812b) (w 0x25609580950e3a 0x111438f81630e75 0x1d1c5188752854b 0x299c48f849901de)) (q (w 0x323a197c015065e 0x11166e5862b061e 0xe942ae8d5f14cd 0x7744a683270ea6) (w 0xc3c12081f718be 0x54315861f0c6e 0x2f6c41d83328c3f 0xdba31bc9110366))) (q (q (w 0x244418786370c7a 0x3284222861f0506 0x12bc11180170996 0x1a9c2f1463789ba) (w 0x187c141887314a2 0x5c265863709de 0xa9230fc4af0446 0x88c00b861f012a)) (q (w 0x2ec329461f895e 0x36a231ec1730c6f 0xeaa323c0150de6 0x51600a8a67028a) (w 0x51407789f90ea5 0x28e20a2c01502c2 0x36fc12a89b3158a 0xc9456983a514ce))))) (q (q (q (q (w 0x2f444a683270ea6 0x193600a84af028a 0xb2c234851b0d91 0x141c3268283017a) (w 0xcba28dc63d0902 0x328428d8aa50802 0x187c31e84810996 0xcbe2578223002e)) (q (w 0x5643b686f31a89 0x1644550451b802a 0x299c6df8a311366 0x146c3a38753074a) (w 0x18f4197851b802a 0x88c25780170c3e 0x14dc4b58d44802f 0xcbe3d987bf0e86))) (q (q (w 0x1d02222c4451949 0x51419388c3152e 0x51600a84450c7a 0x51428d8af50129) (w 0x9941978d7909ba 0x273c2c584e30142 0x10cc21e886508f6 0x12bc00b835f06b6)) (q (w 0xb5c2a540178446 0x25600a879d0b86 0x4f20a2c0310295 0x17cc12087091aa6) (w 0x3bc2e1881f0c76 0x1ecc04a8dcb0eba 0x25600a8743064e 0x1d7405d8381127d)))) (q (q (q (w 0xf4c04a810f02b2 0x88c3a18ca10996 0xcbe2198a6e812b 0x11d419784dd0129) (w 0x155204acca1002e 0xf441e6809503fe 0x328423a832f0996 0x18dc3974017802e)) (q (w 0x2560ac81630eca 0x12bc0a1c6f30285 0x5400b874b064e 0x540a989e687a7) (w 0x111404a89e6888b 0xf441e6891906de 0xf4c23a832f0996 0x5c3db874b064e))) (q (q (w 0x5e00a8ca10446 0x1d8204ac2610569 0x35a2130c747141a 0x404485436f9196) (w 0x2f41a98cf287a7 0xa0c0d982cb1516 0x111618788f886a7 0x14dc2dd8a4f1589)) (q (w 0x23444a886b70dc6 0x135c24b83250d1a 0x11d600a855d074a 0x131c2648cf909a5) (w 0x1efc23a84010a37 0x141c25787bb0f66 0xc2448f85808a97 0x54323830f14ce))))))) (q (q (q (q (q (q (w 0x12644138a488b03 0x20fc48f88fd0c8a 0x1f3c3c187fb14ce 0x2f1c1c285811462) (w 0x100425784ff0b0a 0x232465f461f802a 0x2f1c46d82651672 0x12bc3ec87a10b02)) (q (w 0x2a0447c4581802a 0x18de5e38b39035e 0x18dc23ac4750ff9 0x134c200861f0b02) (w 0x141c257835309b6 0x146a1a9c4c9098e 0x2f1a269c4ff0c3e 0x11d426983531882))) (q (q (w 0x100428384af0b02 0xd4e26384d30d5a 0xd4c52880910be1 0x88c00b854b09a6) (w 0x11d608c83e086a7 0x1512269c25503cd 0x26e228dc7dd198e 0x361c54b436f86de)) (q (w 0x542f887a505ae 0x1c4400f839c8a8b 0xcac6cd83f90a6a 0x11a405085450652) (w 0x1fbc67c8bc706f6 0x88c1a987d50f6e 0x28c43df401f802e 0x23e41a9c4af0f66)))) (q (q (q (w 0x13bc43286ad0802 0xe761118017003e 0x17042df87830dbd 0x23f451883850376) (w 0x191c54f8bc7032a 0xca4195848d14ce 0x1ab420084af061e 0x123600a84ef10ca)) (q (w 0x14d66638cad0fb5 0x14d4518824d0731 0x17840fb883f0d7a 0x12346b784af073a) (w 0x2194356840106a6 0x5c111801f09de 0xc3c0a14353802a 0x1e920a1c015095e))) (q (q (w 0x178402b824d11ee 0x35bc47c87650f22 0x1fc427788650286 0xd4c3ea87b7002a) (w 0x7e00f80170446 0x50e14184750be1 0x16dc6558b931a39 0x360c3de82950b36)) (q (w 0x1af436985131492 0x20fc48f88fd0c8a 0x1eec3ce82d714ce 0x543d887b90eea) (w 0x144402e8be686a7 0x14a446d89c111ba 0x34a427184ed0f7a 0x54111801f03fa))))) (q (q (q (q (w 0x131c25783528733 0x1eec5e383850992 0xd9e1b3801e86a7 0xc840f5819b185d) (w 0x2924116822f064a 0x363c47e864511c2 0x12b4533883f14fa 0xd4c12683670f7a)) (q (w 0x132467c8bc7070a 0x7c29e8017095e 0x1ec43dc87750f76 0xe6411187b303ee) (w 0xc3c62f4353802a 0x3a21b3c33f0482 0x50c2c28ca50042 0x2eac1868d0318e6))) (q (q (w 0x464194811d0656 0xd8426e83d311f2 0x131c26484d513ae 0x8600f81fb002e) (w 0x4661e883cd1231 0xaea0a1c02106a5 0xe6627685650b72 0x292412685291b11)) (q (w 0x1f0c3bc87db19a2 0x191453388fd0fae 0x5441f86d30d7a 0x13640508094873b) (w 0x404446814b05ae 0xb5c1b9833c812b 0x20fc322801f002e 0x61a080c015049a)))) (q (q (q (w 0xb7c19b81a316ba 0x14a402b8d89045e 0x1d6c52483250642 0x1e7c3b987a70f56) (w 0x12bc1ce824d0202 0x7dc5e3838506a6 0x20e42ee8a6711fa 0x20fc36986bd0c8a)) (q (w 0x50c1cc8a7d11c2 0x25400a8017003e 0xd4c46d88c909ba 0xc8a04ac015002e) (w 0x135404a410185ae 0x290c6fb4095803e 0xd4c00f8017012a 0x50e499822c812b))) (q (q (w 0xc8e219843d1af1 0x684294810111b5 0x842dc87910fe2 0x1fbc00f8017178e) (w 0x2543d282230f6e 0x235452d4021802a 0x88c01080170f6e 0x179200bc095003e)) (q (w 0x594380401f802a 0x2ec52540218e76 0x88e1b38342812b 0x1db21a9c0150c81) (w 0x71401043679962 0x5c1978cb68043 0x2f1c67c8ac2838b 0xb34132897e86e7)))))) (q (q (q (q (q (w 0xe660d98c070596 0x4fa09dc0150275 0x5422a413f802a 0x4f600a813c873b) (w 0x126a0a0c0150281 0x5424c43d1802a 0x115600a849687a7 0x116a22cc01508b1)) (q (w 0x5422b445b802a 0x11d600a849c88af 0x20f21f5c01507d5 0x54412448d802a) (w 0x126600a8938892f 0x291224dc0151459 0x5454b449d802a 0x144e00a8a9a895b))) (q (q (w 0x121229ac015107d 0x544264485802a 0x152e00a869e8a8b 0x236a2c0c0150b85) (w 0x5453345b7802a 0x170e00a88388b73 0xbf22f0c01514f9 0x541d542fd802a)) (q (w 0x179600a86948757 0x31120fbc01503ed 0x54372461f802a 0x18ee00a8b588c6f) (w 0x214a31ec01514e1 0x545344641802a 0x193600a8d308c8f 0x34ca31cc0150c71)))) (q (q (q (w 0x545694651802a 0x15ae00a856a8ca7 0x184a29fc0150a7d 0x5442a4613802a) (w 0x19d600a881e8ccf 0xc622fec0150bf9 0x546194319802a 0x1a5600a88f68d13)) (q (w 0x2a4a2f4c0150bd1 0x5455f469f802a 0x1a9e00a89e68d43 0x1e22357c01517d5) (w 0x546da46bf802a 0x1b1e00a8dbe8d83 0x36f20adc01502b5 0x5442046d5802a))) (q (q (w 0x172e00a85ca8daf 0x381a36dc0150dc1 0x5453246dd802a 0x5600a89ba8dc3) (w 0x170a372c0eb08e9 0x277c0e246e98d1e 0x1bae11d81f6838b 0x1d6a376ca8508b1)) (q (w 0x116a1eac0a507aa 0x8f40fb46f38802 0x1f5420482608def 0x20846ae42618fa6) (w 0x13c09f47058276 0xdce26083728eb3 0x1e261208b7103ed 0x13ca3c6c3411ad2))))) (q (q (q (q (w 0x96411c852503e2 0x1e4e126879a8f23 0x8aa3cac0ed0279 0x6fc6004799837e) (w 0x8bc1168085001e 0x17cc310813f027a 0x1e6424941bf8522 0xd0c0df83408927)) (q (w 0x188458041bf8c9e 0xc4419e47998c9e 0x77c2e88187059e 0x8bc1168199033e) (w 0x170a0efc64f0c42 0x1f960a087a38bba 0x61a3f3c10b1775 0x193c52645f78bee))) (q (q (w 0x203618b85810a6a 0x57c3b789eb19fd 0x30b45db48178e36 0x1f0440385350dc6) (w 0xdc08587f50a5e 0x28445fd886f01d6 0x5b43aa8327095e 0x1f7a297c153102e)) (q (w 0x2d9a297c52f13d6 0x1d545e3801d02a6 0x205c297876f02b2 0x2d1c40348179002) (w 0x175435284e90a6e 0xc946c485330a52 0xc3c19c83370642 0x1b8c35b87c11492)))) (q (q (q (w 0x203432786bd0da6 0x1f7c2c085350bc2 0x13041c287f5102e 0x1dbc0ac8755178e) (w 0x1f443ff88010a5e 0x1912297c4af0f0a 0xe409248178a6a 0xcf418783270eaa)) (q (w 0xd403d481f902e 0x4a410a8d74904b 0x35c06c8077180e 0x21bc3b74825904a) (w 0x1384412875502b2 0xb5c3d782cd02a6 0xfdc3ef48258a5e 0x15cc64586df075a))) (q (q (w 0x1f4432085350d7a 0x11b440f82df0f0a 0x1b7e2948801147e 0x207c36f88251009) (w 0x54c2708a3f07ae 0x28fc02088010a5e 0x20040a9852f09c2 0x20040208a3e8dbf)) (q (w 0xf5c01a807e903f 0x138451f86df103e 0x1b7e400852f02a6 0x207e3d782d70679) (w 0x53a412c8fd0b71 0x209e02d807b01ae 0x35406b8b2b0241 0x71c29184f081af)))))))) (q (q (q (q (q (q (q (w 0x20c2b38ce903a6 0x26406c821b18b6 0xcc09081251426 0x159e10e803100be) (w 0xc3c32782c7103d 0x316c09485810536 0x35f400d80dd01b2 0x1d5406b856700f6)) (q (w 0x874413876f02b2 0x54c27084810dbe 0x2a5446340d78a5e 0x7dc1208cdc81bb) (w 0x20a10ec0d7049a 0x11c2b3c12101b2 0x1d542708a3f0dbf 0x874245876f02b2))) (q (q (w 0x35c120824d03ee 0x35e29781531002 0xc3c10ec5350cc9 0x95c16b81250ccb) (w 0x38140a687af0052 0x57c3b7852f02a6 0x35c38d81650eaa 0x5943b7875501fe)) (q (w 0x35e06b871b02be 0x1c6c0b1816d0ea9 0x1ce40ae876f02ce 0x79417e40d781ae) (w 0x209e1938d68903f 0x11d2127c24f1021 0x7ec5eb4811923e 0x26bc63c8194905b)))) (q (q (q (w 0x164c4f0483983f2 0x20fe5f7823a907b 0x11d2420c40906a5 0x1a2c23a48458812) (w 0x211e11781f68d17 0x2126106820705f5 0x225a2b1c9b30ac5 0x2d22345c0f90d16)) (q (w 0x1a543ce484b8a6a 0xf4a426cd710f7a 0x102422d43d38812 0x1b5438287b690a7) (w 0x1c1636685b68dab 0x2156051815d1819 0x88a430c2651039 0x12d4250422383f6))) (q (q (w 0x219612b86528943 0x146a439c1f11339 0x2a1422d44d189a2 0x26cc47e84d09133) (w 0xfaa268ccc70b72 0x22a6337814108a6 0x102445acc310b71 0x12c44c08474917f)) (q (w 0xdb41b2891f0966 0xe9429585b91462 0x13f427b863a919b 0x6040c28548919f) (w 0x233c1a388cc91af 0x26cc46b84090a56 0x502295c3a50b72 0xf9c22d48cd80ae))))) (q (q (q (q (w 0x1602467c4750282 0x27bc2f048d795da 0x236e2648b9691b3 0x4ea471c1cf0105) (w 0x1adc2f048e581d6 0x157429a8a6a91db 0x23de2f482b691e3 0x21520dcc1b90471)) (q (w 0x21c2e74855849a 0xacc15b828f1227 0x9443278a95067e 0x248e425858104aa) (w 0xfc2492c28f0b9d 0xe9446c49279766 0x1d945a2814091b3 0x24e61d284749257))) (q (q (w 0x1e843d689498812 0x25243b749558f4a 0x25263b087650eda 0x260a4afc8250b81) (w 0x4f417d800903c6 0x234c2e185dd0756 0xfdc68e49638b72 0x25ae0b2863c92cf)) (q (w 0x170a242c5930909 0x11da376c36b0dda 0xc5c4af496d84ae 0x25be2c9864692bf) (w 0x25de4da83d5092d 0x2e724bcca3d0739 0x25f61f783f10722 0x24a24bfc1590d75)))) (q (q (q (w 0xb044834981839e 0x260e0ac8498920f 0x13845e3801d16cd 0x65404c88db147e) (w 0x26261dc8ca0930b 0x31a155c30d0555 0x38c15582c11816 0x102437484548557)) (q (w 0x162c098852f0846 0xaac17282991816 0x10fc0ca803b047e 0x277c4ed8361087a) (w 0x12bc1e6897d1312 0x23140328823073e 0x2a142e1452f930a 0x28fa4c2c39d12fb))) (q (q (w 0x14bc2708989875e 0x12d43a9452f9046 0x15264768548933b 0x1d924cfca3f09c1) (w 0x26a62668459168a 0x208a297c8710a5d 0xb3442549899312 0x10f421f82ab1377)) (q (w 0x1ec00e8bc706c2 0x14bc66c802f047e 0x208c27083cd10e2 0x9641208989032a) (w 0x208c437825b00ca 0x1d2c56487428557 0x108c44743cd8e76 0x3bc1e8443d8f6e)))))) (q (q (q (q (q (w 0x247c21e83cd0a5f 0xb342c085b90c9e 0x14bc211443d9bca 0x17cc48f86d5079a) (w 0x38c05085810b72 0x8546858de5087a 0x12bc21f8b5f1aea 0x742708bc706c2)) (q (w 0xebc1dd807b147e 0x21bc01a803b005e 0x29fc1dc839f0556 0x1dbc06b8b948557) (w 0x7fc59f443d8f5e 0x77430f443f8fce 0xbf613882fc8a5f 0x1b566a088ef16a9))) (q (q (w 0x104a3f3c0651241 0x223e22c845b084a 0x23be1dd81fd0ab1 0x21f24c4c06d0879) (w 0x27160fd823b038e 0x273e17382e51b35 0xfaa4cac5291329 0x93437b49d180ae)) (q (w 0x2fa42db46f78482 0x2786187867493b3 0x1f4a0a1c24d0285 0x1f7c3ee87db0f1e) (w 0x328c2b9478f8faa 0x279e1b5885293cb 0x24de376893708ad 0x17be00a85ef13a1)))) (q (q (q (w 0x1daa4f5c6a703ed 0x20944dc49ef80ae 0x251469385b893eb 0x2eaa4a2c76f0ed6) (w 0x7ec2a949f9932e 0x27fe3d1889693fb 0x652501c1751b91 0x28e24bac1c912ea)) (q (w 0x29c22c4a05873e 0x282e66c8a00940f 0x28361d58af70c71 0xe7228cc5190a71) (w 0x21c450545398802 0x285642885e09417 0x14a467984e313b1 0x17c24ecc1970fb6))) (q (q (w 0x7dc12682cd0cca 0x276415f828311f6 0x247427184d0857f 0x17c40f9821b0bc6) (w 0x63e2c88283031e 0xa0c0c78add1a99 0x186c28d418f8362 0x5641b744d19bda)) (q (w 0x42c3ea8761096a 0x774186836f8222 0xc3c3ee8ccf09a2 0xc341b7874689a3) (w 0xc3c26881f30656 0x138c27687dd0be2 0x6c40cb828314a2 0x63e0c781b303ee))))) (q (q (q (q (w 0x35a41a08e1303ed 0x56409d85eb0c8a 0x41408587470ec2 0x284141830d01d6) (w 0x256c0a685568363 0x1d820f9c1530066 0x7cc30c436f9c3a 0x7dc6b18a5f049a)) (q (w 0x6c40ee830103f2 0xafc1638197061e 0xa0c488818f0506 0x350c5e287d4831f) (w 0x1f0c3b080c30276 0x116215fc0a10ef2 0xafc05f87d308e6 0x23cc0d583630c16))) (q (q (w 0x2c283889d0bd6 0x186427786450c5a 0x7dc6798d69049a 0x1cac4c081ff03e6) (w 0x6ec17381cf03aa 0x77418082111a9a 0x244418782a10362 0x63c4fd8a8b0142)) (q (w 0x24320c7c283055a 0x280410889751a06 0x6ae15081c90506 0x2da20c7ca0b031d) (w 0xa0c16382cb0356 0x6c61808c5c8357 0x84a0eac36b0a71 0x106c06141f38a06)))) (q (q (q (w 0x84e0bd88da8423 0x29d2155c17d0555 0xd5c19742bf95e2 0xcbe0c08acc8603) (w 0x320a181c303120d 0x42c41c44d18216 0x18660bb86de8a73 0x368a30dc4431351)) (q (w 0x19c29c462d8222 0xf8608883e08a73 0x231a332c2d70eb5 0x12449046df8bd2) (w 0x22762c885449073 0x1d8c3b58d351281 0x23ce0148daa91b7 0x1d94483c4090d95))) (q (q (w 0xe4e1c98518921b 0x4a228cc5691545 0x1c9a089c1130056 0x1ec12f495b85c2) (w 0x1f5407c87b284bf 0x3e449c49758ec2 0x7c60f881b89273 0x1bea4c0c1c71559)) (q (w 0xb5c3ce49a9851a 0x27ee686876a93b3 0x2d5221dc43b0b45 0x95c3804a0b85ae) (w 0x287618b8e249433 0xe72089c1130245 0x7f43024a2186d6 0x1241184a258366))))))) (q (q (q (q (q (q (w 0x15440f98558944f 0x1eac059876a83e7 0x156620084568aa3 0xfaa516c3bd1661) (w 0x26643d94a2f8092 0x29161de88629487 0xe745048c910aa1 0x292e1ce8d3508ae)) (q (w 0x219e65588671521 0x1732526c80b0ce9 0x7042e08bc10416 0xcba527c341067e) (w 0x295e17b8a538406 0x2fc52dc2e10e3d 0x297e16682c719e2 0x31a2532c0bf1a45))) (q (q (w 0x329c533c25904b6 0x6c02e808094d3 0x1a4a535c15314ce 0xca45344a6d8796) (w 0x29a615288f9054a 0x135c32684011a29 0x62c5354a6f896a 0x158c2dc4a6b94d2)) (q (w 0xa042c4830709c6 0x16f42c885930ede 0xc9c3b68ca3104a 0x29c62c9857a8ac7) (w 0xa043b785b9130e 0x33a418384e304ca 0xbb411085631122 0x8722b1ca6704b2)))) (q (q (q (w 0x904119883b0cca 0x4443b24233861e 0xc343b68a6f1123 0x1da415587610466) (w 0x299c154829b061e 0x19440f787648467 0x3ac326876f005a 0x12d444841ef950e)) (q (w 0xa6c1198a8703de 0x329c5338563061e 0x208a0f7ca690e76 0x23e2119c547073e) (w 0x158e53581ef195e 0x84448ca190ce9 0x1cec0fb8065064e 0x3512533c769178e))) (q (q (w 0x2f1c39d84af104a 0x29ae69b8a698ed2 0x1cec25783270c99 0x29be3b78769178e) (w 0x12843ae4a6b94d6 0x164419385be94eb 0x1b8c5e3873b095e 0xfc253dc7690a6a)) (q (w 0x14441b181a114ce 0x14a4271875b1522 0xf6415d875d031e 0x277c3b280170942) (w 0x29ac3b58bc70e76 0x29bc3b485e110a2 0xaec53582be8577 0x299e0d08940857f))))) (q (q (q (q (w 0x29d46bc83230839 0x277c3b28a670eb6 0x29ac3b58bc70e76 0x29ec3b485e110a2) (w 0xc8c1b04a6794de 0x1da4250875d0232 0xc8e66d887c8233 0x175c5db88490031)) (q (w 0xc8c3ae831d1ab2 0x25040cb819d034a 0x299c0fb81190eb6 0x1d8c15f87611a6a) (w 0x12bc3b3875f0576 0x2f1c39d89df0eca 0x14d43718a6b0ed6 0x178442885810bbe))) (q (q (w 0x1db208cca6f0ed2 0x2ee208cc11914d2 0x1ba465942bb8b06 0xdac2728a90857f) (w 0x39c15180e08647 0x160e018830a8547 0x1d0a533c1590685 0x35443db80ef1ab2)) (q (w 0x29ae18a874694d3 0x22a2537c1e50fb9 0x79434f48a98bba 0x29ee1e3845494eb) (w 0x1c4253ec15f0e0d 0x2de43d24a8d82be 0x1dbc69a8852951f 0x22fc3ef48538eca)))) (q (q (q (w 0x1d423e9c7d30faa 0x5643324a938c82 0x22a44084a979186 0x15c1d285b90b86) (w 0x1f8419187f09023 0x2ac445a47e18fe6 0x97a454c4091082 0x11cc38f4217842e)) (q (w 0x4e009850e84bf 0x1c7254dc9bf002d 0xf242a14a9f85c2 0x54c03f43c38786) (w 0x105c23e84669543 0x2aa664987ac954b 0x2a42555c06d17ad 0x19bc1f54387870e))) (q (q (w 0x2ac633685e0955b 0x16dc2a089c112b9 0xdac55883eb0462 0x25763d1813c8a83) (w 0x20ac36b844f056d 0x214428884eb0d4a 0x20ae2c08a950bc2 0x292253eca7d0eb5)) (q (w 0x19143718709088a 0x1c2c3898535101a 0x12bc1c2815f0e06 0x11160af8715178e) (w 0x1b8c52483391b11 0x14d432286bd0da6 0xde44354ab78a52 0x1c640cb8c709573)))))) (q (q (q (q (q (w 0x155c4998537045e 0x2b4435284e91572 0xcf46c485270a66 0x1af436988e10d6e) (w 0x202c29a85e10c8a 0x2adc38b844503ee 0x1c0c5398bc7070a 0x57c38987150e16)) (q (w 0x842608a8d095e 0x121c27044458aea 0x2f4c65d83609267 0xa9e1538124956f) (w 0x11d255dc03f159d 0x1c142bf4abd81f2 0x1340df4abf84ca 0x1f443b7871b1583))) (q (q (w 0x2b061258ac09593 0x1f8a070c43101c1 0x13dc3f687ff19ee 0x241c38847e389fa) (w 0x2b365468764920f 0x201a567c59313f5 0x3412569c8051b76 0x140416482cb03ae)) (q (w 0x2b76405884a8597 0xaac10b818d04b9 0xc2a10bc17d0102 0xc3c2ee8a5b11ca) (w 0x93435385c31096 0x2b86560858091cb 0x2b8e5aa88151041 0x10a070c43701c1)))) (q (q (q (w 0x5643a7404380d6 0x31942334ae58ed2 0x2b9427080bd13be 0x2bb60a982a50902) (w 0x276c5768a7f002d 0x1384572802113be 0xa9424080bd08ce 0xe5406749db82a6)) (q (w 0x1384233843313b6 0x54c05e893f0902 0x336401e49db854a 0x17c43883af0082) (w 0x1fc01783ee94ff 0xa940a9805f0556 0x2502576cae50042 0x1d440cb836b142a))) (q (q (w 0xb9413f8d2f058a 0x17409a89cd032a 0x4c401082a515ca 0x2bc6576874713b6) (w 0x1d440cb836b1281 0x34ea57ccd2f058a 0x1014580c5bd169e 0x34143658a1d0e86)) (q (w 0xa2c1728af904ca 0x17409a89cd032a 0x193c41487450e7a 0x16dc4c388fd10a2) (w 0x22142dc85e10b02 0x4c43a38af101ae 0xa9457289db15da 0x2ca434941358042))))) (q (q (q (q (w 0x1d4c2718b0b0a6e 0x149c3a88c710a3e 0x16bc686847108de 0x20a43a2874d0a8a) (w 0x2e4c0ed42e58b6e 0x11c42d283f50cba 0x166c2c584011412 0x65c17285910b3a)) (q (w 0x2a54414867f056e 0x16042db88fd0c9e 0x1d1439e874d0b72 0x26cc40e82650166) (w 0x2a542f089510b72 0xc3c44341db8b02 0x22ac19e81dd0e86 0x7dc02b824d045a))) (q (q (w 0x23840ed8741026a 0x4ac2c0864f0bc2 0x35441de8dac83b7 0x184c31c875301d6) (w 0x2a2c162874304ca 0x7dc02b822f032e 0xcdc19d8a97026a 0x178447081db059a)) (q (w 0x2bb43a341db8256 0x1696120847685cb 0x93437546138476 0x93442549cd8482) (w 0xd841c28b1e9517 0x1d3c24483b31436 0xece01c87450e9a 0x1d2c2eb8a111931)))) (q (q (q (w 0x166c46980390766 0x28e4271858904ca 0x22142c8839f1366 0xece2ae88fd0b7a) (w 0x6d43438cdf0ea1 0x26b43a0818903ee 0xc2c50082810666 0x162413283b30e86)) (q (w 0x16f42718591110a 0xe7c4d988fd1472 0x157401a803b0072 0x267c15241b58b72) (w 0xece3a78153029a 0x230c0a9831f0269 0x175e19e8341153e 0xecc33a4687902e))) (q (q (w 0xd401d8039139a 0x6d43a983b3876a 0x278c1e641b5895e 0x26e43a983bd0766) (w 0xe7c2dc891f11fa 0xece0da80350072 0xecc50088c30439 0x6d432689cd0eaa)) (q (w 0x6d601c803b006a 0x229c15b80af0031 0x24a43a1873b032e 0x1bfc66e8ca71216) (w 0x95c12a825103ee 0x54c19e8241049a 0x160446b864f152a 0x1d143a687411186))))))))) (q (q (q (q (q (q (q (q (w 0x15741ed85468033 0x27343a9894103ba 0x6cc02e8deb0ea2 0x95c49486ff032e) (w 0x21442dc89b30482 0x17401043b38bc2 0xecc33a85d700ce 0xece00c85810c9e)) (q (w 0x1d242ad81db1bb9 0x1cec3a989db0aaa 0x313c67181dd03ca 0x54c19e82cd153e) (w 0x14d4333864f0dc6 0xecc0fb824d0b02 0x8ba1dac1b50032 0xc7c0cb873b00ae))) (q (q (w 0xcf41668a9f058a 0x193c310815304ca 0x7dc2c086670c72 0xdc01889cd0d0e) (w 0xed600c83b501d6 0x15c11788690281 0x34ea1e6c0eb1bfa 0x377c326874b0962)) (q (w 0x76c3aa82bd110a 0x338c39d89db0e92 0x2a7c16e82df079a 0x1b8c0a9833d059a) (w 0x193c31085f30da6 0x9342c085350d4e 0x6d400c87450e7a 0x7da00cc3b50e86)))) (q (q (q (w 0x275200cc0190766 0x252c50881b58316 0xaf608581db8a72 0x22021d9c36b10cd) (w 0x20d41668493079a 0x17cc31082ad0936 0xed629a86d30b02 0x2b4429982df1b11)) (q (w 0x1b4c1da842512ce 0x221445a85350d7a 0x1cf43a685f10eaa 0xc84192824d0e8a) (w 0xc3c50e891104ca 0x1ae439d43b58032 0x54c54a8c8f1b2a 0x1d3432984ad0b02))) (q (q (w 0x244413287450e7a 0xc841da87411186 0xc3c1268a1d064a 0x33042c043b58032) (w 0xc2c1328031047e 0xc3c50e81f91222 0xed439f80190e82 0xf6e05e8c06879b)) (q (w 0x2a4c4ac84490e91 0x4d449788b50756 0xc0c1328755110a 0x1cec07581110062) (w 0xaf442789110be2 0x1cfc1e68a1d03f2 0x1d3c00c830f076a 0x84570401987b2))))) (q (q (q (q (w 0x1a40fb86ff0e76 0x1cf43a6806b00be 0xfbc00c87470e8a 0x1d0a09ac0190e8e) (w 0xc0e23b867514b2 0xc0c0a9814d05c9 0xec01a8039139a 0x287200cc019026a)) (q (w 0x337a01cc30f0be2 0x14ea09ac51f03ae 0x2e520ebc39b03b2 0x17cc54a83430dbe) (w 0x10ac2dd41d98c9e 0x2b4432e859b0a8a 0x14d43718645067a 0x14d435e85730a62))) (q (q (w 0xc0e3418a0885cb 0xcf41cdc56d0b79 0xb7c2d58208876b 0xa3434e43cd85ba) (w 0x15166eb85528a73 0x67436b844f1281 0x2a5429482d908c2 0x1aa46c942d98b02)) (q (w 0x113e0f2889f10fe 0x180c354823109d1 0x91412485cd030e 0x8c60f28d73089e) (w 0xabc3d3879f12c5 0x94c1468181010e 0x235c34f86390756 0xc2a122c31708ee)))) (q (q (q (w 0x12a45fa8d110122 0x249c60e40918836 0x139c31d424986fa 0x174451986a30b32) (w 0x6cc2924253874a 0x166607f890a889f 0x338a245c1750915 0x33bc3c145ab82e6)) (q (w 0x8ea2ddc181030a 0x341c15f45d780ce 0x78c56246878fea 0x166c4b387de8d3b) (w 0x1e6c38d854b0b52 0x93412b85711726 0x1ffc3e887850482 0x34b43d746b98aba))) (q (q (w 0x1e6c35c8ad30ca6 0x254429e84f300ae 0x35c5df85e10d6e 0x13a236fc5810c9e) (w 0x174435186b91956 0x4f424680f70022 0x1e145df86df07d6 0x177406b855d0fa2)) (q (w 0x160432785c30cde 0x1adc29b83a512a2 0x10a435a40118bc2 0x1a1c51886c701e2) (w 0x110c0b687551a0e 0x28c2078c4890ffe 0x32ca201c4b10806 0x28407589371b1a)))))) (q (q (q (q (q (w 0xfac024814f029a 0x1a8c274850706d6 0x3c43f584030cb6 0x4467f876f02ea) (w 0xe9429b83f507ee 0x12243ff87d107b2 0x170c3478a850cde 0x2b62008c5e10d6e)) (q (w 0xc9c3b7855b02b2 0x1d54683810b0ce6 0x7ec18581050222 0x10a60308cfe81e3) (w 0x178424686b7081d 0x35c545879a881f 0x1ad639c82e10d0f 0x15c3ef82ab1b5d))) (q (q (w 0x1dbc56481bf0092 0x1f043aa81791be6 0x1e4c33a8b57064e 0x1f443c282d70f5e) (w 0x1ad43cd88010ffe 0x1a1c29a86450b02 0x22423a468781ae 0x170c34780f70756)) (q (w 0x104e55984128113 0x16620bbc1770acd 0x20040ed456782d6 0x1b7e343810b0d6b) (w 0x3ac05080d70755 0x1dba39fc10b0ede 0x252c38d87df0eb2 0x1a1c0fc8ca7028e)))) (q (q (q (w 0x1ad635a8686828f 0x99416082b90f5d 0xc123a4c1970142 0x12411f874913c2) (w 0x90435a876f091a 0x16042ee8a95028e 0x1a1c0fc80a10b86 0x122a182c0d70e7e)) (q (w 0xf7c246876f006e 0x35c34381dd0a8e 0x1a1c67f805d0c26 0x178435b80a101ae) (w 0x1f7c2ae83050f82 0x14cc64043df900e 0x8ec12085731956 0x151c51c81dd03c6))) (q (q (w 0x1ffc3c283ef073e 0x22b42f086b712a2 0x1a1c29a86e30aba 0x1b4246876e8477) (w 0x8ec309c6870092 0x28406b880707be 0xada11dc3050f82 0x78434343df85b6)) (q (w 0x28406b86130b4a 0x169611d83050f82 0xc143e080d708ed 0x184c12081e08c27) (w 0x10a43b741e18d0e 0x16940f08049091a 0x28406b86870476 0xb5c5b887ae83c3))))) (q (q (q (q (w 0x1a1c23b88d70482 0x281a11dc7c1062e 0x954451442988e6 0x102c05588ce8b4b) (w 0xa6614c88fa8c27 0x2b44478829311ad 0x2d543e046b59726 0xb5c06b86870446)) (q (w 0x1cfe16b88d68447 0x1d2634380491311 0xb843d783db0e71 0xf6e166868705ae) (w 0x1d2e0e981c70a45 0x90406b83db1095 0x339c67f47518fd6 0x7ec51482388ea7))) (q (q (w 0x8ec3acc4690d86 0x1a1c06b84db03c2 0xd0a3c9c7510fd6 0x1fac06b83db0d72) (w 0x14d432285e10d6e 0x16e447e89b9052a 0x12bc3c988070d8e 0xc9c1ed88d68f27)) (q (w 0xf6e3f580d70eaa 0x2e3c67f817b09c1 0x1e4c3f5853d09e6 0xc143ac479b87b6) (w 0x1e6c403823b0d0e 0x1d663a887eb01ae 0x210a3cdc0d70475 0x11fc0848cb5138e)))) (q (q (q (w 0x2e3c00887de8fa3 0x463f584f3100e 0x7ec6878be51501 0x1a1c3e887f50022) (w 0x1d644eb87930ea2 0x8ec1ed88010fd6 0x1d4c21e401181ae 0xc1434380490e92)) (q (w 0x231c673876e8477 0x27144d6819704c6 0x23ac11d89a110fa 0x88c16b86450bd6) (w 0x1a1c18280110f5e 0x854639423b8f36 0x6cc6928c0684c7 0x1b0c0fd83050476))) (q (q (w 0x3c211dc6870f36 0x1b0c11d8d0f0482 0x282a078c6870f36 0x1ebc11dc5350c8a) (w 0xf6e3438b7101ae 0xeac46b82f10959 0xb5c47b86528e93 0x35c3d7843d0166)) (q (w 0x2a542f9812b0022 0x346c165443d8b02 0x51a165c1b3117a 0x17cc16587af0166) (w 0xf6c3e083050b02 0x13cc008868701ae 0x95c606414781e2 0x31ec38d8739014e))))))) (q (q (q (q (q (q (w 0xb2e06b868719ce 0x1ce21edccdd0d0d 0x27240b9875517f2 0xb2c05083db029a) (w 0x35c11b86df0f82 0x65c0a3876f0022 0x1dbc34385d70d0e 0x1b42924237828e)) (q (w 0x110c3438237047a 0x1dbc07884f30022 0x22542274237828e 0x1dbc11b87af0366) (w 0x442218687028e 0x23120a3c0f109e6 0x1ebc227823790e2 0x44221868705ae))) (q (q (w 0x35c42580f109e6 0x1eba008c1470482 0xb3416b8305180e 0x5bc33a884b127a) (w 0x90406b86870022 0x19ec4474011828e 0x51c6e08cde8597 0x1a1c07884f30366)) (q (w 0x46008876f087a 0x194c686859d0d71 0x178436986b705ae 0x4440280d70a6a) (w 0x191411140f1900e 0x35b2078c0f10a6a 0xb1c30882650d72 0x2d3c12882cd0b9a)))) (q (q (q (w 0x1e1418b847716aa 0x177c34382210ffe 0x7842f086b70b02 0x14d432280d7177e) (w 0x2b4a078c0f10f5e 0x1f0436188070d72 0x35c3438bbf01e2 0x14d435e864509e2)) (q (w 0x4600885e10d6e 0xc1a06bc5a711ad 0x6cc11c8d2f04c6 0x51e479814c81e3) (w 0x19020f0c24d113d 0x2dac2f042238b26 0x14a411180110d5a 0x217c1b1845d0e6a))) (q (q (w 0x275c23683ad16e6 0x98e395847b0e66 0x1ccc4eb83af0e55 0x11ec22e86ac860b) (w 0x13bc395830507da 0x21441c38012860b 0x14a432085e10b2a 0xf0423684430e62)) (q (w 0x1394008873313ae 0x1cdc39a83050022 0x270c2718a38860b 0xdf439b85e10d6e) (w 0x1cac182885f073e 0x88c008426384c6 0x220c22f8d788447 0x9945b1858a860b))))) (q (q (q (q (w 0x1c9c07c831705f2 0x26d46e5871f060a 0x1b042ef8591059a 0x1cbc26f85810c82) (w 0x11fc236822318b2 0x1cd413183d90e66 0x101c30186c48447 0x164c1068ad50b9a)) (q (w 0x12c4568865c860b 0x1c84148830512de 0x16dc36687310e52 0x14e2182c5310386) (w 0x12c42b08ad50cb6 0x1c8418285bf0b7a 0x1b8c2c987310e52 0x70c2db86cd0a6a))) (q (q (w 0x138c4e143058a62 0x272c200845d0af2 0x1b342d683050e5e 0x126c29a85b70da6) (w 0xf0423680110b26 0x141c29e873313ae 0x11744ee43058446 0x11fc39983050de2)) (q (w 0x2f7a111c22308f6 0x138c4e18363145e 0xe9433686b70a6e 0x42182c0470bc2) (w 0x25bc37184010c52 0x12d41938d4509ae 0xc146a443878aba 0x1ccc4eb83870e3a)))) (q (q (q (w 0x1cdc26f826308f6 0x106c3e843058446 0x164c4784387996a 0xc5c5758011075b) (w 0x1ccc4eb83870e4e 0x1cbc111873709b6 0x23b42a14387860a 0x106c1cf86ad09c6)) (q (w 0xc9c1d6801110c6 0xc1439783870032 0x1cdc23d84db0aba 0x2e4c65543058446) (w 0x1af4149859b0cba 0x14d436b864107ee 0x1cc439487210aba 0x1ccc4eb83c108da))) (q (q (w 0x14a411182630e6e 0x34ba111c3050e6a 0x1ccc15e426384ca 0xc160348c968527) (w 0x42c50886fd029a 0x9343298724870f 0xe1c0a98305198a 0x1c8c0858a110dfa)) (q (w 0x199c39342938526 0x25aa1c3c293060b 0x272437e871d04ae 0x1c9c1c381f70916) (w 0x421c3ca610526 0x1c7418a86af0942 0x3ac08680ff0e5e 0xa4c3938725070e)))))) (q (q (q (q (q (w 0x234425a8636870f 0x1c7412b8c130c8a 0x3fc37e84010e5e 0x22945018467021a) (w 0xa4c3938387017e 0x1a46ea42938446 0x11da149c29300b6 0x22da1c3c25702be)) (q (w 0x1a9c33a81f70482 0x156c70f8737062e 0x193437184af0b7a 0xc5c1d685930a6a) (w 0xebe39382230022 0x11940cb85850589 0x2a4429483630a22 0x24742a984eb0e6a))) (q (q (w 0x1dec2ea81dd0d4a 0x1cdc2ba87310e42 0x2ea42ad8561059a 0xcec4da82d705ba) (w 0x17844288951062e 0xfb66f581f687b7 0x22ac203c241049a 0x234c1d7873707b6)) (q (w 0x193c5a785b911fa 0x57c37e87270b02 0xf6e14982230e3e 0x23f41ed8da11371) (w 0x88c18b81530b72 0x13b439b43db8e4e 0x74c2b98ddb0aba 0x192c49489510482)))) (q (q (q (w 0xc5c315878d0366 0xebc1ed843d8a4e 0x218c397444f8e4e 0x1cac51c8537073e) (w 0x30f427186b30e6e 0x6cc45e864518e2 0x113c18b862b0f1a 0x113e1d783db0e4e)) (q (w 0x30f41bd89df002d 0x10f431581b3125a 0xebc1ed8733062e 0x285a21ec44f0e4e) (w 0x215c00a872f0142 0x844410872e889f 0x1cac6d986ef0142 0x2d5c32285eb089e))) (q (q (w 0x1c7c21e8723049a 0xebc1ed87270526 0xf6c18242118446 0x1bf40328156860b) (w 0x1c7c23b83870482 0x7dc1ed87270526 0x2e4c6f14157860a 0xc5c5df83f711e2)) (q (w 0x1ca4390847707ea 0x19141ed87270e62 0xc1629a81570e56 0x234c128832f05f5) (w 0x11dc18b8bbf169e 0xf6c39886670b72 0x1cbc07c85350c8a 0xebc1828737148a))))) (q (q (q (q (w 0xc1639382930e3e 0xe142608a1d1491 0xc1425781c5002e 0x14d432286e302ae) (w 0x1ca439083af0422 0x55e11187330e62 0x23f44dc8d170e6d 0x284152813b0bda)) (q (w 0x88c20d8a170982 0x12bc0ab82930e3e 0xd4c2008ca48277 0x1cbc00b83d9031e) (w 0x55c14982230276 0x12bc326413b895e 0x4ec182c0110423 0x26f40c780c08277))) (q (q (w 0x13045e3801707b2 0xebe0ab82930e66 0x7dc652828307c1 0x2841cf872b0bde) (w 0x277c4df836306ee 0x1cbc404841b142e 0x1ccc38e82a501de 0x3ac0ab82930e3e)) (q (w 0x4ec18283af0446 0xc9c1d7871c8277 0x139429b43058276 0x61c5e2840c875f) (w 0x15c117819b0346 0x1cdc3618723049a 0x1a3c31089b3075e 0x1cac2e185810b72)))) (q (q (q (w 0xdcc5c5873509e2 0x1cbc1c283050022 0xc8438e84c1178e 0x1c8409d8327064a) (w 0x88c39987310e52 0x12bc0ab82930e3e 0xc9c20386748277 0x254406b85728337)) (q (w 0xd04412864b0b7a 0x68e65381f681af 0x157406b8241049a 0x1c74193819b0e6e) (w 0x55c270815302f6 0x63a09dc2230276 0x34b439a419b87f2 0x2b042a581f70a52))) (q (q (w 0x4427985810b26 0x1c9439887290e42 0x15740af82570ca6 0x1c945a3819b0e6e) (w 0x57c33a830f0ca6 0x57c33a802304ae 0x55c09d86fd04ae 0x18e2011c2930e3e)) (q (w 0x31bc008413b863a 0x1a7c19c868882af 0x88e2ad895e8337 0x8c2182c1e50631) (w 0x1adc138826704de 0x16042f083050c42 0x99e5ff80108463 0x116c20484730e5d)))))))) (q (q (q (q (q (q (w 0x28c011426f88b2 0x30ea18cc3d5060b 0xc146ab43af86da 0xf6e086890a860b) (w 0x18ea1f0c15d11ad 0x1adc2a18a310b6a 0x62203c3a50bc2 0x1b445d4440d82b2)) (q (w 0x10f619e82dd05be 0x2e042008d351309 0x103401689cb0762 0x4c45728a3f08da) (w 0x10f2016c2a50902 0x2792227c65d1726 0x113c29886d70676 0x167432286bd0dc6))) (q (q (w 0x1db447885350b36 0x11b451f83c1005a 0x1d7c3b382a515ca 0x6420683270eae) (w 0xe144ef84e0805b 0x3684524445d82a6 0x14d432286e308ba 0x1d5c3af876702a6)) (q (w 0x1034572802d064e 0x63c54b402d8032 0x7dc126833d07ee 0x191437181ef1492) (w 0x12d425085350eba 0x1d5c193802d0846 0x6420687670ebe 0x15c4ae402d8042)))) (q (q (q (w 0x11760af871683df 0x1bf222fc8ab0eb9 0x1c7a232c70102ba 0x1196232816702be) (w 0x6040c1817f0c5d 0x135e2c9863a8943 0xc5c17c44df8812 0x157c323451181f2)) (q (w 0x3dc30945398966 0x175e54887bc8b2b 0x295a2f5c31705f5 0x17be0e08271059e) (w 0x129e1dc84c3094d 0x42261cd4b10e9 0x106c0084613923a 0xa262ba82888837))) (q (q (w 0x4213fc27f0021 0x162400842818502 0x161e2c380108b13 0x422c5c58b0021) (w 0x13b4008458d8b1a 0x13ce2ba84f289db 0xa1a2c2c5850021 0x15d421042878aea)) (q (w 0x105e20b80108843 0x107a20cc4190021 0xa0c008441f8aea 0x18a62ba86728507) (w 0x13c2317c9bf0021 0x277400844f18aea 0x191e2ba8b0c8c6f 0x42325c82f0021))))) (q (q (q (q (w 0x2c4c0084435886a 0x19ce2ba8ac28cb7 0x42343c8090021 0x15d45a546ad96da) (w 0x1ae637880108d67 0x308a14fc29f0021 0x15d457d46c58aea 0x1bbe57e80108dbf)) (q (w 0x42378c5751805 0x332c00845e38bc6 0x1c8e68880108e37 0x4239cc57519f9) (w 0x221c008475194a2 0x1d5667a80108ea7 0x423accbf50021 0x1944008476f9a86))) (q (q (w 0x1e1650b80108ca3 0x421cbc3970021 0x15f400847939aca 0x17f62fe80108afb) (w 0x423cdcaaf0021 0x15d435f46c98d92 0x1ebe2ba8b8e8d7f 0x2a9a3e0cd090021)) (q (w 0x15d431647d18aea 0x1b762ba86dc8c5b 0x13423efc57512b1 0x15d413e44d18aea) (w 0x1fae2ba885884fb 0x4200bc0170021 0x218c0084127824e 0x17c62f880108feb)))) (q (q (q (w 0x42080c1010021 0x15d43c847ff9402 0x200663880108f23 0x2522402cb690021) (w 0x15d421f48078aea 0x63e0c78010887f 0x423c7c5750f1d 0x15d45a041ab8356)) (q (w 0x20962ba89449013 0xf92417c90f0021 0x2a6c00843e58aea 0x1f4e2ba87d29087) (w 0x214a42bca2d0021 0xe400848538aea 0x216655b80108073 0x423f1c5750fc5))) (q (q (w 0x2a9400848639742 0x1116222801090cf 0xdca048c0910021 0xb400843738aea) (w 0xb640588468023 0x11d215fc4b5057d 0x27dc0ed45758dd2 0x42c60286f10836)) (q (w 0x31e46818d289017 0x7e45e68067138a 0xd7412483be908f 0xaf44a58bd709fe) (w 0xf460288471016 0x42c485830b0236 0x19c41f81f900ce 0x42c0fc830b061a)))))) (q (q (q (q (q (w 0xc7429f82fa807b 0x65208dc0f3096a 0x2f5a124c25b04b2 0x245215ec06703fa) (w 0x58c00c42fb81fe 0x54c2cc80bb0526 0x4da149c1531be2 0x333209bc5e109ca)) (q (w 0x9c4256431d8a52 0xefe44e858a86bb 0x1d6a29fc0550281 0xe6c4c1480b911a) (w 0x1d04446875b064e 0x14d436985ad0dc6 0x17321cdc46d0b26 0xc5c2de85c50ac2))) (q (q (w 0x139c19283ac907f 0x9dc31286570bfe 0x1b2c31d8509107e 0x1e7c3b987a708a6) (w 0x70c2db86cd0dc6 0x164c29a86d30b5a 0x2c4236849b05ba 0xc5c47842778156)) (q (w 0x100465a87ad0f3a 0x4c430d839d0d66 0x1a4c568864c873b 0x2ed422b84050cba) (w 0xf041ce838b04ee 0x121c51f8131178e 0x1e7c3b987a70902 0x1d6c1cd81150f52)))) (q (q (q (w 0x16b40e185c3150a 0x126c2c985350da6 0x29b42de41c388da 0x26d213bc5931722) (w 0x70e236849b0386 0x70a1c5c97d1769 0x10c420f41c3911a 0x1d040ac880a8737)) (q (w 0xe740a98a5c873b 0x4840e1884288a7 0x17c01a8031018e 0x3a406f805b007e) (w 0x37e229839d02a6 0x210c18587710c99 0xc427084af023a 0x3540638033006a))) (q (q (w 0x37c02f805b02a6 0x1eaa06ac453073a 0x148c2ad84e30766 0xdfc5c381310d5a) (w 0x136c2d1860d07ae 0x70c51f84870902 0xc404182411766 0x26c3d4803f006a)) (q (w 0x37c02f87a10132 0x3540738453073a 0xa845e7409b82a6 0x25840418129039e) (w 0x36c1ce81530992 0x3563d48a3f0136 0x1ea406a8047147d 0xfc1ce40d5873a))))) (q (q (q (q (w 0x210c187821081b7 0xc40638e010242 0x54c02d805f006a 0x26c06d80d3073a) (w 0x34e06d815300f6 0x36c04d88e305d1 0x3540a980d30546 0x138401881768137)) (q (w 0x1ea403b8075178e 0x26c00e839d02a6 0x162c0838bd480eb 0x70c24082a90536) (w 0x2a8410a84e1179e 0x2f1c0a980750036 0x1ea41ce809b003a 0x2f1c06c84e08037))) (q (q (w 0x11c4cf4075803a 0x48203bc01d178e 0x1d403b81290036 0xe740a987a9178e) (w 0x29f200dc09b003a 0x1d6a00dc01b111a 0x6c392888d02ba 0x26e20085868037)) (q (w 0x6c069c31711ad 0x36cc1ea40d58f3a 0x2a8c3d640d98142 0x14a42a5855b0aba) (w 0x36e3d584f10b26 0xc5c06fc8a90f39 0x164c3268131061e 0x5ec27084af06e6)))) (q (q (q (w 0x1e9406d81c30f52 0x5ec50f40e99456 0x13043d081c309c2 0xc3c06f40e981d2) (w 0x1304326880d0f4a 0x3640bc8933095e 0xde41f88049091a 0x1e7c3b987a7070a)) (q (w 0x4c4446875b0036 0x164c06d81c310da 0x26d441e40d981d2 0x2f1c27081790e4a) (w 0x4c429a86d301b2 0x70c3d480e910da 0x130400b40d981b6 0x194023807e81b7))) (q (w 0x199c38382410f0e 0x1ea451f838708ee 0x5e4446875b0036 0x2f1c1c2880c81bf) (w 0x37c0bc84e1095e 0x1ea43cf87730f4e 0xc5c00d862b0f3a 0xdf8f3a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,163425616602537183590800834566),(8,86871888511009),(9,59485062437019639940397353020015870024),(10,10551893420373096783894),(11,995415378846400626),(12,1277980),(13,12214255649),(15,3691372576),(16,86871888756769),(17,14429650968),(22,1360182754641494030),(28,100615783858237),(30,118210050777247),(33,1035941726299537583),(44,193138595101796551330933891078),(58,68914675383286714151870601),(59,68914675383286713883402377),(68,409868250168680467),(72,68312389450504820007059570),(74,968361341327909006),(75,87971601793169),(77,134155586125907),(82,963870386016215063),(84,14351864157160289329175),(91,118477903405421912725274630),(103,65289816399338940839149704),(104,85772108693537),(105,3959881760),(106,102266795655222),(107,59377654824992),(108,100066095161398),(109,995413728974577778),(110,15975272211790069809183),(111,932347389662175286),(112,7859263322892843270280),(114,7416487435122425118868),(120,69823841746828046554751146),(126,222849156487367541195838472198),(128,15532671977602480005158),(135,837755302798901281),(137,544759510679549847462653173908),(140,121509457936414),(141,114860719424477891580616733),(147,120960977641586),(152,1753174),(154,127008761127078),(155,517973337956999210),(157,32438948700186),(158,1288047087694594062),(159,1288047087694561294),(160,1288046537603203086),(161,11142761248914890154026),(162,87971601760399),(163,56826155070417468740812952),(168,118761685901513),(170,711654513233231905),(171,1058472919313989746),(173,846820508149126327687409426454),(176,819741997626818590),(182,10671595665),(195,14905419600110310195234),(199,102816619053134),(205,2176927492972508094490),(209,102816149545006),(211,10846928735012546469894),(212,10847144907794660253702),(213,842273745968218226),(216,851283145722814619),(218,12148154512),(220,8486322025807343861928),(223,8782530966338077492384473463119886),(226,69521647338553068435914952),(234,12618523262569463603279),(235,1908873),(236,15975272211790069760031),(237,1026923531123024026),(239,71946493676244855658828510660783128590),(240,1360145915297783822),(243,30225285546890752019488808),(244,1342130966160048171),(245,1342130966965354539),(246,842269349196734606),(247,355810211233259546),(248,71032878224385271357874344),(249,1058470170803470504),(251,1425454),(260,34714767381633774185717547384786136761868587696162),(263,1026919682966642856),(264,14832001084),(265,923324245609709713),(267,7637735756973288308872),(268,1031424380426772503),(270,4026990640),(271,175925887426592),(273,15905554491),(280,264949393987797704905180069919),(281,109415424415380112696762410),(283,113811198836895),(285,3959873568),(290,55010072661427373574668305),(292,1026919682966675601),(295,1360112928807968785),(297,1282431700738410423162823065898940926821285894),(303,711652309981650974),(304,856720401538786439463030382670),(305,1040432681274695731),(307,1017933926738837618),(311,103371201042077302919839766),(315,7707600405823136681204134921601052),(316,11289920813158069854226),(317,11289920815357093109778),(318,8523413677836462268531),(319,100617462112370),(320,102816485367922),(321,102816619585650),(323,100067639189619),(324,102266662445171),(329,118209245339681),(331,126034796609696959604080660),(332,8523229028602338467990),(335,8338914727845095194738),(338,86871888822305),(339,66497598520821549844570252),(341,1026934526373470353),(349,113647513509919434832543798),(350,1058472368484507807),(351,481935193209544730),(353,828762946816860199),(357,1010262439420710375717817466898),(364,1612345297286389801),(369,1040432130981044275),(370,267425274435334872676383916066),(381,96217939026070),(382,517946396431958042),(384,1035949424760234190),(385,15938383244286520385567),(386,83566574952471),(396,6715326495137976279063),(398,1612351895698726950),(399,824246703410585742),(401,13208386729563971575887),(407,32040223802814887383883816),(408,837753099548024890),(418,56220991170780567198687263),(425,50583642456090),(430,517946396499173398),(435,8634058098081557733406),(439,927828394858102817),(441,8523422704279317880947),(442,12027736546106405347334),(451,3959676945),(453,517963990832963606),(457,15637995687),(459,1049459124130234482),(460,571983612963129055019895357466),(461,119311374639219),(464,2028466291749516073564784185065478),(467,927825092095434830),(468,1486246156383649867),(469,17594266632214),(470,7718395964),(471,245138424829987260424484356114),(474,14020966711678739120184),(475,981870490875019297),(479,945853785933807672),(481,199018786078797),(486,63145794013749963321244224533601656866),(487,129207784546474),(488,1558296054712582170),(489,12765664863547799822362),(490,963870386419859479),(493,120408268603551),(494,14698537135),(495,1396146123604959254),(496,32989107183641),(498,986405979695562867),(500,10847144907794660253719),(501,1504245711217672206),(502,129204428611630),(505,113812742193227),(513,481935193746874447),(515,4243233075995502854223),(518,10469253151),(519,62565896143685233074757654),(520,12470512451469814947858),(521,282277532887434871271873200134),(523,118211795902578),(524,120410819158130),(525,120410953375858),(527,117661972979827),(528,119860996235379),(529,981871590655082529),(532,1540278906014588953),(538,124259109585010),(540,1026942225773961431),(541,16443449524),(542,7708226869973713747452459506597922),(543,8670811987840037240947),(544,6863017556719449718934),(546,66799866860199005791723551),(549,481935743771074619),(550,14020579458185006104635),(551,517290348698251257161121031441038415659042),(552,1612380482732572742),(554,1558296054712647754),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,1035907085977788447),(559,11806753963569981030430),(560,1396172513025007638),(562,86871620321313),(570,1558295504352788506),(571,3959816224),(578,517963990430081053),(581,96217939001489),(582,17594266599438),(584,1612413472376422503),(585,411078048925822023393198867443441444667426),(587,2066251526631850164238),(588,3221487645),(589,7718240312),(590,10551803340134145040406),(592,247723820377620494),(595,8412701701392563765405),(598,30790016974870),(607,10671595670),(609,125359024169167),(614,12618090910408166268998),(615,128652524994609),(616,8080520683831348682867),(617,30225285546892401421156395),(618,1925349),(619,7718322258),(620,94018982895770),(623,63228496011351),(627,194620672491619),(628,194621209362531),(629,194621209395299),(630,129208120270962),(631,15705358563),(632,15436898419),(633,15705333875),(648,1414180314733232159),(649,47832447205401),(650,13208332681419566997542),(651,100949106358957323512569887),(652,129207784538284),(653,13356496664934795034666),(658,1040455773099507878),(661,4243233072146943696927),(663,11476099122),(666,413),(667,1630361895557619791),(668,7785373773),(669,15638003880),(671,10551893411576601034759),(672,32342566095827116572925966),(674,129207784415402),(676,58830449360938),(677,7785513064),(680,8486322015906839584791),(683,927828394321231905),(684,1540347076943732758),(689,6899870500373311791134),(690,127008962429102),(691,96217939026073),(692,15906472108),(693,7181451306),(695,932341340804661275),(698,50033282596890),(702,1017933376915914866),(704,432),(705,103366643761295),(706,124808731189362),(707,134155586912370),(708,134155586650226),(709,134154512908402),(710,1099002567986659442),(711,175925887434799),(714,856757880895007686586643243027),(716,96218006151325),(720,1040455772025569327),(721,16443408564),(722,282280554095039643588458020882),(724,109415424419900207481585771),(725,100615985512601),(731,420),(732,416),(733,1630431714076123171),(737,428),(738,1751936541212688390),(739,14698537102),(740,1769950939722170374),(741,188030850195478),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,13208904686951492796474),(748,1896072624640409638),(749,1441251946517626912),(750,3514655),(751,3547451),(752,424),(753,124256894992498),(754,114860719424482289627127837),(755,126458401571015),(756,3288653839),(757,172627285327898),(759,52174531574135881641439197620817240110),(760,103366643867762),(761,3547423),(763,10662668463157113323554),(764,3350817),(765,14499591230488700059682),(766,126037084249176273226006554),(768,14499591248083033849922),(769,3187043),(770,113811198918822),(771,3186983),(775,3187015),(776,3186987),(777,1062978720179241074),(779,3350827),(780,544759209075239204665674637457),(783,3959832618),(784,3547439),(785,3186995),(788,129757607059571),(790,986405978688839795),(791,986406529451376754),(794,118208171548814),(795,8671010171515966210162),(796,32989308665882),(797,63779392733266),(798,32438814507037),(799,129361814882669232803545114),(800,7785472088),(801,10551929453568162258970),(803,8043753311868605218931),(805,1058473471284658290),(806,7718273084),(807,3547457),(808,6567554351181762887706),(809,3691380768),(810,14647165200672710262850),(812,129207784661199),(813,1062978720179503218),(814,15052993570294320398402),(815,3318109),(816,128652524994639),(817,175925820325935),(818,100066161795102),(819,3959808032),(822,3481935),(823,3514703),(825,8523377665534265466995),(826,4026925088),(827,396364600662482975),(828,117570471193471488694116358),(830,16616688732437931716369072554770653190),(831,3449175),(832,136128068501605072126751667825461470355474),(835,986407080079966322),(836,26391433527334),(837,27506087995559712257204238),(839,3514715),(841,247616118703174372530829410332),(842,463901001410535438),(844,14942313108601580388418),(845,13873608931871378169917),(846,35365028286381268981342248),(847,32989308600346),(848,409860004838113311),(851,4026916896),(852,122406174417886809864421391),(853,14698537119),(854,9003029041347177382002),(855,517946946456313882),(858,123616613109214510414315552),(859,3481963),(860,8671010171515160805490),(861,1441184320109936669),(863,126451555434552),(864,6912933944),(865,129207784399023),(866,8486340044054076768371),(867,7785504860),(868,1017914133046280306),(869,203417369329714),(870,3449203),(871,202317388120111),(872,32946327961798488759795746),(874,4243016880121228558358),(875,6980042808),(876,120960977551517),(877,30789479956497),(878,846820507706404471567714803734),(879,837770147146154099),(880,409860003831472150),(882,1558330689328922698),(883,120960708771993),(884,347),(885,96768432914478),(886,463919145969901590),(887,1058472919716937842),(888,842273197621723251),(889,1540347076876484630),(890,4243215057748501389391),(891,11141234737),(892,134706080940236),(893,34456821090472030252523526),(898,371),(909,71032952232058840738758770),(913,1099002568590942322),(924,810742502201925747),(927,4026982432),(932,2176968032515577339926),(933,127006882013353),(936,1099002566443196530),(937,846779546565165170),(938,8633918500793740501106),(940,1017928976990388338),(951,120410953048178),(957,52174511276858908223245567086349860904),(962,986407080079573106),(964,127005874331694),(966,1441278886632980512),(967,7505070978810781986970028349177906),(968,571992983282041853086264336499),(969,8412701704137785655410),(970,10551803340134145040398),(971,1072111691360831840131811246127),(972,130872972157180921396854798),(973,1058472919582457970),(977,287),(983,1040455773166624883),(986,963872585039945786),(992,1099007517198532722),(1000,6973707030560253460595),(1001,65894353303266140340469810),(1007,8486484176836486152307),(1008,886435798775263908915116195919),(1009,1666451723256750181),(1010,17044175241230),(1011,1040449725315539089),(1013,986405980031377523),(1018,990912328974811250),(1023,842273747041992818),(1024,1058473471284396146),(1026,846779546565034098),(1027,7018293144695921463842028973703194),(1028,842273197286178931),(1029,12214255646),(1030,3689763185494476677154),(1031,196819561537571),(1032,32342123373969347006685210),(1033,3383655),(1034,2629919),(1035,321),(1036,15772434639),(1037,1612380482799722594),(1038,11437373169657520209951),(1039,481917599077490714),(1040,10551947470165694996502),(1041,113813010899089),(1042,70730646661362233630933022),(1043,175925014822941),(1044,3449209),(1045,155186373696517734128836852479946268131362),(1046,8671005645374336917646),(1047,15369388146),(1048,1026940026482163865),(1049,3383599),(1050,206715971493976),(1051,8486484160886587252763),(1052,127008023109647),(1053,103916131229862),(1054,1693416687648833561),(1056,517964540790104090),(1058,12765664862997775466522),(1060,1414190210337841178),(1061,3758489632),(1062,747786514375157185341655736334),(1063,103366643802266),(1064,3481959),(1065,6937153602761000499104040775565334),(1066,247723820579020825),(1067,1058466323385000050),(1068,8671010171516301705330),(1069,13893189703),(1070,87421711728782),(1071,127008023109834),(1072,11437787517865735675935),(1073,1058466321506164850),(1074,3691249681),(1075,968391028141899890),(1077,1695942),(1078,15503909071),(1079,111611168940177),(1080,1695899),(1081,1058442131310518414),(1083,15839617231),(1084,129206509478030),(1085,129758144512043),(1086,1058448728514674830),(1087,11142297321521979711530),(1092,175925618925600),(1093,13892698183),(1094,12215115830),(1096,711647909988532254),(1097,101167352135703),(1099,10551947470165694996494),(1100,1932092074401251350),(1101,6863017558368784269427),(1103,11142315338119512449038),(1104,87421241925774),(1105,282280554095039643588122443794),(1106,968374535870169230),(1107,170427993702438),(1109,175925820325936),(1111,202317387653161),(1112,522476937382658096),(1113,129207382007967),(1114,63779392602162),(1115,129758144102575),(1116,2629947),(1117,30226244894692669781458960),(1118,1044962122311065775),(1119,522480784801194034),(1120,968361891486449817),(1121,100066027577372),(1122,932341340871843994),(1123,11437373169657520111647),(1124,3449143),(1125,3121473),(1126,10551893420373029634070),(1129,3416379),(1130,86322065391674),(1131,4026990624),(1132,486447589735653418),(1133,108207347321666798088405022),(1134,113262181089338),(1135,238047958810662),(1136,3481903),(1138,56523554671621282327691286),(1139,7896026206101379940494),(1140,6973711533059362496566),(1141,3383607),(1143,129207784562863),(1144,7785504828),(1146,1441182120482701329),(1148,103366643802269),(1149,1040432131183337622),(1150,3416445),(1151,113810192195741),(1152,932341891634380959),(1153,963869287847886934),(1154,14315123807345938333762),(1155,111833681743350910123655184),(1156,120960977592474),(1157,96218006151322),(1158,111833681806401304906842142),(1160,12617998514),(1161,2312442300355490579888528234397719),(1162,96217939001494),(1163,102816082550934),(1164,1062978718233223343),(1165,175924612169745),(1167,3416411),(1168,127008023109774),(1169,282280554242631612774928891936),(1170,2312442301262406305528384630046738),(1173,708167596824432720079648669710),(1175,1040432130981970062),(1176,1040443126635159694),(1178,8486484121853924925523),(1180,104576031409769848825667615),(1181,1035930179346415677),(1183,118210788794518),(1184,196819494158374),(1185,8633787858466026315806),(1187,534855084556336815274632355976),(1190,113260167282749),(1191,8486340030308973068315),(1192,3481969),(1193,1035948325181448397),(1194,7018293144695921571928420030791706),(1195,481935191867514909),(1197,102264782405689),(1199,7248511035),(1201,1193225992035504769351963476334033625973735442),(1202,522468138336845856),(1203,1837523629186342978),(1204,8486484158686758821927),(1205,32438814482449),(1206,3959685137),(1207,7718404188),(1208,103366643761203),(1209,11437828105237896192038),(1210,8043708259925788049435),(1211,529893348768790924110279729166),(1212,56826525286097205461726660409856114694),(1213,14955417426364607916704153666395979791),(1214,343),(1215,1441184320109928477),(1216,100617193595030),(1219,3416435),(1221,2176931996571732779034),(1222,87971601694747),(1223,166029410222094),(1224,13208332681418425950255),(1225,1360178899908419598),(1226,3800344561948100517910),(1227,15772434587),(1228,129207314800782),(1229,15772434575),(1230,1053928081825964123),(1233,13651108582383788974135),(1234,355810211233259542),(1235,118211393175753),(1236,34456821090474779031592966),(1237,7600878300365559554063),(1239,96218677321870),(1240,11585073225236054728730),(1241,3416427),(1242,12215058489),(1243,30225396254380090710122536),(1244,208914390679612),(1245,12415533088),(1248,3449191),(1250,1058448728514699406),(1252,87421711761550),(1254,11409670193),(1255,8043613682685285965914),(1256,12322780866295170981919),(1257,118211594494102),(1259,125358889951436),(1260,102266795671609),(1263,125359158419656),(1265,121506706440334),(1266,13577857567431432994846),(1267,103367400792108542871592982),(1268,113810192195726),(1269,11677433888),(1270,129204361674911),(1271,8486213898727913283599),(1272,8412683683694915084441),(1273,1035928531555958934),(1274,7181402172),(1276,129207784399018),(1277,13872987458213081710622),(1278,1062978719843836079),(1279,409860003831472142),(1282,199025228603490),(1284,12617969311018801094687),(1285,175925820317728),(1286,55617339480852335115362330),(1287,87421510361230),(1288,10671571089),(1289,119311374598343),(1290,359),(1292,86871082672158),(1294,12483526717),(1296,12618036865563303231567),(1297,93468153200689),(1298,1058472919918108847),(1299,644071375254183978),(1305,2028466290842674116885172300431366),(1306,14765744338),(1307,175925618802717),(1308,199018786078794),(1309,109412682498185),(1310,247615514129579597174357114886),(1311,125358889861273),(1312,12765628834200219279389),(1313,8670956105225994879034),(1315,109963579097225),(1317,846820507706706249576388157522),(1318,95667175784480),(1319,960756330244685100811729256480),(1321,32040223802816536785543208),(1322,986376289995956366),(1323,52174349017582079009859655311515041832),(1325,86871619608606),(1326,720662261774008456),(1327,968374537144442910),(1329,2028456387322359838346025126608914),(1330,968374535332282392),(1331,1441182670305615901),(1332,8043618172539943247899),(1333,927827290380279867),(1335,8634004010904221769771),(1336,203417369460786),(1337,100065222270992),(1338,481918149437284378),(1339,103366643630131),(1340,113810125045910),(1341,1558295504352813130),(1343,13893214353),(1344,1026924631440031901),(1345,87421510402081),(1346,3514711),(1347,1058448728716075162),(1348,129758144454826),(1349,3758481440),(1350,981863889644036127),(1351,8043618185727237677083),(1352,196819494387782),(1354,3547447),(1356,990912325283471514),(1358,120960775823505),(1359,85772107980828),(1361,15839617250),(1364,8634112154473641828406),(1365,8486434619096563007647),(1366,1932087675817869326),(1368,335),(1370,1695815),(1372,15503843529),(1373,544757696257672149703024877713),(1374,12765556771658043711519),(1375,98414009008210),(1378,526977238139502632),(1379,13892698187),(1381,129207784677578),(1382,981871589849776161),(1383,13872987458213014601758),(1384,1842027227269890082),(1386,4021863132213474132002),(1387,16617195862012337906097615151594356742),(1389,66498742218954119836795020),(1390,95667175751712),(1391,100615380738087),(1392,30225580672271335360290833),(1393,3357573164581626568726),(1394,125904685858849),(1395,127000640020519),(1396,8560329705972183711912),(1398,113810057953313),(1399,127558852821031),(1401,129207783759947),(1402,972895731106177177),(1403,101167351095319),(1407,129207784538314),(1408,517291677926286657065240553008150335619106),(1410,120960977617099),(1411,8633724794875492786192),(1415,1666456668710273139),(1416,1058466322848276625),(1418,972895730301067417),(1420,129207382007965),(1421,1378133375638200343),(1422,120960977158287),(1428,1630361895557636173),(1431,208914927673436),(1433,986391133470056598),(1435,129207784669403),(1438,16443408573),(1442,8043744286519219970071),(1443,129205234262173),(1447,21475319849),(1448,534854176828936409132123234454),(1450,175925820325920),(1456,87971601760283),(1458,118211594469399),(1464,127005875372207),(1467,932332544577454225),(1471,932333094467485841),(1472,1035947225669820618),(1473,14698537158),(1474,87971601817742),(1481,1842027226665984034),(1482,10551929453568162258958),(1485,15772278926),(1487,127006881923177),(1489,15772278929),(1492,14021182880059786469424),(1493,1058470169796755610),(1498,12618090910408166268950),(1499,1711427238203187229),(1502,123615100291544634567647238),(1503,21475270688),(1505,14315123789751940145186),(1506,122407096840658888262115334),(1507,125359158263965),(1508,14905419600110645796898),(1510,102816485294234),(1515,1035927981598785678),(1516,124807925784691),(1521,463919143889264672),(1522,1040428282691272873),(1526,103915862720668),(1527,103915862761628),(1531,96218408771726),(1533,120407261962385),(1534,1035946125889749142),(1538,968374536943952026),(1539,1040432681274695830),(1540,101717040857265),(1543,1040455772025569454),(1544,113810192195729),(1547,15906611372),(1549,1040450824424702118),(1551,8523413693780991590574),(1552,1666447868322136114),(1554,255045873673483133110347685906),(1556,837748699420827695),(1557,111829918476942290041921591),(1558,129206173646957),(1559,11031603344631304355874),(1562,11437499272096421175334),(1564,977399330801049742),(1565,3652689537967054798854),(1569,1067464173972308110),(1571,206715904393272),(1572,202325776760880),(1573,1040450275608436886),(1576,481939042373025852),(1577,1040450824827379878),(1582,96768768688283),(1584,1058472916629209118),(1588,810742502202261534),(1589,86871082917918),(1594,101716571013289),(1595,121510666354899),(1596,842269349196808334),(1597,87421443293326),(1598,100615985504398),(1599,224308023312483),(1607,103366643679391),(1612,85771571290140),(1615,6494015114102747308174),(1616,121510666248348),(1617,128653464543262),(1620,108202698242195238399959087),(1621,202317388111920),(1622,202317388111919),(1625,12765628834750780792858),(1626,990912328639144093),(1630,8523233530552564129959),(1633,8523413685532976595112),(1635,128656685768782),(1638,13208386729564038815782),(1640,113261912113209),(1641,96768767614991),(1642,224308023345251),(1644,1695915),(1646,11812593819),(1647,127008760987814),(1648,819754099772031033),(1649,824246703410593945),(1651,96217938968721),(1653,1035945572240769113),(1654,128658296356969),(1656,968375087236792473),(1660,1026942225639727261),(1664,1414162721943052317),(1665,124806650757288),(1666,8412557571359201657000),(1670,206715971493944),(1671,1058449279075877039),(1673,990912328102273181),(1675,129207314825403),(1676,842273747780321437),(1680,1040432130981970075),(1684,15772434607),(1685,711647909250457630),(1686,127008761110703),(1692,1040418382992457758),(1693,7626473246008580983934069625913378),(1694,111829881506892948957519927),(1696,11437499272096421175318),(1703,8486430115490425069607),(1712,1035926881885814886),(1713,126455515504777),(1715,247616118481759394950677676038),(1717,65288783422209257534333078),(1719,103366643671197),(1722,6420241644757493858444),(1723,1035914785915191329),(1726,1067448230181216398),(1727,13873005512194010202168),(1728,6936696433977169420381),(1729,13872987473606244515896),(1732,13873608925271153901616),(1733,747786513489713412628992614414),(1735,7600896314764337471503),(1738,1396146124410445865),(1739,1711497066184605756),(1740,129207784661167),(1742,747805852612901954708832616486),(1743,810742502202146832),(1744,14496825437),(1755,119310837670039),(1761,810742502202245148),(1763,15772278943),(1764,968374535937319057),(1765,118209782218911),(1766,14020579417504619397136),(1767,846779545692618803),(1768,981886983817895994),(1769,8486331036855090684078),(1770,113259899387928),(1773,1040455771018879144),(1776,15772278959),(1781,129204428857489),(1782,166029410254886),(1788,788217356233130129),(1793,11745411121),(1796,203417369329699),(1797,91277847339953085911261215),(1800,2312442299146564760276648040136722),(1803,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2732074c2511145 0xc5c23b869f03ba 0x3e444b8049023b 0x1e74446875b0036) (w 0x106c08384a88253 0x5de06c84c10262 0xb7c16e82510cf9 0x15406a8477023a)) (q (w 0x1e7c3b987a70092 0x1e74446875b0036 0x173206fc0df0f42 0x11dc16f82dd04a2) (w 0x4f4058867901aa 0x1e940bb80df027e 0x1e7c3b987a70252 0x1e74446875b0036))) (q (q (w 0x1b0c57440df8f46 0x4a61d88d12823b 0x35a0bbc4ed0d85 0xc3c0bb87ad0aba) (w 0x36406f801b11f2 0x1af42b941c384ae 0xa6e3d6855d0a6a 0x16dc4e0881b0c09)) (q (w 0x1e1c0fd86c309c6 0x1e9c2948ae10536 0x95c00d879f0ee6 0x70c57087868543) (w 0xfe43d082a10f56 0x6c3cf87730f4e 0x70e06f888d0eb6 0x23a406b81af0ded)))) (q (q (q (w 0x35e06f801b061e 0x1ad42cd89670f41 0x19d447881bb00ca 0x23e418788e901ae) (w 0x1e9c0bb87ad0aba 0x1c1c00d879f0ee6 0x36406f87ab0386 0x85c03b807e81af)) (q (w 0x176c02489ab0556 0x1e1c10bc24d037e 0x14d42c0864501ae 0x1ea43cf87730f4e) (w 0x5ec446875b0036 0x85a06bc1c30e0e 0x1e7c3b987a70442 0x5ec3ad801b0f52))) (q (q (w 0x19142c081c30e0e 0x340a0bdc88d0a6a 0x1b0c4e283070502 0xd0414d830f03f6) (w 0x7e44e642178036 0x1e1c02e81ed042e 0x14a429a864502f6 0x1c1c06c80df01ae)) (q (w 0x12434a40d78386 0x231c61a875c81bf 0x56407781ee82f7 0xad41f482b28387) (w 0x85e1c88c1a83db 0xa6e39981630e9d 0xa8608584d91011 0xa8e6cf81651b85))))) (q (q (q (q (w 0x242154c111053d 0x1fd2048c2a90ede 0x10e2154c41b160a 0x2eda1c8c2a90f52) (w 0x12742ad85ed11fa 0x1e743ad87410aaa 0x345c08688570ede 0xaa4257801b0946)) (q (w 0x106c1c887850142 0xe741de862e873b 0x13bc1bd89de873b 0x1ea41c886870122) (w 0x1692048c39d0552 0x4ec06a82dd04a2 0x35c3a080ed08ee 0x2ac3ce801b0f4e))) (q (q (w 0x143a09dc0910262 0xa1a154c38f06d2 0x48e1848123053a 0x1e621c7c2e10db5) (w 0x22642e143918142 0x242c0b980c4873b 0xf4a062c9170216 0xb4410443b1896a)) (q (w 0x1904686846f08e2 0x14a43e5877f09ea 0x25442dc88fd1052 0x16dc4e082d90bc2) (w 0xb4601e81f68413 0x157409b42d98f76 0xece27284de826f 0x22f43fe89031ac2)))) (q (q (q (w 0x6340c989fd007a 0x1fbc28185010322 0xf4e27f85050ea2 0x1ff4488830f0759) (w 0x1ce445a826509aa 0x1d443f789030812 0x6440c684ff0a0a 0x35bc00c43d78326)) (q (w 0x372a1f4c30f064e 0xfa4229c67502a6 0x93422943e9849a 0x7dc1f483d688a7) (w 0x5b46cf43d387a6 0x6340c9829b02ce 0x1ab21ebc7330322 0xfa61af850509fe))) (q (q (w 0x1914258826d1601 0x193445a882911fa 0x1dfc2db85b90a6a 0xfa439c84090f96) (w 0x1eec18b87ef1206 0x6440c9818d07a6 0x25ac17d874e890f 0x7dc673871504ae)) (q (w 0x1eec05f831708a6 0xf4e1e9848708a7 0x27f4243c3b30ff9 0x13fc28287510a06) (w 0xb3428485b28947 0x6dc13282c90afe 0xe2c05084cd13e6 0x13fc28287510812)))))) (q (q (q (q (q (w 0x1b3433f88291206 0x6340c88d610b6e 0x81c0f544d58326 0x8b402b83fe8a13) (w 0x185c3388509049e 0x32ac1e4865d0caa 0xecc17687cb09ea 0x93426a846f08e2)) (q (w 0x254447084a303ee 0x141427f87510bc2 0x35841e98c690fde 0x6340c981911206) (w 0xe7c2aa8486849f 0x1a7c48f81dd108a 0xc5c6b085030b72 0x64448187bb01f2))) (q (q (w 0x16321d9c18d0326 0x18e41d98265083a 0x93c3dd831701f2 0x1fbc1af850509fe) (w 0x6340c883d318d2 0x9942c4424f8326 0x3e428284ff0c72 0xf261d687fc8767)) (q (w 0xecc34f81dd0aa6 0x13fc3dd831701f2 0xf4c63487ef0a06 0xece0c9818d0322) (w 0x12040db82eb0591 0x6de0c6819308ce 0x1ccc0ff815d11c9 0x10840db80a1017a)))) (q (q (q (w 0x140c1af89fd03ee 0x6340c883d318d2 0xecc3a8824f0326 0x1cca0dbc4ff0a0a) (w 0x11b424085b305c2 0x139454883630c8e 0xd7c29481b70ffa 0x16dc4e08829049e)) (q (w 0x13fc28283b30ea2 0x64c0c681911ac2 0x15c577822e836f 0x28ea127c50109fe) (w 0x9746ba807d02fa 0x367c0178191031a 0x8bc024804d07de 0x1f6428f851d032e))) (q (q (w 0x9342f088e1049e 0x31a40db88bd03ee 0x63428084ff07a6 0x338203ec1910326) (w 0x6de0c8818d0326 0x18cc5428bb50d59 0x120448180b3118e 0x63427f819308da)) (q (w 0x1fbc1af81910a0a 0x16242108466849f 0x28410c8265049e 0x160454a82b70566) (w 0x6dc1af850509fe 0x160210cc07d0f52 0x86448180dd81ba 0x63403e81b70f52))))) (q (q (q (q (w 0x311a10cc1910326 0xd8c2908d610a16 0x13fc0c9840908b6 0x65c2808191031a) (w 0x13fc356867f1052 0x2cc3f7835f0a0a 0x6340c981911206 0x1f43d481b70b6e)) (q (w 0x1a1423c424f8432 0x12b405180a9071a 0x164c216882f04ca 0x147c6b086c11a1a) (w 0x6440c684ff0326 0x65c3e5877f0a02 0x1ea42db88290886 0x93c10c807d036e))) (q (q (w 0x93e0508a828433 0x20f439981730541 0x20a410c81b70ed2 0x240c1f4807d0b6e) (w 0x9760c681930322 0x2d42cb82031875 0x87407d81bd05ee 0x9c46a08c2b1a7a)) (q (w 0x1eec18b86af186a 0x1fbc48183e904ba 0x6440c9818d036e 0x1b342c085df152a) (w 0x3ee03e87a90b6e 0x1da20dec48115e9 0x39a12ec21902da 0xd6424080bb004a)))) (q (q (q (w 0x95c4254025831a 0x9439981670543 0x6dc0b7825d0e2a 0x1f40c9818d05d2) (w 0x9607d82190ed2 0xa8c47a86bb05b1 0x6440c9818d0e2a 0x6dc51b425d8e9e)) (q (w 0x1d3c03e85810c9e 0x2ec5a842d9804a 0x5d416c829b0902 0x193c07d802504ba) (w 0xba40db835f0b02 0x1f43d48193031a 0x1eea012c2190ed2 0x33c203ec2d701a6))) (q (q (w 0xb3417087330512 0x13fc282872311ae 0x64c01287bb062e 0x7dc4fe83c881f7) (w 0x3ec2818675049a 0x13fc01285050e46 0x100413288b48433 0x13040848cb50612)) (q (w 0x86418783270e9e 0x64c0c680fb0e72 0x9428287230322 0x23e43a740fb89fe) (w 0x934187832703ee 0x1f40db865311ae 0x12b207dc0fb0f52 0x35bc63480b314ee))))))) (q (q (q (q (q (q (w 0xc3c193874f0212 0xab40db807d11ae 0x64407d8903004a 0x107a03ec18d0326) (w 0x130465a421986be 0x1d4410c8a3484bb 0x1262144c4ff0a0a 0x86412e874f049a)) (q (w 0x1ea427f85050ea2 0xa6e01280fb00fa 0x7dc4fe89f50ff9 0xc9c14484af0536) (w 0x1d4410c825d0e9e 0x94281850509fe 0x86603e87a901f6 0x1ff41b58b110fb1))) (q (q (w 0x95c6cf831d1282 0xb344e0889b032e 0x358446b85b70cea 0x9428084ff117a) (w 0x1eec18b807d0f52 0x64c0c880fb1206 0xc5c4f58219031a 0x1eea03ec2190f76)) (q (w 0x12ea07dc21908ee 0x23c434b83c70b36 0x1ff46808b9313ea 0x122c2a98c6905ba) (w 0x187c07588d303ba 0x367c31c88d70b72 0x3ec12681f704ae 0xc5c03e882f04ca)))) (q (q (q (w 0x13d427f82190f76 0x64c0c6877f0a06 0x1f601284890322 0x12ac3a7802f0249) (w 0x3ac0a984af022e 0x99418b895f0c72 0x1d4441787bb065a 0x157403e850509fe)) (q (w 0x940c981910ffa 0xb742378d3a81f7 0x16bc320854b05be 0x16dc41487cb0efe) (w 0x14bc2a941178a52 0x20bc07d87bb04ca 0x13fc08b85930ea2 0x64448185030a0a))) (q (q (w 0x31a207dc18d0326 0x64c39983d702ba 0x2cca08bc191031a 0x207425687690142) (w 0x64c4178265050a 0x8663d485b71192 0x6dc10c87390411 0x1f40a980fb0f52)) (q (w 0x64c0c88903004a 0x3143dd40fb831a 0x65c4638c350ed2 0x1ea40db851f0432) (w 0x240c07d87f9117a 0x64c0c6850109fe 0x1f40a980250322 0x1382062c5b71192))))) (q (q (q (q (w 0xa4c57280fb8982 0x126c236807d02a6 0x13fc2828723036e 0x114a104c0c5004a) (w 0x1b9c3994219807a 0x31a4572815d0982 0x63406282090432 0x1f40a981910326)) (q (w 0x4cc15b40c5804a 0x15946b081a10d2a 0xc5c3dd8c8f18d2 0x16dc10e88c9061e) (w 0x1f40a987a9036e 0x63406281f7049a 0xa8a062c1910326 0x6340c98ae517f6))) (q (q (w 0x1f40a980250322 0xcb41d68750836f 0x367c01f8125061e 0x1ff46718c6902be) (w 0x13fc0838b19022e 0x63403e81530a0a 0x6dc26081930322 0x4c2012c0c5004a)) (q (w 0x10041ce407d88b6 0x118c1b180a10262 0x1be42c440c590d6 0x4963328a8a822f) (w 0x18f20c6c49f18ed 0x118c03e41918496 0x1f620080a106c6 0x5a0c9c06913d1)))) (q (q (q (w 0x941b041b78842 0x86601288308413 0x28fa125c02513ad 0x9431b4285804a) (w 0x65601281948513 0x27c2149c0250d71 0x94682429b804a 0xb6601287928547)) (q (w 0x33e2174c02513bd 0x945e342eb804a 0x71601281c485ef 0xaaa196c0251501) (w 0x9410742ab804a 0xd660128858841f 0xdca0edc02503b5 0x94253435f804a))) (q (q (w 0xdce01284c286c3 0x1d2124c0250491 0x9403b4075804a 0x96012843880ef) (w 0xf7a1c6c099023d 0x23420943b3814e 0xdac376839d084a 0x23624683ab00aa)) (q (w 0xc3c19b88610611 0xac6158884a8793 0xf4e3e280b30b95 0xd240fb81e50a91) (w 0x268a1ebc7b1069a 0x27421f4c34b069a 0xd2455e43ff9562 0xd1c1ff44138696)))))) (q (q (q (q (q (w 0xd3426b43ff8692 0x15bc3af441f8696 0xd2c1a4841308ea 0xd341a38990885b) (w 0x114e4b888a68873 0x11e62f086b71471 0x25ca243c34d0692 0x2a542c7887f061e)) (q (w 0x2a44358864f0c42 0x9341a683470342 0xa54458449f85ae 0x66440085cd0a4e) (w 0xa563bb87c9032e 0x200457481c7193d 0x15cc03885270e16 0x8bc318804912a2))) (q (q (w 0x13b412682ad08a6 0x1f34309855b02a6 0x24920e3c78b093e 0x232435e82b3115e) (w 0xa540e3861d1066 0x184c0f5855b0c22 0x1ddc3e481dd040a 0xb5c12682ed000a)) (q (w 0x1e2c3e7849f0f9a 0x7246b54005861e 0x32c4008ae90e52 0x16bc2d8852708da) (w 0x28413285890b22 0x13b415682b70566 0x71e464882902a6 0x65c40085271b11)))) (q (q (q (w 0x20cc41486bd038e 0x32c39441c98c3a 0x1f413280e7056a 0x164423687c10b12) (w 0x232433f85af0b66 0x1f60a984ed1052 0x74c03880810e15 0x1244008cdf03ae)) (q (w 0x724115822d032e 0x13b416b824d000a 0x1f3c3c5849f0f9a 0x75c03e400582a6) (w 0x55c40081350a4e 0xcf432481c7032e 0x13b416b824d000a 0x1f3c3c5849f0f9a))) (q (q (w 0x10e2002c78b003e 0x12038c7cd142a 0x1c2a002c487083e 0x12402880eb141e) (w 0x1a3c3af83eb08ea 0x17842e183ff0cda 0xd2c1a483470f8e 0xa7c276807080fb)) (q (w 0x1f3c3c582ad00fa 0xfa203ec00507ae 0x1ec403e80cb8e0a 0x2284385407d800a) (w 0x1d7c1f5804900a2 0xe741ff866d0142 0xd2c1a483470bc2 0x14603e87c50f16))))) (q (q (q (q (w 0x1c603884ed183d 0x1443e1878b055a 0x141eb87cf083e 0x1f1c5b0847480fb) (w 0x10e43e684ed0cb2 0x17842e188510d1e 0x284053872902e6 0x1f3c03e87c50b96)) (q (w 0xd241eb841f12fa 0x1f0c002878b0696 0x1c41e9407d80a2 0xf5c20f897d0f9e) (w 0x1443e1807d0ebe 0x16156878b000a 0x2a42028c6e90825 0xd341a385b71382))) (q (q (w 0x4443e340718f9a 0xd2454380eb08ea 0x11e43e7407d8696 0xd341a4807d038f) (w 0x2afc00285c30d1e 0x1ec203ec34b069a 0x1d1203ec07d0196 0x32e07580f31392)) (q (w 0xd2420984750ebe 0x31ec39440f38696 0x172c3af80a1014e 0x1f1c14f87c507a6) (w 0x170c3478a8501e6 0x1f40bb87b109da 0x3ce156800500e2 0x1f427688ef0009)))) (q (q (q (w 0x124079400580e2 0xd1c00287c307d6 0x71c2e1866f0692 0x2cda002c34d0692) (w 0x88c32d407d89da 0x12bc43183bd0f62 0x1f6002879f00fa 0x12bc260803918a1)) (q (w 0x143cf834d0692 0x7944c540398f9e 0x41c00887b10e8a 0x1f3c075810d0222) (w 0xec3ff83d681e7 0xe412680f30956 0x1f3c3c580050f3e 0x13b40e3403980fa))) (q (q (w 0xd341a480391a5a 0xe603880050f3e 0x28448f86e50355 0xd241a3839d0b72) (w 0x1f1c002879f0696 0x13b43e740718072 0x1adc5488a390f9a 0x3ac23a868d10a2)) (q (w 0xd241a381ab0d92 0x1e7c141834b069a 0x1f601c87c7000a 0x1d7c18782e107c1) (w 0x2f405f85f10e52 0x1e7c03887c500fa 0x25f44bc4071800a 0x1ddc3e48351068e)))))))) (q (q (q (q (q (q (q (w 0xe43e3834f0006 0x247c37285aa8007 0x1ca402885b90ebe 0xd2c1a4800308e6) (w 0x1c43d880050f3e 0x1c2a001c0390f8e 0x1463af868b02be 0x18fa001c0030f89)) (q (w 0x54c3478745062a 0x53c21682fb01d6 0x1c43d880bf180a 0xc3e180390f8e) (w 0x1f3203ec0050f3e 0x1a344288a911242 0x1ac03e875f0826 0xe43e3834d068e))) (q (q (w 0xc3e180710f62 0x1f603883d68007 0x1f0c03e8b9b0f9d 0x17c02840038006) (w 0xd24001804900d2 0x1ec401c87c70696 0x17aa001c7c300e2 0x177c07c892f03ba)) (q (w 0x19b44e8878b0d22 0xe43e384130d1a 0xd1c00180710f62 0x16002879f0692) (w 0x21440028a910f99 0xd341a384130d1a 0x1c43d880390f8e 0xe406587c6800b)))) (q (q (q (w 0x143af80710f62 0x1f1c1a583490aea 0xfe438540058072 0xd2c23a80eb1422) (w 0x19ac48f84130ebe 0xc002804907d6 0xe43e38349068e 0xe20f80710f62)) (q (w 0x162768d29181d 0xe614983570511 0x45a028c3570525 0x14420e84690582) (w 0x184c1e783590072 0x16002815709da 0x14ec01cc3550ddd 0x192c0e680050076))) (q (q (w 0x1074144400582ae 0x13b41e7820906f6 0xeec38d4051800a 0x1c62b481890a76) (w 0xf3c3cd8613082e 0x1f6276805106ae 0x14ec160811d0eb1 0x1c40c4846719be)) (q (w 0xd643cd86130ad2 0x14421a8357079e 0x196a028c07d09da 0x1bba038c0510076) (w 0x144038854d06b6 0x62c13f8ae880fb 0x32f40f940cb89da 0x32e27688010196))))) (q (q (q (q (w 0x14ec09a818b0881 0x32e27680cb0726 0x178c364818b1985 0x118c69481ff0196) (w 0x14276828906fe 0x1f402880710a9a 0x1c42a68038800b 0x13b440c403980a2)) (q (w 0x168a002c039000a 0x57c42540398316 0xc04254405184ae 0x27bc6a74071882a) (w 0x31e45e6819480fb 0x7c2065c1fb138a 0x26a446340f38312 0x17cc54a86430572))) (q (q (w 0x2aec10941178006 0xdf433b8130823b 0xd64625415786c6 0x105c23341778412) (w 0x120bbc35902ee 0x13b40bb83cf0ede 0x71e6688a8a82ef 0x5fc15887a7037d)) (q (w 0x16044d28057045e 0x72600185e111c2 0x72433286531119 0x72654581c7049a) (w 0x45a054c0030151 0x16044258053044e 0x16b208bc0b3091a 0x736296850f0712)))) (q (q (q (w 0x11bc5198d6708a9 0x74e001840908e2 0x5fc0c285150f01 0x7ae0018a6283af) (w 0x1dea0f8c1ff13f1 0x177c1a0833f0382 0x6841d941f38c9e 0x87c40a8b9483f7)) (q (w 0x20403b807e8447 0xc34c40778556 0x89e00185d08103 0x2412149c0030ba5) (w 0xc32e42958006 0xbee00186008557 0x172219ec0030b89 0xc34943478006))) (q (q (w 0xd2e00186d08693 0x2f121a6c00315a9 0xc5de434f8006 0xdf60018c2486a3) (w 0x1aa21bfc0031a75 0xc33c43938006 0x3f600180fc8777 0x25ea1e7c0030df5)) (q (w 0xc0df43d38006 0xf5e001880c837f 0x258a0efc00303bd 0xc45d43e18006) (w 0xffe001896687d3 0x2b8202cc00300b1 0xc1e644138006 0xb9600182e4879b)))))) (q (q (q (q (q (w 0x1a129c00304a5 0xc11840078006 0x1056001844e8463 0x9da20bc0030879) (w 0xc04642778006 0x23608581da8007 0x7da0edc1050ffd 0x4ac53440438086)) (q (w 0x107e0958aec883b 0xc620dbc1b718ed 0x13442f843198256 0x10e60958444885b) (w 0x1e5221ec0310b8d 0x1cf420944418f46 0x104a222c6ff0e9a 0x110438487b90eea))) (q (q (w 0x64439d4441888a 0x4422087010eba 0xbcc116419183ee 0x193c310813d0682) (w 0xbce2e185810bba 0x12402f806b0321 0xee425584c10b8e 0x10f435583d9031e)) (q (w 0x5341d6876c8323 0x110620f81531332 0x110402f80690041 0x287435344418322) (w 0x10f4220806b03ee 0x3b434f4441943a 0x110622085c6888b 0xd861dc89a706c1)))) (q (q (q (w 0x6441b080c50d89 0x41c0c883b907ca 0x6441dc83e486c3 0xd8442f8441020e) (w 0xd861dc844107ba 0xd840c883730fd5 0x38452380e28323 0x1efa070c431086e)) (q (w 0x5521b0c7ad1416 0xe5407d8153019e 0x17c1c185e706ae 0x1a40c880c702a6) (w 0xba20aacb830b8e 0xee425583579572 0x1daa0aac37302aa 0xdce3ad8d2b0d2a))) (q (q (w 0x9341ca80cf12ed 0x136c26e886b06e6 0xf740fb8191018e 0x13040aa805f0092) (w 0x24241ab84bd05d2 0xba44d385c700d2 0x33e21e83b91212 0x33320aac41b0951)) (q (w 0x6fc2c04191942a 0x16c42bb82b486af 0x3fc50e437385ae 0x54c33a43b98216) (w 0x1af43698d8887bb 0x117a218c535043a 0xb7c2e6443d9432 0x2efc33a884b064a))))) (q (q (q (q (w 0x1d8a220c5350c8a 0xa14270444f90a6 0x138c228823e88a7 0x26a228c1fd1a52) (w 0x26e41a8a210b22 0x167c049826b052d 0xbec2fd831105ba 0x24e0d38609068e)) (q (w 0x69e31c82af0755 0x9ae18d88490b81 0x1d6214bc33d0b99 0x9942fe42fb89da) (w 0x118e54a85808637 0x39a23cc4af1081 0x2ab42e140c7818e 0x7f4544448786d6))) (q (q (w 0x19c6218c16893f 0x22cc24f83bd021a 0xa6614c8c06893f 0x128e4d888b9043d) (w 0x1a253cb930555 0x1e24686e100aa 0x2da261c87303ed 0x208402a80b7868e)) (q (w 0xbac56d4347912e 0x12d400c44d188f6 0xe4c0c344d58c9a 0xf9e1f3847489af) (w 0x84e02382a70425 0x8f411f81cf041d 0x13040a986e6839f 0x2aec21b8a34841f)))) (q (q (q (w 0x83c232803f0242 0x83e0a984c1020e 0x440a98da10c99 0x2874153c2a50902) (w 0x2fec068420f841e 0x2a6221bc1531182 0x54c08684370982 0x744013420f841e)) (q (w 0x822013c07b00fe 0xa6c233837701c2 0x1fe10c80bb02a6 0x132c21981bd01a1) (w 0x8660b3870881c3 0xc5c47f864d002d 0x86610c8153095e 0x8c0de807f036d))) (q (q (w 0x138407084c70432 0x134203fc1530496 0x138424080ff008a 0x18d2022c1530992) (w 0x54c06880bb028a 0x384022807e81c3 0xac0134045841e 0x16c27089e31942)) (q (w 0x92c020802680ff 0x2540b6807f08fe 0x83c022815300b6 0x1abc19b835c8083) (w 0x199440b843c808b 0x34e40af871880ff 0x13840a882f6812b 0x1194010848101c3))))))) (q (q (q (q (q (q (w 0xbdc206414582a6 0x54c27081510232 0x7da10cc041037b 0x29fc104429b80ca) (w 0x8640a2848308fa 0x92c07042198082 0x51410c82a514fe 0x126a0a2c04102a6)) (q (w 0x112c226421985c2 0x13846c18d7f095e 0x1b4c10c846d019a 0x164c2dc853511fa) (w 0x84c04e40cd82a6 0x11c01380310242 0x11ec23f824b008f 0x33404ec01709c2))) (q (q (w 0x54c011836f041e 0x1040a28465054a 0x48655d8120819b 0x54c0a2820f0139) (w 0x2760208465054a 0x2a8c257855b12dd 0x13c410c846d09c2 0x54c01180cd013a)) (q (w 0x146401a8d7c813b 0x3362708aa31596 0x2134109c05d03ed 0x12401f80830482) (w 0x160431080cd14ba 0xfe458383ea8107 0x3340278dcc819b 0xe7c4e881f6809f)))) (q (q (q (w 0x1fc0278acb1a52 0x2f40418acd0aae 0xe5433788fd0fbe 0x191c2e185b906c6) (w 0x71418083551942 0x54c24084e1095e 0x2740a28041041e 0x5c373404f89e2)) (q (w 0x54c0a2809d009e 0x103408c404f841e 0x138400b867306be 0x21b4020820f02a6) (w 0x1fe240804f809e 0x11ec23f82eb008d 0xa94232804f0496 0x1060a9804100fe))) (q (q (w 0x11e04c8329023d 0x482027c3b50b5d 0x1fe01f847b05d6 0x13042638151036d) (w 0x2022041c4e105ee 0x54403d80170066 0x2f427082f7003a 0xfc041825d08ce)) (q (w 0x12040208153020a 0xa9408e8464803b 0x120423d84db0496 0x1ee4388153037a) (w 0x7740fc814303ed 0x29cc0af86648107 0x994041830c8133 0x2642c084ad0c42))))) (q (q (q (q (w 0x1f7c05080bd0036 0x3ec270801706be 0x1ec0a984650902 0x328a041c041020a) (w 0x25bc1af84f103e2 0x57427084af01b6 0x20c00e807f0046 0x1ec0208153020a)) (q (w 0x6419382a6803b 0xc3c6e7401d803a 0x6c050821d095a 0x54c020814b017e) (w 0x2fc00d82d5003a 0x8c00e81530296 0x52c12680330176 0x7dc0a9810b029a))) (q (q (w 0x76020801d007a 0x11aa01ec24d06ad 0x16da020c4691872 0xdd203dc82b0bb2) (w 0xd4203fc2950c1e 0x15c42d7408380aa 0x2ee63c81f6813b 0xaa2065c0cb03ed)) (q (w 0x3361d0829319aa 0x232433f837308ad 0x65c15b40db9052 0x1d8437a87648233) (w 0x182a08ec7630ed6 0x4860d4811f844e 0x376a0a1c3350bdd 0xe1c3db414584fa)))) (q (q (q (w 0x101a0a8c7650e22 0x250c3b2876d0812 0x50c5aa41b78ec6 0x234c29a864508ee) (w 0x6f633381438b72 0x11b4096847909c1 0x2a140a984cd073a 0x1d020e2c4090b86)) (q (w 0x102424241f181ae 0x8663218954841f 0xeaa0e7c1cf180d 0x2cc09d424b8166) (w 0x26c04086a28277 0xa561fa84e309d6 0x73e0d98299039d 0x73a14cca1d11ad))) (q (q (w 0xeac09e80a10092 0x15f2152c5c30bba 0x1e9c52942a784ca 0xbae05083988553) (w 0x234c57182e30a21 0xc5c17588210bda 0x2b1c42242e381f2 0x247c02489210262)) (q (w 0xbae07c85b913fe 0xc063d98a0b0f41 0x27fa19ac9d90935 0xb8c0fb43519072) (w 0xa3c1e742e38d42 0x12341d584ad0096 0x380c1a1404b91ae 0x2221abc1b30c9e)))))) (q (q (q (q (q (w 0xa940fb435f8752 0x138c0a2437383de 0x269400381f70af6 0x1e1b980f7055a) (w 0x7dc0a28b0f11f5 0x1c0508139007a 0x261c1b98593177e 0x1ecc2c085b90c9e)) (q (w 0x1e17187b90eea 0x14d436985930139 0x2763ce89d90ca6 0xc5c35780d909a9) (w 0x1e003809d01f2 0x1edc04ec3170f19 0x1e921bac5810c9e 0x193c1ba83999416))) (q (q (w 0x1e00387b70b02 0x6cc5b881b51135 0x104c02881f7059a 0xe863ba87b90e12) (w 0x194279854f125d 0x28721d4c823028a 0x256c1dac17d00ee 0x7dc01e8a8b0092)) (q (w 0x193c3c683a10752 0x1c3ba87b90b02 0x1604327809c8743 0x1a0a1d0c3a1013b) (w 0x1024059845b03b2 0xfc449083630262 0x7dc028870900ca 0xe843ce89d9003e)))) (q (q (q (w 0xbae00382eb000e 0x1944908b450da9 0x7c0fb80510e22 0xbac3db87a505ae) (w 0x365a003c0070742 0x14d426f86e309c6 0x89c1b684cc85d7 0x165427386a30102)) (q (w 0x164c29584df0a72 0x170c2f98a850d1e 0x1ee43ba87b30b02 0x1a9427384de8743) (w 0x138c26f43a98526 0x11bc03f4407828a 0xe2c0a08389001a 0x16042f988cd073a))) (q (q (w 0x170c3478475078a 0xea2006c8410812 0x4cc05880ab113e 0x101c0fb824d001a) (w 0x18844c387e31c12 0x3e420485810b72 0x1c00e81310742 0x98c2bd407f8a0e)) (q (w 0x5143c884e3139e 0xa7408942638366 0x44e162889b0fa2 0xb3408980571325) (w 0x98c0fb824d0b1e 0xc5c2c9864d095e 0x16e43278621130e 0x108c566872f0b02))))) (q (q (q (q (w 0x4ac03f87d50f6e 0x1c00e815d02a6 0xe8407c804480ff 0x11600e81310166) (w 0x1edc089c2d706b9 0x1fc00d80b3008a 0x1c00e81310a0e 0x17e02f8076808b)) (q (w 0x54c03fc7090e4e 0x216c0e24263883e 0x1a3c23a829d873e 0x7409884090b86) (w 0x574022826301f2 0x1cba131c00702be 0x98c2118acd00be 0x1c0a9815d008a))) (q (q (w 0x73c0fb40078256 0x9e41138626808b 0x180c5c9844084c7 0x28e45df84e90d4a) (w 0x3e43dc87bf074a 0x193c28383730b76 0x1eca13cc0050b02 0x16e44d9827905c6)) (q (w 0x47a13cc375000e 0x249425681ed015e 0xe9412882550112 0x1efc329821f003e) (w 0x193c3dc879d13b2 0x26cc2dd8581152a 0x13a429b411f8b72 0xe9404482930d4a)))) (q (q (q (w 0x47c4ff805506c2 0x26cc2c0864f0b76 0xe643db411f8b72 0xb8e13c85810c9e) (w 0x193c171811f0601 0x141c00282790b02 0x284207411f800e 0xb7c60389b70aba)) (q (w 0x8841ab82cd05ba 0x193c3c687bf0f72 0xed438442798b02 0x6fc026895b0092) (w 0x9e40fb8a8b049a 0x1dd42c0864f0f1a 0x1c08f80050f72 0x207c3c184d6809b))) (q (q (w 0x13ec2b941bf9146 0x2ac0df827989f2 0x12435e89210262 0x1b8416e82df0626) (w 0x1a9c12682f30a6a 0x3e415281f71516 0xab40038005009a 0x12026c375023e)) (q (w 0x249440e41bf800e 0xe7c49080890262 0x954384882300ca 0x1440fb8a9504a2) (w 0x7c2c0865311ae 0x1ee43ba879d13b2 0xb8e026811f000e 0x1b8418a80ab07c1))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc06b87ad0e82 0xb5c16e82df0f4e 0xd4409880d301f2 0x13408f81bf05c6) (w 0x2d143f3871085c7 0x7c3a4805103ee 0xb8c3db87a505ae 0xd3a026c11f009a)) (q (w 0x7dc40889d106da 0x138c2748d2d0d46 0x157433789b30a86 0x1efc2e185b9074a) (w 0x141c3ba87b3000a 0x134003801d0262 0x77402e892e823f 0x4ac04a83170d3e))) (q (q (w 0x1a7447842e381f2 0xc5c29b8b4f0d3e 0x160432780f90aae 0xd4609585b91366) (w 0xfc061883b0719 0x24bc0e78249006e 0x1740e7c1b3047a 0x141c1718351047b)) (q (w 0x47c002801d02a6 0x134003812b0022 0x28456f88aa8493 0x1f7402b88cd045e) (w 0xb8c18b8a7485c7 0x17cc12481f7049a 0x142c0864f0c42 0x47e003811f01f2)))) (q (q (q (w 0x8f40fb824d1c15 0x143f985810c42 0x47c3ea87b7159a 0x4ac008801d02a6) (w 0x149208fc04d000e 0x65c51c824989c6 0x27643df88c7074a 0x2a54098801b0f66)) (q (w 0x742dc89b30b02 0xd46026811f037e 0x231c0cb86f71155 0xd5e00e813105ae) (w 0xd5a1bac42707fd 0xd4407c87e50092 0x193c098801b0166 0x47c00e8581152a))) (q (q (w 0x7742b54351809a 0x9041288239158a 0x22ac5a788f103ee 0x231c0cb83170462) (w 0x1df43f687b705ae 0x193c54a83510fe6 0x47c00d81bf0b02 0x13400e81310a0e)) (q (w 0x8c603281ce823f 0xd46238846f07d1 0x9942c580c511f5 0x29d431c859103ee) (w 0x1c6407c831711e2 0x3160af812b159a 0x9a1abc05f0e6d 0x1dc1f78379005e))))) (q (q (q (q (w 0x227c024802f87e2 0x9342c0862106ae 0x1fc062823103ee 0x4400e8153037e) (w 0x5740af80070256 0x162062c11f009a 0x19403b41bf8442 0x22aa1abc7090e4e)) (q (w 0x3e446387e50bd2 0x2cc0958acd0132 0x2a5432781310036 0xba1c6c01d0b02) (w 0x54c1ab838d00ca 0x5740af812b0022 0x1c026811f018a 0x1f9407b85ce805f))) (q (q (w 0x6641478049064a 0x12b4463858f00ee 0x1dd44ec87090e4e 0x193c05987b70f72) (w 0x22aa147c581152a 0x7dc126828f05ae 0x54c2c0864f005e 0x5740af812b0022)) (q (w 0x31400e81310036 0x1e003804d023e 0xbe0f482270c29 0xdca026c14503ed) (w 0xb745e140c581d6 0xbcc46b80b10776 0x47e02b89a503de 0xb044008997072d)))) (q (q (q (w 0x89e276817704ce 0x1932133c0b30da9 0xa3e25784c1143a 0x1ecc14780c50955) (w 0x1e3446585be818b 0x12bc2608a1d0b26 0xdc69042f3800e 0xdcc33381f686e7)) (q (w 0x1c06282f30956 0x1382062c007077a 0x235c2368a1d068a 0x1e744ec828f066a) (w 0xa3e06280070f66 0x11a407680a10755 0x1304012837b0032 0xcba174c00705d2))) (q (q (w 0x1a7c128825505ba 0x7bc3d3847701aa 0x6450e80ed0946 0x1c29e8b1901ab) (w 0x1e840e3814285e7 0xa3c17482f30fae 0xf4a0a1c53d018a 0x12b408a827384e6)) (q (w 0x2cc14c83ab091a 0x1dd43d9879d13b2 0x2cc089428f8912 0x99a06ac0d501b2) (w 0xa3c06a87a119a2 0x14f406281430262 0x63414440c5800e 0x35627684bd1596)))))) (q (q (q (q (q (w 0x13b40038227166e 0x106417d4113818a 0x76423683028287 0x235c50e834509c2) (w 0x6363d9879d13b2 0x1cfc3a080ed0755 0xb5c3a44227943a 0x63411380d704cf)) (q (w 0x50c144840101aa 0x13b414f81310276 0x33c00380c50226 0x11bc0f540c5800e) (w 0x12a4200839d08ae 0x177446680eb01ea 0x44e1fa85c3150a 0x114a09dc26d06fd))) (q (q (w 0x130458c41438982 0x1c06281590032 0xc540d3897e818b 0x63629a864501da) (w 0x4c2113c0b304cd 0x45c05080eb05b2 0x1e744ec89a503de 0x5fc6f6426d8f66)) (q (w 0x123404183aa8513 0x1dd46c7803c8107 0x199c147c12b0f72 0x13cc0a282e983ee) (w 0x28743c642f3818a 0xbee29a86450982 0x12447d80a10919 0x12ac25489310b0a)))) (q (q (q (w 0xba41528d2d01d6 0xa9600382f305f6 0x66a174cd8f131d 0x263c097805714de) (w 0x1604310812b05d2 0xfd445782e485d3 0x65c13e8cde85e7 0x13cc0a281f705d2)) (q (w 0x61a0a2c2a5018a 0x167425d81e30cbe 0x27d42b58b29085e 0x138c18b8b4f11e2) (w 0x25438487030e26 0x54c244823d1a5a 0x19140088115003a 0x78e2dc89b30a6a))) (q (q (w 0xfd417283371751 0x1efc2ae824d115e 0x1b8c35e87b90f66 0x4b4089423d8a6a) (w 0x227c6c587fb05c6 0x14d4322801d0262 0x160431085c30bba 0x4426082e902fe)) (q (w 0x146a089c24d0256 0x26cc08980570452 0xba40bf823d0b72 0x4ac0af81e303ee) (w 0x3141528007028a 0x7dc17481970492 0x51400e815f03c6 0x3140958007054a))))) (q (q (q (q (w 0x44c06780068227 0x1dd413987b28227 0xd74256848d0756 0x28741d64145822a) (w 0x9260bc86e683c7 0x51405983050262 0x78c26080d905ae 0x122429a864506c2)) (q (w 0x36608980c5000e 0x7b40d4800104f5 0x9542e686070c46 0x87c4918bbf064a) (w 0x1e744ec826d0ca6 0x1c28387b90eea 0x19142db88c901b2 0xf82000c1130a6a))) (q (q (w 0x1e9c3b9828d010e 0x3b40c68d01093a 0x235c33a88c30382 0x177c2e185dd143a) (w 0x12043c241458b02 0x1d2409880a1060a 0x51406b82d7044e 0x14d432283610002)) (q (w 0x44c062800701b2 0x12ac2748a048003 0xeac04180eb0d4a 0x35c0a287ac8107) (w 0x36608980c50f3a 0x4c44ec81d90b01 0x36427980010f5e 0x2cc13380c50226)))) (q (q (q (w 0x13cc3d7813101b2 0x1620d4c0c50002 0x12c256800b0116 0x248c08b848d0756) (w 0x2cc1ec87b90eea 0x4c405982d70e92 0x40d480d910da 0xcd42368a9c8003)) (q (w 0x13041ae87090e4e 0x5640ae82d70032 0x7409880b302be 0x1c00081130036) (w 0x162c01c853a8097 0x28241b184010a46 0x3ec23682170cee 0x232413288c7032e))) (q (q (w 0x170c2db84ad150a 0x130416b80b3024e 0x6c025812b0022 0x40a9801d0262) (w 0x10ea000c113000e 0x100429d858b0316 0x314c0ab8a090a46 0x232413288c7032e)) (q (w 0x170c2db84ad150a 0x1112003c46d0166 0x90433a4039862a 0xeec3f685cc8097) (w 0x26ec16440d981f2 0xd8c4a081970bd2 0x1242db89c10082 0x7dc2788d988227))))))) (q (q (q (q (q (q (w 0x55e6788130824f 0x80c0048275005d 0x1e546808181044a 0x170c2ee8039093a) (w 0x7da017c5810bbe 0xb0c36540399a52 0x119c1b184011282 0x20409880bd162a)) (q (w 0xb7c2af8561030e 0x2efc16689d912b6 0x270436685af0a96 0x14a423686450da6) (w 0x1ef432085350b6e 0x62e2c987b90eea 0x20d40c380810261 0x6a639087350046))) (q (q (w 0x16b4132808102ad 0x199c2b6818714ae 0x82c27d83170f02 0x9941bf815683b3) (w 0x20d452b880f0856 0x35c0ec86670a52 0x2704369802f0032 0x7042c085df0b6e)) (q (w 0x235c16e82d7059a 0x16f432683cb09f6 0x164c18b85350dc6 0x82c0d4855d08ee) (w 0xb842de84fb0796 0x1b4c37181c105ba 0x14d423b88d70c9a 0x40c583170b26)))) (q (q (q (w 0xbc410884a8805f 0x164c31d857b0802 0x55e07585b70d9a 0x1d220c5c19d114d) (w 0x67646187410166 0x4e624381390005 0x28320d4c8790411 0xf640df41d9859a)) (q (w 0x114420083e6837f 0x170c347804917fa 0x19ea0f1c5b71382 0x2ff20f6c4110526) (w 0x1245cd42098836 0x174248823e8417 0xfe438481fd1a52 0x2704147852903ee))) (q (q (w 0x1761ec87bd0b6e 0x235c17082490e5d 0x5c02e831701f2 0x1c2202ec41d07b2) (w 0x14412081f71bd6 0x2f44ad884b1516 0x37840fb40518226 0x1ef4028803d0423)) (q (w 0x1744ba87b90eea 0xcbc0f9405d8256 0xb7416f866704a2 0x1fb423b858111ae) (w 0x14f402e831701f2 0x78c09e405d855a 0x7bc2ee80a103ee 0x1ef43db85c30756))))) (q (q (q (q (w 0x76446b41e387b2 0x78c10bc31703b3 0x78e000802f00ba 0x170c2ee80510279) (w 0x85c02e87bd0f66 0xbc000805d03c6 0x61c0d2834e80a3 0x1edc19282551246)) (q (w 0x87c3dc87750f7a 0x2a3c3298a0b05ae 0x17629a8645177e 0x2a419282550b99) (w 0x1dd43ce8653043e 0x14d43228bbf0f72 0x1a7c16f82a883c7 0xc5c23b8b551416))) (q (q (w 0x2efc29e81ef03c6 0x1741d585350c8a 0x78e0008051005e 0x28c39388670351) (w 0x28402083770f3a 0x1dcc04380b68083 0x2d54505863905c2 0x78c1808041062e)) (q (w 0xeac09e80490012 0x170c32285dd00ba 0x422180510a6a 0xa542eb4041805e) (w 0x1b4c3dc87bd06d6 0x27042e18a850a6a 0x295a028c1310b6e 0xb7c08f80b104c6)))) (q (q (q (w 0x2d543f887ed0006 0xc5c07c80f508ee 0xbc29e81d700a2 0x177c2db89c10262) (w 0x14d43228bbf0b02 0x14615680010082 0xcf40c382550881 0x82c09f80b1069e)) (q (w 0x2efc2e185dd0262 0x14d43ba87b90c8a 0xc9433a405d81ee 0x1763db805d04a2) (w 0x2de0bc805f02a1 0x3e45aa82e10e5e 0x1074028897500ba 0x10429a86450256))) (q (q (w 0xdac22881f680a3 0x1242db89c103de 0x1762e185dd027a 0x1ef402e820b0f65) (w 0x4c42e185dd027a 0x40208051042e 0x20740d283ce80a3 0x1e744ec8643118e)) (q (w 0x4fe01780010f7a 0x18e434f80ab1c21 0xb7c54787a70756 0xc5c23b8b551416) (w 0x23245df8051027e 0x170c2db86450bba 0xbc02081310a6a 0x236412884d28083)))))) (q (q (q (q (q (w 0xf64147855d1956 0x1af43df87bd0f72 0x1edc29a8645177e 0x7dc2d4870880a3) (w 0x32ac656824104ae 0x4ac02889750aba 0x14d435e87bf0f7a 0x11d425881ec80a3)) (q (w 0x1a3c1d28cb30112 0x170c2ee813d0012 0x44c3d941a58756 0xeac09e80a1034a) (w 0x16e42ee89b300a2 0x1ef43db87bf0b86 0xbc02080010eea 0x1d40a840518886))) (q (q (w 0x12040bc80e301ce 0x1cbc05e841d0256 0x3e446b82cd05c2 0x14418b81d9062e) (w 0x1d614983fe80a3 0xe94201848700aa 0x38e07b87750f72 0x95c0f382330e11)) (q (w 0x32ac0fb825104aa 0x38c4ba855d195a 0x1edc3dc86bd0256 0x38e29a8645177e) (w 0x1dd43dc840300e9 0x7dc12b81be80eb 0x1ecc2ae8cad1956 0x4f405580b100ea)))) (q (q (q (w 0x1edc3df80e30756 0x1af409887750f7a 0x1d62e185dd0a6a 0xc058825101b1) (w 0x1df43f884770382 0x14d43228b55177e 0x2dc4ba40d981f2 0x3e4170872f01b2)) (q (w 0x19145aa812b083a 0x1d418b81d90a6a 0x14409885b91366 0x146020802f0002) (w 0x1d623089250569 0x2a41e7818b0b99 0x1d607b8075015e 0x1c9c240817901c1))) (q (q (w 0xeac0d280a30602 0x87c50e832500ea 0x1edc3ce89d9177e 0x23243dc87750f7a) (w 0x14d432283610b6e 0x110c02880410002 0x282c5474075805e 0x1641a387a48153)) (q (w 0x69c0c180870012 0xeac31c813d14ea 0x26d406480a9048a 0x110c03a831716aa) (w 0x19141b085c30bba 0x16602880410a6a 0x35a03acbbf027d 0x1d40a280a90c86))))) (q (q (q (q (w 0x23241b080590262 0x170c2db86450bba 0x10602080510a6a 0x2f44ad84c10531) (w 0x293a028c15505b2 0xcf407e84af064e 0xe7c04280b10956 0x191424481390006)) (q (w 0x16607585350dc6 0x4c402c80cf0f65 0xbc02080eb00a2 0x43de87750f72) (w 0x11ac067838080a3 0x290a02cc41b13a6 0x4c402487bd00ba 0x177409e80a100b2))) (q (q (w 0x110202ec3ab0b86 0x2efc1c9833d1792 0x1eca03ac5350c8a 0x1cc1ff87090b52) (w 0x32ac2cd82411726 0x7dc2ae85290a96 0x2ac02e87bf00ea 0x28400480590262)) (q (w 0x2efc02883ab027a 0x191435e85dd1366 0xbc29a85c30b72 0x1ef43ba87b90082) (w 0xb8446b40098002 0x3ac16c80bd0046 0x1fdc0748a5680a3 0x235c0e08003002a)))) (q (q (q (w 0x16042ef85c30bba 0x1662db89c103ae 0x17627e84fb0b79 0xab402c8af714ad) (w 0xb342c085df0382 0x1304041405991ae 0x12240958003129e 0xe2db89c103ae)) (q (w 0x9fc2e682010329 0xb2416383bb035a 0x16400180a10162 0x12240eb811f03ee) (w 0x270423b81c101ea 0xb342dc89b30b6e 0x1b8c02e88d705ba 0xa12001c3170a6a))) (q (q (w 0xe1c38684e10c32 0x1d1c39584c102f2 0xb8400180cf00b3 0x4c423b88d70482) (w 0x407580ed00a2 0x2418b8041005e 0x80c02e88a28007 0x70437182dd010e)) (q (w 0x235c1d586390d3e 0xc5c15684770a6a 0xe01780090006 0xd8c32288130bad) (w 0x9450e8687043e 0xa7c0aa84e30982 0x1e7401780410002 0x2492004c0eb0006)))))))) (q (q (q (q (q (w 0x2324192808b08c2 0x2cc2db88d7095a 0x1ee401780090262 0x1e7400087bd0eea) (w 0xeac004c00313b2 0x1e142408726804b 0xbc01280a10146 0x96001879d0082)) (q (w 0x24012824b0261 0x230a004c0030f3a 0xa7c0c684ef10ae 0x9618b88d70122) (w 0x3b40ce8a0b01ad 0x9409885350c8a 0xbc02080030012 0x21c70840038002))) (q (q (w 0x18e434f83ab05ba 0x1b8c02e8003034e 0x11dc29a88d70382 0xe0178009062e) (w 0x16544f380b103a5 0x1a3c54285dd0dea 0xc5c13b40098b86 0x11bc41b89e70f6e)) (q (w 0x4b44ba815b08e2 0x1b8c0ac81310256 0x1f8c2e18a850a6a 0x9600e85b70d9a) (w 0x200c18b859305d5 0x1ef43f889351272 0x742e1868f0262 0xf32017c0010006)))) (q (q (q (w 0x3434238804188de 0xbc028c5930c82 0x1b4c35e813103ae 0x1f8c4e085350dc6) (w 0xc00e85b70d9a 0x2d3c09d402f8002 0x1b2c25885290a96 0x1de420488410b26)) (q (w 0xbc3d987d50fb6 0x1b4c3228131004a 0x742db86cd0a6a 0x137a012c0010006) (w 0x9340e2822f0a1a 0x54c1ab87b703ee 0x5740af801d0262 0xd42017c41d025e))) (q (q (w 0x164c2de86410abe 0x20dc0178073862e 0x14d4371815f0262 0x1b343f185810c42) (w 0xc00e80010b6e 0x2112017c02507b2 0x7409887f1053a 0x54c5c084e080eb)) (q (w 0x2114257839f003a 0x1a3c00e81311082 0x1cc3db40838b86 0xf6401780750106) (w 0x1a3c36687e3004a 0x14d42e185b70dc6 0x57c000801d0262 0x11c451e40258006))))) (q (q (q (w 0x121c09980550dda 0xbe00e813108ea 0x28841ce84710d01 0x12cc258802f091e) (w 0x1a3c2ee8a850b2a 0x74098836b0b86 0xe941e3802e80ab 0x2c4a0402f9966)) (q (w 0x11c42238141147a 0xcec655400b8892 0x1ce41a86c10b6a 0x12c4039847107d1) (w 0x167402740758966 0x16d42b9404f85ba 0x14c436b85ad0676 0x12c4027841508e2))) (q (q (w 0x144413286510966 0x1b4c37185df062e 0x14d42c086450d7a 0x1fdc3c087f1106e) (w 0x400e81310f7a 0x116a041c003004a 0x2161b58487092a 0x10c42b082dd06f9)) (q (w 0x7dc1268cad045e 0x14a4042897506ae 0x4bc07c80f70f72 0x57c0988153025a) (w 0x4ac012801102ba 0x2a1429a86bd0106 0x742c086210b86 0x858006)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503671327),(1,12482510879),(2,129208120197234),(3,571993890013025285341912162335),(4,284757342565251230070105980959),(5,3992222690680578007960241661566814187677802522),(6,2332729674414459505956166010355734),(8,86871888511009),(9,59485062437019639940397353020015870024),(10,10551893420373096783894),(11,995415378846400626),(12,1277980),(13,12214255649),(14,1761313),(15,3691372576),(16,86871888756769),(17,14429650968),(18,119859250618399),(19,7379418288996815585420),(22,1360182754641494030),(23,57491281290571076827766944551212933146),(28,15772434478),(30,3689560502618242146318),(32,7708226808319087319489469645004834),(33,1035941726299537454),(34,1040432129304018990),(35,56523960509000859153277068),(37,11878760480),(38,8523413677836461826094),(39,1711574588062138421),(40,940948082461254392904694816802),(42,2089335805294862098986154632405018),(44,4442357787694319411049301308309528),(46,25502195772),(47,932333094333259921),(56,8486488680436583743642),(57,13873608924723545833505),(58,62481179983671064510977919890294579216),(59,7637672708778065272974),(61,18943649132875699966899021046912172066),(62,569514684466311547505743290383),(63,62568774074514735678816272),(64,1824012830639841356),(65,119859250511903),(66,981886979455311899),(68,409868250168680467),(70,12550791327),(72,986406528108871734),(73,4649841499469529739936993154085152445725687814),(74,70730683554865774146175009),(75,87971601793169),(76,819742003264167969),(77,931034281038624805823571484751),(78,127005874413600),(82,963870386016215063),(93,842268248410013742),(98,129208119935007),(99,534854781291855223646099546248),(101,1058448727105191982),(102,32702370422052108453716446717818917153159797424134),(103,1794255),(104,85772108693537),(105,3959881760),(106,8671010167668145307762),(107,12215099446),(109,15532676472404940611606),(110,391843957598109727),(111,644071375254192175),(114,7416487435122425118868),(120,69823841746828046554751146),(121,8671005642625155195053),(125,120411020066973),(128,15532671977602480005158),(135,837755302798901281),(139,282276625233717865230715060255),(140,1396207697464320022),(141,114860719424477891580616733),(142,569518312424578215683681878046),(144,30829305680793253087166470),(145,544750443698991235197847158899),(146,819741996754403358),(147,1058472370967044142),(148,8670960626971792859293),(152,1753174),(154,127008761127078),(155,63229100089386),(158,1288047087694594062),(160,1288046537603203086),(161,986400479318876313),(163,56826155070417468740812952),(171,986351546889887771),(173,846820508149126327687409426454),(176,819741997626818590),(182,10671595665),(187,1058472920454709362),(189,767579045237236939775961128998),(195,14905419600110310195234),(199,102816619053134),(200,517972787999858726),(201,13892845727),(202,12081004712),(205,2176927492972508094490),(209,102816149545006),(213,842273745968218226),(216,851283145722814619),(218,12148154512),(219,579421832738645061460455710750),(220,8486322025807343861928),(222,4243228573493239406624),(225,409870999954382877),(226,4243161012352741285919),(227,927841584031326240),(228,113261911859232),(230,13873563895874768879689),(231,4685766512095163339147367293264014),(233,57491443542417545648572998805444771846),(234,12618523262569463603279),(235,1612415116274950179),(237,842273747042017394),(239,8782530964222715566986650928168974),(240,1360145915297783822),(244,1342130966160048171),(245,247614305093061503704348508178),(247,355810211233259546),(248,12214255644),(249,8782565638935489725668479102959648),(251,1425454),(253,11437445244293988343833),(260,8486488680436113522802),(263,517963990765625373),(264,15772278830),(265,9731956782),(268,470998320466051795553780915749505871372314),(270,4026990640),(271,175925887426592),(273,3210003715041821712398),(280,4685766519349013472295415683719313),(283,113811198836895),(285,3959873568),(286,70729761343715594738090017),(292,120960708747417),(293,391843406298734618),(295,87421509443607),(297,156546838469044241108743050036489664741382),(302,120410617634973),(303,711652309981650974),(304,856720401538786439463030382670),(309,14020939676883748233242),(311,103371201042077302919839766),(315,940869190163957114404801576988),(316,24696889392),(320,102816485367922),(321,102816619585650),(322,14564294809),(323,100067639189619),(324,166029410254883),(329,224852409729030),(331,30225064149929771279728646),(333,113809185431598),(336,3758358545),(337,842273747646120104),(339,1017933376915390515),(341,1837523629186318408),(344,247724370401951767),(349,113647513509919434832543798),(350,1058472368484507807),(351,481935193209544730),(357,1010262439420710375717817466898),(360,118210050646062),(370,32644686820714090854678562),(377,911156513600874107215492276258),(379,14832697501),(382,517946396431958042),(386,83566574952471),(396,819738698756382743),(397,126034722966855094764986394),(398,1612351895698726950),(399,824246703410585742),(401,13208386729563971575887),(406,103916399558813),(408,837753099548024890),(420,30226576990133590396829724),(421,4021768550023289962530),(422,490950089381412898),(423,14942272545964605792262),(425,50583642456090),(428,1058472920589369458),(431,817072465820229513076214587411),(435,8634058098081557733406),(439,927828394858102817),(442,1837523629790355535),(446,31133529438104465258635282),(447,930965972413156858389449736226),(453,517963990832963606),(455,25840670941201),(456,130872971697813208642543630),(457,14942074387581001416719),(461,119311374639219),(462,47834259308566),(467,927825092095434830),(469,17594266632214),(470,7718395964),(471,245138424829987260424484356114),(472,12765664862997775097882),(473,1396163716931960857),(475,981870490875019297),(476,10671579197),(479,945853785933807672),(481,199018786078797),(484,767579347320991775760293568543),(488,1558296054712582170),(490,963870386419859479),(491,450410545104248866),(493,120408268603551),(494,10805018672),(495,1396146123604959254),(498,986405979695562867),(501,1504245711217672206),(502,129204428611630),(505,113812742193227),(511,224307083640911),(513,481935193746874447),(518,10469253151),(521,3689560502618242146321),(522,63145794518829499165175907157927165986),(523,940945662838588103936665059362),(528,119860996235379),(529,981871590655082529),(532,1540278906014588953),(534,986391685038006431),(538,124259109585010),(540,8154280614884291125279),(542,11806753963575886675998),(543,8670811987840037240947),(551,6937153602761295863205643621220374),(554,1558296054712647754),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,1035907085977788447),(559,11806753963569981030430),(561,311),(562,86871620321313),(570,1558295504352788506),(571,3959816224),(579,463918595677175822),(581,96217939001489),(582,17594266599438),(585,411078048925822023393198867443441444667426),(587,2066251526631850164238),(588,3221487645),(589,7718240312),(591,129207314538655),(592,247723820377620494),(595,30226244885683270161145890),(598,30790016974870),(607,10671595670),(609,1058441029919817774),(615,128652524994609),(620,94018982895770),(623,63228496011351),(627,194620672491619),(628,194621209362531),(630,129208120270962),(631,15705358563),(632,15436898419),(633,15705333875),(648,1414180314733232159),(649,47832447205401),(651,100949106358957323512569887),(658,1040455773099507878),(666,413),(668,7785373773),(671,10551893411576601034759),(672,32342566095827116572925966),(674,129207784415402),(676,58830449360938),(677,7785513064),(680,8486322015906839584791),(684,1540347076943732758),(689,6899870500373311791134),(691,96217939026073),(692,15906472108),(693,7181451306),(702,1017933376915914866),(704,432),(705,103366643761295),(706,124808731189362),(707,134155586912370),(708,134155586650226),(711,175925887434799),(714,856757880895007686586643243027),(716,96218006151325),(720,1040455772025569327),(724,109415424419900207481585771),(725,100615985512601),(731,420),(732,416),(737,428),(742,14315123789751604543522),(746,15089887040847405711394),(750,3514655),(751,3547451),(752,424),(754,114860719424482289627127837),(755,126458401571015),(760,103366643867762),(761,3547423),(763,10662668463157113323554),(764,3350817),(770,113811198918822),(776,3186987),(784,3547439),(785,3186995),(788,129757607059571),(790,986405978688839795),(796,32989308665882),(798,32438814507037),(800,7785472088),(801,10551929453568162258970),(803,8043753311868605218931),(806,7718273084),(807,3547457),(809,3691380768),(816,128652524994639),(817,175925820325935),(818,100066161795102),(819,3959808032),(823,3514703),(826,4026925088),(827,396364600662482975),(836,26391433527334),(839,3514715),(845,13873608931871378169917),(847,32989308600346),(851,4026916896),(859,3481963),(863,126451555434552),(864,6912933944),(867,7785504860),(869,203417369329714),(870,3449203),(871,202317388120111),(875,6980042808),(876,120960977551517),(878,846820507706404471567714803734),(879,837770147146154099),(885,96768432914478),(886,463919145969901590),(888,842273197621723251),(889,1540347076876484630),(891,11141234737),(933,127006882013353),(937,846779546565165170),(938,8633918500793740501106),(964,127005874331694),(966,1441278886632980512),(967,7505070978810781986970028349177906),(971,1072111691360831840131811246127),(972,130872972157180921396854798),(977,287),(983,1040455773166624883),(986,963872585039945786),(1001,65894353303266140340469810),(1007,8486484176836486152307),(1008,886435798775263908915116195919),(1009,1666451723256750181),(1010,17044175241230),(1023,842273747041992818),(1026,846779546565034098),(1027,7018293144695921463842028973703194),(1028,842273197286178931),(1029,12214255646),(1031,196819561537571),(1032,32342123373969347006685210),(1038,11437373169657520209951),(1042,70730646661362233630933022),(1043,175925014822941),(1044,3449209),(1046,8671005645374336917646),(1054,1693416687648833561),(1056,517964540790104090),(1058,12765664862997775466522),(1061,3758489632),(1063,103366643802266),(1064,3481959),(1066,247723820579020825),(1070,87421711728782),(1074,3691249681),(1075,968391028141899890),(1077,1695942),(1079,111611168940177),(1080,1695899),(1083,15839617231),(1084,129206509478030),(1085,129758144512043),(1086,1058448728514674830),(1087,11142297321521979711530),(1092,175925618925600),(1093,13892698183),(1094,12215115830),(1096,711647909988532254),(1097,101167352135703),(1104,87421241925774),(1105,282280554095039643588122443794),(1106,968374535870169230),(1109,175925820325936),(1111,202317387653161),(1113,129207382007967),(1114,63779392602162),(1115,129758144102575),(1119,522480784801194034),(1122,932341340871843994),(1123,11437373169657520111647),(1124,3449143),(1126,10551893420373029634070),(1129,3416379),(1130,86322065391674),(1131,4026990624),(1132,486447589735653418),(1133,108207347321666798088405022),(1134,113262181089338),(1135,238047958810662),(1136,3481903),(1139,7896026206101379940494),(1141,3383607),(1144,7785504828),(1148,103366643802269),(1150,3416445),(1151,113810192195741),(1152,932341891634380959),(1155,111833681743350910123655184),(1157,96218006151322),(1158,111833681806401304906842142),(1160,12617998514),(1161,2312442300355490579888528234397719),(1162,96217939001494),(1163,102816082550934),(1164,1062978718233223343),(1165,175924612169745),(1167,3416411),(1173,708167596824432720079648669710),(1181,1035930179346415677),(1183,118210788794518),(1184,196819494158374),(1185,8633787858466026315806),(1187,534855084556336815274632355976),(1190,113260167282749),(1191,8486340030308973068315),(1192,3481969),(1193,1035948325181448397),(1195,481935191867514909),(1197,102264782405689),(1202,522468138336845856),(1204,8486484158686758821927),(1206,3959685137),(1207,7718404188),(1210,8043708259925788049435),(1214,343),(1216,100617193595030),(1219,3416435),(1222,87971601694747),(1226,3800344561948100517910),(1227,15772434587),(1228,129207314800782),(1229,15772434575),(1230,1053928081825964123),(1234,355810211233259542),(1237,7600878300365559554063),(1239,96218677321870),(1241,3416427),(1242,12215058489),(1244,208914390679612),(1248,3449191),(1254,11409670193),(1260,102266795671609),(1266,13577857567431432994846),(1270,129204361674911),(1273,1035928531555958934),(1274,7181402172),(1277,13872987458213081710622),(1288,10671571089),(1289,119311374598343),(1292,86871082672158),(1294,12483526717),(1297,93468153200689),(1298,1058472919918108847),(1299,644071375254183978),(1312,12765628834200219279389),(1317,846820507706706249576388157522),(1318,95667175784480),(1322,986376289995956366),(1325,86871619608606),(1327,968374537144442910),(1330,968374535332282392),(1331,1441182670305615901),(1333,927827290380279867),(1336,203417369460786),(1337,100065222270992),(1338,481918149437284378),(1340,113810125045910),(1341,1558295504352813130),(1345,87421510402081),(1346,3514711),(1347,1058448728716075162),(1349,3758481440),(1350,981863889644036127),(1352,196819494387782),(1354,3547447),(1358,120960775823505),(1359,85772107980828),(1364,8634112154473641828406),(1365,8486434619096563007647),(1370,1695815),(1378,526977238139502632),(1382,981871589849776161),(1383,13872987458213014601758),(1384,1842027227269890082),(1387,16617195862012337906097615151594356742),(1389,66498742218954119836795020),(1390,95667175751712),(1395,127000640020519),(1401,129207783759947),(1407,129207784538314),(1420,129207382007965),(1421,1378133375638200343),(1422,120960977158287),(1428,1630361895557636173),(1431,208914927673436),(1438,16443408573),(1442,8043744286519219970071),(1443,129205234262173),(1447,21475319849),(1450,175925820325920),(1458,118211594469399),(1467,932332544577454225),(1471,932333094467485841),(1474,87971601817742),(1481,1842027226665984034),(1482,10551929453568162258958),(1487,127006881923177),(1489,15772278929),(1492,14021182880059786469424),(1493,1058470169796755610),(1498,12618090910408166268950),(1510,102816485294234),(1515,1035927981598785678),(1516,124807925784691),(1521,463919143889264672),(1522,1040428282691272873),(1526,103915862720668),(1527,103915862761628),(1531,96218408771726),(1533,120407261962385),(1534,1035946125889749142),(1540,101717040857265),(1544,113810192195729),(1547,15906611372),(1552,1666447868322136114),(1556,837748699420827695),(1558,129206173646957),(1559,11031603344631304355874),(1562,11437499272096421175334),(1571,206715904393272),(1572,202325776760880),(1582,96768768688283),(1584,1058472916629209118),(1589,86871082917918),(1594,101716571013289),(1597,87421443293326),(1598,100615985504398),(1599,224308023312483),(1607,103366643679391),(1612,85771571290140),(1617,128653464543262),(1620,108202698242195238399959087),(1621,202317388111920),(1622,202317388111919),(1635,128656685768782),(1640,113261912113209),(1641,96768767614991),(1644,1695915),(1646,11812593819),(1649,824246703410593945),(1651,96217938968721),(1653,1035945572240769113),(1654,128658296356969),(1665,124806650757288),(1670,206715971493944),(1671,1058449279075877039),(1676,842273747780321437),(1686,127008761110703),(1696,11437499272096421175318),(1703,8486430115490425069607),(1713,126455515504777),(1719,103366643671197),(1723,1035914785915191329),(1728,6936696433977169420381),(1729,13872987473606244515896),(1738,1396146124410445865),(1742,747805852612901954708832616486),(1755,119310837670039),(1763,15772278943),(1764,968374535937319057),(1768,981886983817895994),(1769,8486331036855090684078),(1770,113259899387928),(1782,166029410254886),(1788,788217356233130129),(1803,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc37680b10199 0x27042e1868f03ae 0x74098840b0b6e 0xc5c18d8510805f) (w 0xfd4005802e810f 0x203c2ee801d0262 0xd4c2db89c10a52 0x2e2e1868f07a2)) (q (w 0x16e400580870f65 0x20c04285810bbe 0x2e0008003004a 0x11c418b804f0829) (w 0x12c402a80730f66 0x1914098800b0966 0x14d437186d30d7a 0x20c294880f010a))) (q (q (w 0xc00e85b71382 0x13ec34d805c8017 0x1af4005802f89fa 0x20c29a86e30da6) (w 0x11c433b88a28017 0xf5c135804f06d2 0x1fc18b8b4f0a22 0x1b4c32283530816)) (q (w 0x16042ef85350dc6 0x16dc4e08529101e 0x57c098815300ea 0x14d436986bd02ba) (w 0x2c01783d9003a 0x4ac0128011010a 0x1b8c36986bd0106 0xd22005c0030a6a)))) (q (q (q (w 0xfd437683d708de 0xbe00e813107ee 0x32b4117856106f9 0x1dc03281f7049a) (w 0x4bc07a802f12ea 0x5640a9812b025a 0x1df42c086210d7a 0x1edc18b804f0fda)) (q (w 0x14d432286d30dc6 0x1ca017c15d0e5e 0xfd41eb83490856 0x14d436986bd07ee) (w 0x24ac05089f280ab 0x1dc02480650282 0x18e413280550faa 0x2b343978317005e))) (q (q (w 0x2c3db877d0fda 0x740a985c30bba 0x440ae81590002 0x20c001812b004a) (w 0x23c14982ca8017 0x2a142ee853f08b6 0xbe23680fa804b 0x3ac09686f30951)) (q (w 0xeba032c01d0262 0x16f403281570ac2 0x3d42608b4f009e 0x1ef44a787db062e) (w 0x191400581310256 0x2a1429a86e30da6 0x4001801d0b86 0xbc37640658b26))))) (q (q (q (q (w 0x1ce00e813102a6 0xc5c238846f04ed 0x1cc3eb87b30c82 0x1224098812d00ca) (w 0x6400e85350dc6 0x164c005800302b2 0x156c43d880280cb 0xc5c2de83ad0d3e)) (q (w 0x13c429a86e30f7a 0x19603285930002 0xfdc020c0410c81 0x1b4c35e87b91b06) (w 0x27040eb85350dc6 0x1ce00e81310b6e 0x1cc18b805d00a9 0x1b8c244813103ae))) (q (q (w 0x742db89c10a6a 0x4005800302b2 0xd2a039c0650b26 0x152c16e847108de) (w 0x2d3c2948d0d0c82 0x19403987b30ef2 0x1b4c32281310b26 0x196001801d0a6a)) (q (w 0x1004039c02f08ad 0x54c075812d0952 0x1d6260801d0262 0x17740a083e30049) (w 0x9618b86390b86 0x228c16682511155 0x154405980ab058e 0x18e413280250142)))) (q (q (q (w 0xc5c5a7804f00ea 0x1ef43fb87810fb6 0x1b4c32284890262 0x170c54285350dc6) (w 0x56400c8001003a 0x4ac00580650006 0x9601784588003 0x3ec252846d03a9)) (q (w 0x940998487073e 0x74098815306d6 0x9626085c3150a 0xbe6558b19198d) (w 0xbc120810700b1 0x57400080250f66 0x6426085350d7a 0x6005800302b2))) (q (q (w 0x35dc54e89530509 0x64260801d08ba 0x2001c12b02b2 0xd0a000c00b019e) (w 0x1e0a005c2d304aa 0x960c081850ad6 0xbe0cb8b9f0dad 0x23242468cd30571)) (q (w 0xb6c2d940598b6e 0x21fc103807a80cb 0xdc555407b9956 0xef41f2407f918a) (w 0x1943934083821a 0x1bfc08d871080cb 0x1ecc2948ca8810b 0x14a403d40878f7a)))))) (q (q (q (q (q (w 0x18843dc87751852 0x68429a86bd0b02 0x126c1578bb480f7 0x22fc27386a30102) (w 0x1edc2c984df0a72 0x7da047c5c3150a 0x7f40fb40a3835a 0x2ae11c81f68153)) (q (w 0x7da057c23f03ed 0x6cc0fb40b783f2 0x19e03381f6819b 0x7da030c06103ed) (w 0x1ac0fb40d9846a 0x1b603681f680d7 0x7da070c1af03ed 0x9640fb40e384b6))) (q (q (w 0x3a64f681f681cf 0x7da076c9af03ed 0x2f5c0fb40f59232 0x3e637881f681ef) (w 0x7da07dcbe503ed 0x31d40fb40fd98ba 0x44e43e81f6820f 0x7da08dcce703ed)) (q (w 0x16a40fb411f916e 0x4e669681f68257 0x7da09dc2211ba5 0x24540fb413f9216) (w 0x51642781f68283 0x358a0a8c91703ed 0x23e40fb41558442 0x5e666e81f682af)))) (q (q (q (w 0x7da0c1ca8703ed 0x23140fb41859202 0x63668781f68317 0x7da0cec1b903ed) (w 0x37e40fb41a58362 0x6a62b181f6834f 0x7da0d6ca2503ed 0x88452641af8c0a)) (q (w 0x6ce1108adc8363 0x7da046c08d03ed 0x122c0fb41b98b32 0x3c607881f6837f) (w 0x7da016c2210059 0xaf40fb41c18ace 0x75e5fb81f683ab 0x7da0ecc82d03ed))) (q (q (w 0x127c0fb40f381e6 0x16602c81f683c7 0x7da0f3c23703ed 0xf6c0fb407f80fe) (w 0x7e611881f683db 0x4c20e7c1cf03ed 0x2b9c1d941f7803a 0x1c9c19880650852)) (q (w 0xbe1b1802e80cb 0x7520b5c16b11fd 0x289c0a441d5855a 0x1d720a4c0eb05ea) (w 0xab4000866501a6 0x13c1e3841481a7 0x23f432286d307ae 0x14d4237847112a2))))) (q (q (q (q (w 0x1d5c36085e10b72 0x7f618b876b0ece 0x34c0fb82ad0cca 0x6fa069c0010eba) (w 0x2d54100c70901fe 0x194c46b8257143a 0x80e29a864505ae 0x34a103c01f01a6)) (q (w 0x164c6c141d583aa 0x85e22486ca8417 0x1afc10582711a82 0x160454a85350da6) (w 0x8aa105c5b70d9a 0x93403d821d05de 0x2a540d082b30c42 0x18c450407b8b02))) (q (q (w 0x66c177858e80c7 0x1ec03180870292 0x68415982b70142 0x14d4322815301a6) (w 0x16dc4e08581152a 0x75429e82d70416 0x1ef2031c20703ee 0x191416b80630cc6)) (q (w 0x15ea031c1d50a6a 0x6f203dc4fd09ee 0x31429e875d0ece 0x80450e408780c6) (w 0x5bc0dc40d384ae 0x21e10180868293 0x2b4299812102f5 0x12b436b8a95016a)))) (q (q (q (w 0x85a090c2710b02 0x16e42568121130e 0x1d5c156866503ee 0x314283875d04e2) (w 0x3a2090c08700c6 0x6e409040e9832e 0x23a0bdc08702a6 0x59438481bf021a)) (q (w 0x14f43dc817b0e86 0x21c09081f70a0e 0xc5c31c416580c6 0xb5c256824f01d6) (w 0x594090808704e2 0xc446ca8296810f 0x2a5405a80ad0626 0x160425681f7043a))) (q (q (w 0x1d9c545824d04e2 0xab4332875d0eae 0x48600f8086816b 0xbf419c822903bd) (w 0x5fc54180eb0c72 0x2840568c3500f6 0x16dc2568a950d9a 0x1ee13881f70b02)) (q (w 0x141c29e8083011d 0x7403180c5016a 0x21c3dc812103ee 0x21c05a82d700f6) (w 0x1ee0908063018a 0x7c043c4ed0071 0x22ca047c06300f6 0x23c00e800501aa))))))) (q (q (q (q (q (q (w 0x18c062807b18c2 0x1ee4b6871680c7 0x1d72047c2570ce9 0x60414440ad8002) (w 0x194c069821e816b 0x14d432280010eba 0x167425340c5803e 0x34341fb8cab07ea)) (q (w 0x1af43dc877513b2 0xe7421285350da6 0x1c2408d80a10dda 0x1fc3d9836b07f2) (w 0x2b40a982ad0f7a 0x7dc03187bf0aba 0x37444fa407f818a 0x62c0b5810d0772))) (q (q (w 0x4640eb40d38f7e 0x6fc03080d58142 0xfe438481198236 0x276403280d30f66) (w 0x2a1403f8063055a 0x16042e186d3152a 0x7dc0a980ad0a6a 0x2ddc3844065818a)) (q (w 0xb9450e80ff07f6 0x276411e88af043a 0x2b429a855d0d7a 0x1efc0628065049a) (w 0x18c15687750f72 0xbe017842880cb 0x23fa03fc23b00c9 0x3540c540c582de)))) (q (q (q (w 0x34e036817318f6 0x20415585310dad 0x61c2178ac51652 0x141c12888f11726) (w 0x2d3c18b804f1372 0x1d5c3b381fd08be 0xab400086650eda 0x16e447e89b300ca)) (q (w 0x7dc29a86d30c8a 0x1a7a040c06300fe 0x6fc30880eb03d2 0x944267804f0b9a) (w 0x1fec4558317169e 0x1b8c3698645004a 0x46404040d58a6a 0x20208cc581152a))) (q (q (w 0x12e420a40d381a6 0x95c38686ff07ee 0x13c10e805d085e 0x70450e89f511e2) (w 0x20406a811901a6 0x1914032802505ae 0x14d437186d30d7a 0x960318581152a)) (q (w 0x34202ec4af07ad 0x54c01281190372 0x9603f82d70102 0x14d4322866300c9) (w 0x244a012c2d7004a 0xacc15b8321048e 0x14d4322833f1096 0xeca031c581152a))))) (q (q (q (q (w 0x160454a82db005e 0x1cda017c5c3150a 0x2232032c71902ce 0x133c23b407f804a) (w 0x34e0ee81f28103 0x62a06ac15303cd 0xa8208cc06703ae 0x4aa090c70912b6)) (q (w 0x328c4d988910482 0x1db42dc831708ee 0x4ae10880010eba 0xfbc01d804b0309) (w 0x4ac03680c5143a 0x14a450c89e480db 0xe1402e84e0818b 0xa6c1f883830bce))) (q (q (w 0x1d9c29a86bd018a 0x2b4000876b0eae 0x1b40a9801d01aa 0x13cc026405d8422) (w 0x1b40d6801a81ab 0x2ea2095c05d004a 0x10f465183171432 0x193c35e86e303f2)) (q (w 0x3542c085350022 0x740a980ad0002 0x174012806d0036 0x6c06681190256) (w 0x9402e806d02a6 0x4012880a80bb 0x32ac2ad887680db 0x1af4000876b049a)))) (q (q (q (w 0x2b66e3805d0a6a 0x943ce801b0ccd 0x199c3ae411980ba 0x59602e812b8002) (w 0x9340d9863d153d 0x217463d81750242 0x256c5454121829e 0x46409080b90cce)) (q (w 0x594034816500ba 0x53e1d185468243 0x27920b3c04903c1 0x1af43b5824d0a52) (w 0x3044032416b8a6a 0x5ee0348153063e 0x3420bfc0ff021d 0x54c18f8b851822))) (q (q (w 0x48402e800102d6 0x5ac03480ad0232 0x2b602e8001015a 0xdfa08cc0cf0ec9) (w 0x2d3c2de864d0962 0x1d942c98317009e 0x191436986e3019e 0x7dc3ab875d0a6a)) (q (w 0x40568c6102ca 0xc5c2d388f0815b 0x1d7412689e508be 0x1db429a86bd0c8a) (w 0x2b6000805d015a 0x199c3ce41659b8e 0x83c38e416b804a 0x374432641818e5e)))))) (q (q (q (q (q (w 0xc418f4185943a 0x15745d4418b8b56 0x66e3df824d0b1e 0x5ec0b3898d14e9) (w 0x1b8c3108a1d0336 0x14d42c086450d7a 0x6c47f816500ba 0x2b40908153004a)) (q (w 0x2fc086814080bb 0x48605c81a6815b 0x1b7c06680ad0fbd 0x1baa056c05d017e) (w 0x9343cc41418152 0x1120b2c0bf0092 0x2fc104404580ce 0x6440cb86de82cf))) (q (q (w 0x1dac29481270eda 0x24320bdc06d0002 0x47400781d304ea 0x1f7c227813111b6) (w 0x1d9c3ab817b0eca 0x21442dc8987123e 0x1d842e18a850bc2 0x3e000805d0eba)) (q (w 0x47653282e1159d 0x49c3b683230262 0x1dac29a86d30ec2 0x1b42f088510002) (w 0x113a093c00f00ba 0x3c0508127023a 0x14d42e186d3150a 0x3e036800100ba)))) (q (q (q (w 0x20a08ec05d11b9 0x49e007806d015a 0xc8c2c98cc70a95 0x5ee2f088510a52) (w 0x474093807b0102 0x3c056813100ba 0x4340df407b80da 0x1ee007807b015b)) (q (w 0x3c03680bf0fbd 0x2502086c05d00f6 0x95c386836b01d2 0x3a62f0885108ee) (w 0x8341fe83710125 0x32ac33a8a910786 0x95c48d84e5063a 0x174012870d0fba))) (q (q (w 0x193c35b89510b72 0x2144294880f0b02 0xc8c33040938bc2 0x214402e80e90126) (w 0x1cd2049c11b0bc2 0x19d4170893b0382 0x24c38b82571096 0x1b72049c11b023a)) (q (w 0x56a074c7d5074e 0x9bc074836b19d6 0x24c05080b901d3 0x1b3408681310fc6) (w 0x1ec2e185b7150a 0x3e007806d00ba 0x1b612b893b0ce9 0x1743868a6b011d))))) (q (q (q (q (w 0x94406989cc80f7 0x94109831708ee 0x24e2c087670eba 0x34e52d825f0d81) (w 0x1d841fc80930e01 0x24e007805d0002 0x17401281670121 0x24c056811c821b)) (q (w 0x19c63e86fc824f 0x2a1404d83f908e6 0x14d42e1807b0da6 0x5bc0f6407b89de) (w 0x4c403d81268137 0x1fc0f1809b015a 0x3e049800f021a 0x26c007806d0e2d))) (q (q (w 0x24a007c093015a 0x19c511406d80fe 0x19d412083ed0152 0x16ca03dc149143a) (w 0x48405f87b512b6 0x1ef408e85290236 0xd0412b80848137 0x177c3278a1d0102)) (q (w 0x1a3c29a86e30b02 0xdc4e640818b86 0x2041a081bf00c2 0x1604327809b143a) (w 0x3c03d85350da6 0x3e049806d0292 0x4ac007403782d6 0x1ee0ba8bfa80db)))) (q (q (q (w 0x13040818b1d14a9 0x1ed45f1408182de 0x2a7a042c7bd12b6 0x2143538a8b062a) (w 0x372402d816d063e 0x3c01b806d02ea 0x474333800e806f 0x2743ae400f806e)) (q (w 0x3c00080250eb6 0x14d4322878c806f 0x1fc0078149143a 0xde0b5800f806e) (w 0x256a036c1730315 0x4ac545806d0cce 0xe2007c00f006e 0x12c420b403789e2))) (q (q (w 0x23f4322833b00ff 0x7f418b83d712a2 0x17842dc853507ee 0x7dc008811500aa) (w 0x1d843b387570eba 0x216000876b00ba 0x212049c00f006e 0x1db42f088510646)) (q (w 0x1d8400781f70126 0x216000876b00ba 0x1b8c2c98041159d 0x14d41fb86bd0da6) (w 0x1d9c3ab800f03ee 0x43b5805d0ec2 0x23f4322807e8083 0x15418b83d712a2)))))))) (q (q (q (q (q (q (q (w 0x17842dc853507ee 0x3c0208011022a 0x1d843b387570eba 0x214126876b00ba) (w 0x1e2400d40418002 0x101420b4055804a 0x1542c98579062e 0x1d5c0fb804d09c6)) (q (w 0x1d841fb80250036 0x14d437186bd0c8a 0x31842db86cd0eba 0x3c000805d0082) (w 0x5a42b085f6809b 0x105c1708ba9096e 0xc5c1eb8b4f009e 0x1b8c026824d08be))) (q (q (w 0xfdc32286bd0da6 0x1d5c3ae800f0a6a 0x17400087610ece 0x84c0e7404d80de) (w 0x6c0a980d50022 0x13e007801d004a 0x117c65183171751 0x23f4322804f049a)) (q (w 0x17842dc853512a2 0x104000875d009a 0x402e876118d6 0x15a41aa80268003) (w 0x21bc054802b0aaa 0x18409081bf0986 0x642f283b6804f 0x20a446988fd0136)))) (q (q (q (w 0x170c2db85b90d1e 0x6c03d81490242 0x1060008025001e 0x234c50e82a705f1) (w 0x1ec02085b902fe 0x3ac01384ef0292 0x400e81bf0242 0x94007801b02a6)) (q (w 0xb140aa8078804f 0x18e416682650276 0x14d432283b90b1e 0xac18f80eb02fe) (w 0x6c0a9805b1422 0x40138025001e 0x1cdc17088aa804f 0x344033831e8057))) (q (q (w 0x9400d81530292 0x106013800f0002 0x6c026c1530315 0x3752027c025001e) (w 0x47402788ab05c2 0x93402e85350c8a 0x9e0008041004e 0x6fc066806103ad)) (q (w 0x61403681808083 0x7dc002801902c6 0x4013807b02da 0x13e012800f0036) (w 0xedc01589570031 0x1914126806d021e 0x13c020816d0a6a 0x3c00d802700f6))))) (q (q (q (q (w 0xaa020c001004a 0x87432282cd0f2e 0x112027c5350b02 0x1160a480d10172) (w 0x9400d804d0001 0x30b42b9404d801e 0x9bc1b185230a4e 0x17844a8801d0106)) (q (w 0x3c0fb85c3150a 0x4740f2802a80ab 0xb4116819700aa 0x12401a80330142) (w 0x34407f8b850296 0x178429a88e10c8a 0x9c022824d02a6 0x3c012801b0002))) (q (q (w 0x12015c04d0082 0xc5c02740558102 0xac0688055023a 0x104022824d009a) (w 0x3c00d8001004e 0x3e1768001804a 0x2012c0430001 0xb5c6234027816e)) (q (w 0x14d436987ad19da 0x10607c80008057 0x2021c2810001 0x7d400040458652) (w 0x13e0ff8000809b 0x202ac1110001 0x42c000405d8212 0x1b617f800080c3)))) (q (q (q (w 0x2037c1050001 0xc2c0004079860e 0x1fe184800080f7 0x2040c30d0001) (w 0xcac00040838506 0x24e00788d4810b 0x204dc9110001 0x3d4000409d968e)) (q (w 0x2de5d58000815b 0x2c6a06acc8f0001 0x44c00040f5801e 0x2ee05d800081f3) (w 0x207fc2a30001 0x1d5400041038ea6 0x4260078d9c820b 0x2085cd190001))) (q (q (w 0x18b4000410d8346 0x4460a28000821f 0x2089c1510001 0x17c4000411b82ae) (w 0x4866b78000823b 0x2093c7ff0001 0xcb4000412b8306 0x5160c680008277)) (q (w 0x20a4c8050001 0x63c0004151887e 0x55e0d2800082ab 0x20adc1ab0001) (w 0x6a400041639012 0x5ae2c1800082cf 0x2046c08d0001 0x2f3400040f181e2)))))) (q (q (q (q (q (w 0x5fe216800082db 0x2091c1230001 0xb44000418184ba 0x4a609480008307) (w 0x20c2c3c90001 0x764000418b83b6 0x32e0658000831b 0x208bc00f022d)) (q (w 0x3c0314001808e 0x11e0768194801f 0x11a031c08f0e0d 0x62023c16d0176) (w 0xb5c256408f80ba 0x3f4187804a8177 0xc3c025815681db 0x55e18780788097))) (q (q (w 0x1f7a0c7c1370f55 0x8641d581310142 0x170c34785810be6 0x66e329875a8323) (w 0x265c0d1c7e10fa9 0x1020d2c4f10812 0x2b3a0d3c4f1132e 0x6240ce41a98cca)) (q (w 0x12ac260833317de 0x2040b68047006a 0x1622088c0270222 0x4dc3b64189967a) (w 0xc3c03d41378ed6 0x9c01583ad033b 0xc9c1a041ab806e 0x23620d6c0d70e82)))) (q (q (q (w 0x1db43b087651946 0x2d1407781f08367 0x4c4246813d172a 0x2d940dcc5c30bba) (w 0xd541c0816100b2 0x35c012811f0ad2 0xc3c13280f317da 0x1614065804900f6)) (q (w 0x9c04081110072 0x92406040598356 0x58200bc01717fa 0x35c00b81310446) (w 0x16406c8bef035e 0x32c02480390b0a 0x1ec18780810222 0x1e8200bc1ab004e))) (q (q (w 0x35c3d687411482 0x9410f80398f4a 0x170c34785350c8a 0x5c0b0807b061e) (w 0x9c03d830f0222 0x1660c787ac802f 0x4a06cc055002d 0x14e40e684df0962)) (q (w 0x1d944a18529165e 0x1d9c3b5876d0b26 0x1b8c2ee8851027a 0x14d42e185e10da6) (w 0xdc07b804907b2 0x364013801701d6 0x3ac0d381908027 0x6a406c8013002e))))) (q (q (q (q (w 0x2aa009c5350da6 0x29ca079c1d10396 0x63207bccd107f2 0x6b2088c0170062) (w 0x16041d5864f0166 0xe20b0c241023f 0x170c34785dd0c86 0x62403c418d8262)) (q (w 0x39460486ea8313 0x1b408d809f0702 0x24fc43381890086 0x2840248039060a) (w 0x1a3c2ee83ab027a 0x9c00b80eb0b86 0x444277802501b2 0x19944fd40398026))) (q (q (w 0x11d420085870b22 0xe43b0876506ce 0x170c34784ef0026 0x3ac06c85350da6) (w 0x4e0128111002e 0x236c0cb86f70335 0x1d841b384870092 0x4c098818d0ed6)) (q (w 0x44406c85e110a2 0x4e00b80eb004a 0x5e13280bb0035 0x2cc3b0816718d5) (w 0x7dc0958025002e 0x4200bc0130036 0xdc009803980de 0x6141d64017802e)))) (q (q (q (w 0x59a01bc1f7026e 0x17400c802102b2 0x5ec1f187da8043 0x2cc1ce87e50056) (w 0x3ac0108807034a 0x178434788510082 0x6c0fb801d0b86 0x1b600b80250026)) (q (w 0x1384236897d1495 0x54c26081810802 0x1b4012801103ee 0x59c06240258026) (w 0xb5c40e409f8ed6 0x1af404f857d04ca 0x942c08535152a 0x4c00d81f7003a))) (q (q (w 0x4e036801709de 0x5e3b581b70ec1 0xaec05388650df9 0x9629a86d30262) (w 0xcfa036c173027d 0xad4132807f061e 0x1b44da80250576 0x14d43278a950da6)) (q (w 0x4c0df81830b02 0x940308012804b 0x54c09f8012804b 0x4e0098061004a) (w 0x210442283a51339 0x49c278899a804b 0x1b605480130196 0x1bc08180110095))))))) (q (q (q (q (q (q (w 0x2a4009899709e2 0x1ac023404b80da 0x4ec4a3406b804e 0xb241c080a3072a) (w 0x8c05e8481127e 0xc3c46b82cd05c2 0x74038802700f6 0xd4023406d8026)) (q (w 0x1b4013812707ca 0x1c3a023c01300d6 0x2f43ef406d920e 0x235a038c2e10046) (w 0x49c00e8071033a 0x38c07380fe80e3 0xfe4036810d00ff 0x1c404082650f1e))) (q (q (w 0x9c09385b70d9a 0x4c025806b008e 0x9c0768078808f 0x1ae0238021008e) (w 0x5a036c871008d 0x224c1d5401794be 0x193c19f82cd002e 0x11c07581570b02)) (q (w 0x12c035806d004e 0x1bc02340178026 0x5c04f81590032 0x5e02585350d7a) (w 0x177409e8049015d 0x164c412406b8b86 0x9415f87e880e3 0x643ef81a304c2)))) (q (q (q (w 0xeac050805500de 0x21442e1868f01d6 0x1c403680470bc2 0x96025801704ca) (w 0x7dc01081a50d95 0x9940368025003a 0x16dc42886cd002e 0x62200bc0470bc2)) (q (w 0x4c00b8083086a 0x5e013804b09de 0x2ba010c0270101 0x8408980670582) (w 0x18400b8013004e 0x237c0314013802e 0xc3c01082650b02 0x854055810d032e))) (q (q (w 0x35a00bc02700f6 0x3ec1208bed0ca6 0x840218017032a 0x4c013804100f6) (w 0x119450980c6802f 0x3cc0d780e30e96 0x65407080fb020e 0x54c00e8011010a)) (q (w 0x104021807b002e 0x5e0098021004e 0x1e943a080ef057d 0x863ad87ad0f42) (w 0x164c39d84b512c9 0x2102012c6650eca 0x5a020c765096a 0x3084235404380aa))))) (q (q (q (q (w 0xeac2dc80a1130e 0x11ac24080c0808f 0x15a41ad84210c8e 0x2f6407e82150c52) (w 0x265c01280eb00d6 0xc3c00b802700de 0x1240dc404b8086 0x18c0b0814080c7)) (q (w 0xc3c012804b0262 0x5c037804301d6 0x47c0238130804b 0x99407c8bd90336) (w 0x51403c816b0482 0x138c01380eb004a 0x25ba012c017132e 0x1eb43d2855d096a))) (q (q (w 0x1bc00c80410496 0x3ac00987af0262 0x10c01284f3002e 0x6416b8a668083) (w 0x1bac120806f0042 0x5c075813d0092 0x170c2ee8043004e 0x9402085810c9e)) (q (w 0xafc037873a808f 0x11c3b687650ec2 0x3ac01280430082 0x5e400b4025802e) (w 0x10e43880168083 0x641d880550845 0x1a3c0fb80eb00de 0x9601280170b86)))) (q (q (q (w 0x10412086530041 0x21c00b806f00aa 0xe401280430026 0x138200bc025002e) (w 0xd40568c1707ba 0x340c4c0874b1b6e 0x90403d830f042a 0x6bc055807f036a)) (q (w 0x13cc07c80a901e2 0x4c00b80cd0272 0x33427980f90062 0x9600980170272) (w 0x94041802701e1 0x4e00980170272 0x1d9439d84b51c2d 0x4e0468012802f))) (q (q (w 0x4a012c4f1016d 0x21fc03e40278392 0xc61268ded045a 0x178401388e10036) (w 0xd7a013c013019e 0x164c33483930a72 0x8b44b485d5030e 0x37b4192832104f2)) (q (w 0x1af435380b5049a 0xf642f088e10a6a 0x3201cc1250392 0x25a43b58551025e) (w 0x9346f6822d10fe 0x6c0fb85e111c2 0x16e44c3801d0fc6 0x6ec01380390026)))))) (q (q (q (q (q (w 0x4c29e804d032a 0x7c02c402783ba 0xac01b80588073 0x4c01c85b71192) (w 0x1a9a013c1dd004e 0xde0138013033a 0x22bc3f884b305c9 0x32ac00182d7165e)) (q (w 0x93413c85b911fa 0x14d435e80130aba 0x1f6c16b82f28007 0xac2ae800302f6) (w 0x2d413c81a9004a 0xdc0fb801b049a 0x178435e86d311c2 0xe00980270a6a))) (q (q (w 0x961028c2f0211 0xc943f8834f030d 0xc415880cf0756 0x2c353868910fe) (w 0x14c54582cf0c8a 0x1af41268279007a 0x178447080b50a6a 0x9e0ee816c8017)) (q (w 0xc0b681dd0015 0x946f6400b8026 0x934353888905a6 0x1d5c3b3876b0342) (w 0x1914001828b0016 0x4c2f088e10a6a 0x2241be400b8a7a 0xc940ee839f1bda)))) (q (q (q (w 0x21e43d2816d15fe 0xf402489ab1332 0x1e9c3d5875b0d4e 0xa2c278800b0ee6) (w 0x4c2f088e10006 0xd8c1f985488017 0x214418e8a910452 0xf44d580490bc2)) (q (w 0x1eac3ad8aa90f5a 0x2c00f87730f4e 0x684344400b8026 0x1784470822c804b) (w 0x9601380248057 0x35dc00c803f0001 0x54c3b5845d02b2 0x6a000c0030016))) (q (q (w 0x4c001800b004a 0x6009824d0002 0x1d02001c01f0025 0x160432780d7104e) (w 0x2532001c0030026 0x2e353830f013a 0x15c2c083911349 0x4c005801f849a)) (q (w 0xc3c04e400b8006 0x93424c86a70e76 0x3602005c0130016 0x164c4a686c700de) (w 0xb84187872b02fa 0x104c54586a70e1a 0x7c3eb87790fba 0x7e00580130006))))) (q (q (q (q (w 0x2cbc56883750d95 0xb7c187809b04ca 0x2a2c35386e30d9a 0x1d9c3ab85350b6e) (w 0x7c005876d0ec2 0x13ec367400b8026 0x21c403d401f89f2 0x4c353830f19b2)) (q (w 0x343ea400b8016 0x960c2821c801b 0xa1c040854f0b41 0x48c1ce804506c6) (w 0x60426084010db2 0x2cc0a9801900ba 0x56400981f70036 0xb5c01240278016))) (q (q (w 0x2a540fb8013049a 0x177446680eb0b02 0x7dc05980130b86 0x6641a682e4804b) (w 0x14e42d7846f04d2 0x164c3ea84ad118e 0x7c0128cd1049a 0x1af436980db016a)) (q (w 0x14d42db8621152a 0x6c05980270b02 0x9e009800b03ee 0x130436c803b02c5) (w 0x2c0ac801900ba 0x331c29c82e48063 0x664012824d0faa 0xc416b8593118e)))) (q (q (q (w 0x2a5435e80b5003e 0x9c2c085350c42 0x2c0fb801b0026 0x7ac56b8a7a804b) (w 0x3344463402786da 0x1f9454a80571a9e 0x7dc00d80b30b02 0x407580130016)) (q (w 0x54c0394001804a 0x170c54281810802 0x1382018c1f7004b 0x130400e81530736) (w 0x2c0ac80190302 0xe6206800a806f 0x99429284e314e1 0x65c049801d0102))) (q (q (w 0x934015822f03ba 0x16dc36685810c42 0x94c21584548077 0xe741c4836d004e) (w 0x10242e1868f0716 0x94c1b281c4804f 0x9c09680b108ea 0xec2048595004f)) (q (w 0x1a3c54285dd0a0e 0x160431080b50b86 0x7dc2db86cd0fc6 0x4c01b8039003a) (w 0x4d416240398016 0x15e40cb826509c6 0x164c11784090fa6 0x7401c824d0faa))))))))) (q (q (q (q (q (q (q (w 0x16dc36685810c42 0x4009803703ee 0x4bc00640018016 0x1f8c00080570266) (w 0x4c01b85b70d9a 0x141c00581f7003a 0x145c5798cac8003 0x7dc00e87f10fc2)) (q (w 0x24013400d89e2 0x177400684090b2a 0x170c3478a850cde 0x1f8c4e085350d7a) (w 0x2d400e85b70d9a 0xdc0fb85810c42 0x26009800b0002 0x1f8c00480510fb5))) (q (q (w 0x1b4c37186cd016a 0x14d42db86210d7a 0x7dc00e80370b02 0x600980010016) (w 0x2a32004c33705c9 0x22bc004400d9746 0x157459783ad078e 0x1b8c35e87f3049a)) (q (w 0x160431080b50a6a 0x742db86cd0fc6 0xaa004c013001a 0x2ad40e2400d849a) (w 0x2c000800903ee 0x12dc20b4001806e 0x1cec2c983270b7e 0x1604327824d0eae)))) (q (q (q (w 0x4c29a86e30d7a 0x296c41e40098002 0x17e41ff40278e3e 0x22d407a84568057) (w 0xac23784050936 0x170c54285f50c46 0xac1fc81688057 0x4542c980270192)) (q (w 0x1d9c3b083f70012 0x7dc00085350da6 0xf1c4b740098016 0x14cc1a685d50556) (w 0xc84192847108de 0x9e2c7849b0b5e 0x19341bf84b10231 0xb7416f83371752))) (q (q (w 0x1d5c0048593004e 0x1604327824d0ece 0x14d437186d30d7a 0x2c0fb80130002) (w 0x5c402d88e68003 0x5944524009812e 0x2fc53c400b8b02 0xae4da8a8a804f)) (q (w 0xde6a783df0e55 0x534019c03302c5 0xee0a981928073 0x2dfa01eca110001) (w 0xac009403f82ea 0x1c3c1c7872c8057 0x51c0ee810a8083 0xc9400c849302de))))) (q (q (q (q (w 0xa4418782ad0932 0x12fc05080e88087 0x126402180190a0e 0x10400f830f02fe) (w 0x93405a81b11096 0x18842e18a851422 0x2c29a86bd0b02 0x2e00980010056)) (q (w 0x9ba00cc0270001 0x29e403480a11116 0x1042e18a85019e 0x2c01f802b0032) (w 0xe2005c0130002 0x2c00085ab02e6 0x15a41ad8ada8017 0x155410d80d1182e))) (q (q (w 0x13c014803519c6 0x35401e814d02a2 0x6600581530002 0x65c2ae8c490a41) (w 0x124126802d00ca 0x284074826f06c6 0x52c00e810f09e6 0x40a9814d007a)) (q (w 0x160431085c3150a 0x6400985350d7a 0xca00cc00b03ee 0x54c0a680190b56) (w 0x54c0c980010016 0x403080010016 0x2e06081768003 0xda00ccd4f10a9)))) (q (q (q (w 0x125c47589ab00ae 0x9e444824d0c8a 0x4f405080eb02b5 0x40aa8013002a) (w 0x40aa801300ae 0xb543d040158f46 0x269400940298e56 0x46308013038e)) (q (w 0x4a41ac84e0805b 0x140a980110982 0x2c1ea802d0002 0x70c3d2400b8002) (w 0x29406b80910e82 0x400980270632 0x1cac00c87a0804f 0x660058013004e))) (q (q (w 0x6844258243001d 0x1d5c3b3875b0ed6 0x2c00980010032 0xdac4ca400f936a) (w 0xdbc1ea89b51aee 0x3c00e81f70036 0x1512005c0130016 0x4276811d009e)) (q (w 0x665458012801f 0x9e005801514b6 0x4c0aa80570019 0x34c000818b03ba) (w 0x9c0fb80111aee 0x2e000800b001e 0x26943d08029022d 0x4c41ea80130002)))))) (q (q (q (q (q (w 0x9e16a8a8a801f 0x9c04880d70041 0x8c009800b0002 0x13a41e1400f801e) (w 0xd3c1f586a303d6 0x1cbc0cf8403074a 0x26cc0458075118e 0x12b43378a85152a)) (q (w 0x16042dc85410fca 0x57439887370b86 0xf5402b89b50942 0x7dc008801b06de) (w 0x2c000800f003a 0xb5400c400f8026 0xefa00cc75b0e3e 0x170c1328a850ab2))) (q (q (w 0x7dc1ea825f0a26 0x1d6c16a8019003a 0x3e000800f0e3e 0x2a2a00cc30f0239) (w 0x4c00e801514be 0x8600780010106 0x8e00080c302b5 0x40aa81ef0025)) (q (w 0x1cdc408872e804f 0x7dc0ae8159011e 0x40aa8013004e 0x3c010802301d6) (w 0x15400b40278016 0x9c2e1868f00de 0x3c010802301d6 0xc3c06a400b8016)))) (q (q (q (w 0x54c29a86450b1e 0x26d4009800b0056 0xc3c50881b0801f 0x18400980010292) (w 0x49a00bc00f0016 0x54c030800109b2 0x2e005800f002e 0x2c1ec81550055)) (q (w 0xde417b400f8002 0x54c00384e110d6 0x26d400d801103ee 0x400583d902aa) (w 0x68406e4007801e 0x7dc00980071aee 0x55400789b50036 0x1e000800b07b2))) (q (q (w 0xbc6bb846303f5 0x6c003871f04be 0x554009800f03ee 0x1e000800b07b2) (w 0x2c003803b001d 0x2e2628128800f 0x3e12680190ce9 0x5e00080130006)) (q (w 0x66000804f0315 0x1c0a9800b0285 0x2e00080170022 0x1f9410e80eb0309) (w 0x16dc02b824d1192 0x7dc05987db05ae 0x6c00580050026 0x5c00080110032))))) (q (q (q (q (w 0x14a408085b68043 0x4c01080238342 0x400880190036 0x2e8c38b4021802e) (w 0x160af8001000a 0x26419d80df00ed 0x6842db88c9118e 0x4c0058021000a)) (q (w 0x54c00c81f70036 0x1c00080170022 0x3184011876a800b 0x4400c801b000a) (w 0x160008013002e 0xb945688c7f0785 0x417381048017 0xc40084017800e))) (q (q (w 0x163a00cc0010006 0x1f94075818505ae 0x16dc46485350c8a 0xc00d81f70166) (w 0x8a40a740218026 0x1f7446388af05ca 0x33443ea824d198e 0x16e44d9802100ae)) (q (w 0x238405a85b71192 0x14d435e801f0bc2 0x6c0fb80b30032 0x17c00980050006) (w 0x1c00181530022 0xf0414240198002 0x15740cc82e509c2 0x93404c8095118e)))) (q (q (q (w 0x2d400f80190872 0x178435e88c911c2 0x40a985350b6e 0x6c0028013000e) (w 0x9200cc00303ee 0x4008801b0166 0x2ea00fc00303ee 0x64277801f054e)) (q (w 0x6c0fb801d0166 0x6600280010006 0x14a4457800b0439 0x26cc35e89e50cca) (w 0x328c12685b90a6a 0x643ab87670eda 0x2e00280010026 0x4ec0a44015802a))) (q (q (w 0x34009401980ba 0x54008818b03ba 0x2c0aa801300ae 0x3c009400d8002) (w 0x640d9400f8002 0x440c5801703ba 0x40aa83d9001e 0x1600680050016)) (q (w 0x2600e80610011 0x8744a683271931 0x3dc10e400b85ae 0x9340058121061e) (w 0x4c001801b0012 0x1c0b98193000a 0x1840ad4003800a 0x400280030172))))))) (w 0xe 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h31 h32 h40 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h112 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,Z2064,Z3493⟩,⟨(R Z404 u104 104),Z1268,(R u112 Z2256 112),Z3722⟩,⟨Z647,Z1481,(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1795 u67 67) u97 97),Z2947,Z4005⟩⟩,⟨⟨Z187,Z1129,(R (R Z2115 u73 73) u97 97),Z3543⟩,⟨Z512,(R u82 Z1325 82),Z2309,Z3771⟩,⟨Z719,(R u62 (R u32 Z1513 32) 62),(R Z2644 u123 123),Z3920⟩,⟨Z935,Z1854,Z3001,Z4038⟩⟩,⟨⟨(R u69 Z277 69),Z1182,(R u98 Z2163 98),Z3596⟩,⟨(R (R Z559 u67 67) u73 73),Z1381,(R u112 Z2359 112),Z3828⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2719,Z3944⟩,⟨(R u18 Z981 18),Z1905,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4062⟩⟩,⟨⟨Z334,(R (R Z1233 u96 96) u120 120),Z2205,Z3644⟩,⟨Z613,(R u60 (R u32 Z1413 32) 60),(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3868⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 (R u56 Z2768 56) 62),Z3969⟩,⟨Z1027,(R u40 Z1963 40),Z3341,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),Z2076,Z3500⟩,⟨(R u1 Z421 1),(R (R Z1286 u73 73) u81 81),Z2276,Z3733⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),Z2597,Z3902⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z4018⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),Z1141,(R u34 Z2125 34),Z3564⟩,⟨Z524,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3786⟩,⟨Z723,Z1532,(R u60 (R u56 Z2652 56) 60),Z3926⟩,⟨Z940,(R Z1875 u5 5),(R u60 Z3087 60),Z4043⟩⟩,⟨⟨Z300,(R u56 Z1189 56),Z2174,Z3616⟩,⟨Z565,(R (R Z1392 u95 95) u123 123),(R u112 Z2370 112),Z3833⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1917 34) 40),Z3319,Z4087⟩⟩,⟨⟨(R u69 Z341 69),Z1239,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z617,(R (R Z1442 u96 96) u124 124),Z2512,Z3876⟩,⟨(R Z799 u48 48),Z1754,(R (R Z2805 u120 120) u126 126),Z3974⟩,⟨(R Z1046 u5 5),Z1973,Z3445,Z4119⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1107 82),Z2088,Z3517⟩,⟨Z460,(R u18 Z1299 18),Z2283,Z3741⟩,⟨(R u69 Z664 69),(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2965,Z4024⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3577⟩,⟨Z530,Z1349,(R u62 Z2335 62),Z3792⟩,⟨Z728,(R (R Z1550 u96 96) u126 126),(R u60 (R u56 Z2664 56) 60),Z3932⟩,⟨Z952,Z1886,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4051⟩⟩,⟨⟨Z310,(R u56 (R u32 Z1197 32) 56),Z2183,Z3620⟩,⟨Z590,(R u60 Z1398 60),(R u63 Z2398 63),Z3854⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1715 34),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z3325,Z4097⟩⟩,⟨⟨(R u40 Z362 40),Z1248,(R u60 Z2231 60),Z3691⟩,⟨Z625,Z1453,(R (R Z2538 u81 81) u97 97),Z3881⟩,⟨Z808,Z1766,(R u56 (R u40 Z2878 40) 56),Z3981⟩,⟨Z1053,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3465,Z4127⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1115 82),Z2096,Z3536⟩,⟨Z497,(R u82 Z1316 82),(R Z2299 u61 61),Z3752⟩,⟨Z707,(R u62 Z1507 62),Z2630,Z3913⟩,⟨Z922,(R u98 Z1840 98),(R u62 Z2971 62),Z4029⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3591⟩,⟨Z544,(R (R Z1367 u31 31) u59 59),(R u62 Z2349 62),Z3809⟩,⟨Z735,(R u32 Z1620 32),(R Z2696 u120 120),Z3937⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1893 69),(R u62 Z3196 62),Z4057⟩⟩,⟨⟨(R Z323 u5 5),Z1211,(R Z2195 u59 59),Z3637⟩,⟨Z606,(R u60 Z1403 60),(R Z2404 u48 48),Z3861⟩,⟨(R u32 Z780 32),(R u98 Z1737 98),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨(R u82 Z1012 82),Z1958,Z3333,Z4107⟩⟩,⟨⟨Z400,Z1259,(R Z2245 u48 48),Z3703⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u112 Z816 112),Z1778,(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨(R u69 Z1063 69),(R u56 (R u40 Z2021 40) 56),Z3475,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4153,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1077 18),Z2065,Z3495⟩,⟨(R Z405 u104 104),Z1274,Z2258,Z3724⟩,⟨Z648,Z1490,(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1796 u67 67) u97 97),Z2948,Z4007⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1130,Z2117,Z3553⟩,⟨Z518,(R u82 Z1328 82),Z2311,Z3773⟩,⟨Z720,(R u32 Z1514 32),(R (R Z2645 u119 119) u123 123),Z3922⟩,⟨Z936,Z1860,(R (R Z3017 u124 124) u126 126),Z4039⟩⟩,⟨⟨(R u69 Z281 69),(R u32 Z1184 32),Z2170,Z3613⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1388 u95 95),Z2362,Z3829⟩,⟨Z751,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1906 34) 40),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4079⟩⟩,⟨⟨Z335,(R (R Z1234 u96 96) u120 120),Z2211,Z3651⟩,⟨Z614,(R u60 Z1414 60),Z2488,Z3873⟩,⟨(R u32 Z789 32),Z1746,Z2789,Z3970⟩,⟨Z1032,(R u40 Z1965 40),Z3385,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),Z2077,Z3505⟩,⟨(R u1 Z423 1),Z1288,Z2277,Z3735⟩,⟨(R u69 Z658 69),(R (R Z1497 u95 95) u125 125),Z2604,Z3904⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z4020⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3572⟩,⟨Z525,Z1337,(R (R Z2326 u111 111) u125 125),Z3787⟩,⟨Z724,Z1534,(R u56 Z2654 56),Z3928⟩,⟨Z941,Z1880,(R u60 Z3091 60),Z4044⟩⟩,⟨⟨Z305,(R u32 Z1190 32),Z2175,Z3617⟩,⟨Z572,(R (R Z1393 u95 95) u123 123),(R Z2380 u126 126),Z3835⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2732,Z3951⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z3321,Z4088⟩⟩,⟨⟨(R u69 Z342 69),Z1241,(R (R Z2222 u111 111) u123 123),Z3682⟩,⟨Z618,(R (R Z1446 u96 96) u124 124),Z2513,Z3877⟩,⟨Z804,Z1763,(R u56 (R u40 Z2871 40) 56),Z3975⟩,⟨(R Z1048 u5 5),(R Z1984 u55 55),Z3460,Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1109 82),Z2089,Z3521⟩,⟨Z469,(R u18 Z1303 18),Z2287,Z3745⟩,⟨(R Z667 u73 73),(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R u62 (R u60 Z2966 60) 62),Z4026⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1156,(R u98 Z2148 98),Z3578⟩,⟨Z531,(R (R Z1363 u31 31) u59 59),(R u62 Z2337 62),Z3801⟩,⟨Z729,(R (R Z1552 u96 96) u126 126),(R u60 (R u56 Z2665 56) 60),Z3933⟩,⟨Z961,(R u69 Z1887 69),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4053⟩⟩,⟨⟨Z317,(R u32 Z1199 32),Z2185,Z3632⟩,⟨Z594,(R u32 Z1399 32),(R u63 Z2399 63),Z3858⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),Z3327,Z4103⟩⟩,⟨⟨(R u40 Z363 40),Z1251,(R u60 Z2233 60),Z3694⟩,⟨Z628,Z1455,(R (R Z2539 u81 81) u97 97),Z3882⟩,⟨(R u112 Z810 112),Z1768,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3983⟩,⟨(R u69 Z1057 69),(R (R Z2010 u111 111) u119 119),Z3467,Z4128⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1120 82),Z2102,Z3538⟩,⟨Z498,(R u82 Z1319 82),(R Z2300 u61 61),Z3756⟩,⟨Z711,(R u62 Z1509 62),Z2636,Z3915⟩,⟨Z924,(R u98 Z1841 98),(R u62 (R u60 Z2977 60) 62),Z4031⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3593⟩,⟨Z545,Z1369,(R Z2351 u48 48),Z3823⟩,⟨(R Z747 u31 31),(R u32 Z1623 32),(R (R Z2699 u120 120) u124 124),Z3940⟩,⟨Z970,(R u69 Z1894 69),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨(R u69 Z328 69),Z1214,(R Z2196 u59 59),Z3639⟩,⟨Z607,(R u60 Z1404 60),(R u128 (R u112 Z2473 112) 128),Z3862⟩,⟨Z782,(R u98 Z1739 98),Z2753,Z3964⟩,⟨Z1021,(R u40 Z1959 40),Z3335,Z4108⟩⟩,⟨⟨(R Z401 u104 104),Z1260,(R u112 Z2250 112),Z3706⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u112 Z818 112),Z1780,(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z1064,(R u56 (R u40 Z2027 40) 56),Z3488,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4155,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1081 18),Z2067,Z3496⟩,⟨(R u1 Z417 1),(R (R Z1282 u73 73) u81 81),(R u112 Z2262 112),Z3725⟩,⟨(R u69 Z652 69),(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2958,Z4011⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1132,(R u34 Z2119 34),Z3559⟩,⟨Z519,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨Z721,(R u62 (R u32 Z1515 32) 62),(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨Z937,Z1866,(R u60 Z3085 60),Z4040⟩⟩,⟨⟨(R u69 Z282 69),(R u56 Z1186 56),Z2171,Z3614⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1389 u95 95) u123 123),Z2364,Z3830⟩,⟨Z755,(R (R u32 Z1632 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3947⟩,⟨Z995,(R u34 Z1910 34),Z3317,Z4081⟩⟩,⟨⟨Z336,Z1235,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z615,Z1423,Z2499,Z3874⟩,⟨(R u32 Z791 32),Z1751,(R (R Z2800 u120 120) u126 126),Z3971⟩,⟨Z1038,(R u40 Z1967 40),Z3424,Z4117⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),Z2083,Z3506⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),Z2278,Z3738⟩,⟨(R u69 Z659 69),(R (R Z1499 u95 95) u125 125),Z2610,Z3906⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1810 34) 40),(R Z2963 u125 125),Z4022⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3574⟩,⟨Z528,Z1341,(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z725,(R (R Z1548 u96 96) u126 126),(R u60 Z2655 60),Z3929⟩,⟨Z948,Z1881,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4045⟩⟩,⟨⟨Z308,(R u56 (R u32 Z1191 32) 56),Z2177,Z3618⟩,⟨Z584,Z1394,(R u63 Z2394 63),Z3837⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2736,Z3953⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3323,Z4091⟩⟩,⟨⟨Z346,Z1242,Z2223,Z3684⟩,⟨Z621,Z1447,Z2525,Z3879⟩,⟨Z805,Z1764,(R u56 Z2872 56),Z3976⟩,⟨Z1051,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3462,Z4125⟩⟩⟩,⟨⟨⟨Z146,(R u82 Z1113 82),Z2091,Z3524⟩,⟨Z471,(R u18 Z1306 18),Z2294,Z3747⟩,⟨Z671,(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1829 98),(R u60 Z2968 60),Z4027⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1161,(R u98 Z2151 98),Z3579⟩,⟨Z532,(R (R Z1364 u31 31) u59 59),(R u62 Z2339 62),Z3803⟩,⟨Z731,(R u32 Z1617 32),Z2683,Z3934⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1888 69),(R u62 Z3194 62),Z4054⟩⟩,⟨⟨Z318,(R u56 (R u32 Z1200 32) 56),(R Z2191 u59 59),Z3633⟩,⟨Z595,(R u32 Z1400 32),(R u63 Z2401 63),Z3859⟩,⟨Z778,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),Z3328,Z4104⟩⟩,⟨⟨Z380,Z1254,(R u60 Z2239 60),Z3697⟩,⟨Z630,Z1464,Z2541,Z3883⟩,⟨(R u112 Z812 112),Z1769,Z2912,Z3985⟩,⟨Z1058,(R u56 (R u40 Z2014 40) 56),Z3469,Z4130⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1121 82),(R (R Z2112 u73 73) u97 97),Z3539⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1322 82),(R Z2302 u61 61),Z3763⟩,⟨Z716,(R u62 Z1510 62),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨Z926,(R Z1850 u104 104),(R u62 (R u60 Z2978 60) 62),Z4034⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3594⟩,⟨Z548,Z1370,(R u112 Z2356 112),Z3826⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2700,Z3941⟩,⟨(R u18 Z971 18),(R u69 Z1898 69),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1230 u96 96) u120 120),Z2198,Z3641⟩,⟨Z611,(R u60 (R u32 Z1407 32) 60),(R u128 (R u112 Z2477 112) 128),Z3864⟩,⟨(R u32 Z783 32),(R u98 Z1740 98),(R u62 (R u56 Z2755 56) 62),Z3965⟩,⟨Z1023,(R u40 Z1960 40),Z3337,Z4109⟩⟩,⟨⟨(R Z402 u104 104),Z1262,Z2253,Z3716⟩,⟨(R Z643 u5 5),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u112 Z821 112),Z1789,(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u69 Z1065 69),(R u56 (R u40 Z2030 40) 56),Z3489,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4159,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1083 18),Z2070,Z3498⟩,⟨(R u1 Z420 1),(R (R Z1285 u73 73) u81 81),(R u112 Z2267 112),Z3732⟩,⟨(R u69 Z653 69),(R (R Z1495 u95 95) u125 125),Z2594,Z3901⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1800 34) 40),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1135,(R u34 Z2122 34),Z3560⟩,⟨Z522,(R u82 Z1331 82),(R Z2324 u111 111),Z3784⟩,⟨Z722,(R u62 (R u32 Z1516 32) 62),Z2647,Z3924⟩,⟨Z938,(R Z1874 u5 5),(R u60 Z3086 60),Z4042⟩⟩,⟨⟨Z288,(R u32 Z1187 32),Z2172,Z3615⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1390 u95 95) u123 123),(R u112 Z2368 112),Z3832⟩,⟨Z761,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1916 34) 40),Z3318,Z4083⟩⟩,⟨⟨(R u69 Z340 69),Z1236,(R (R Z2219 u111 111) u123 123),Z3665⟩,⟨Z616,Z1428,Z2511,Z3875⟩,⟨(R u32 Z794 32),Z1752,(R (R Z2801 u120 120) u126 126),Z3973⟩,⟨(R Z1044 u5 5),Z1971,Z3434,Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1103 82),Z2086,Z3510⟩,⟨(R u1 Z426 1),(R u18 Z1293 18),Z2281,Z3739⟩,⟨Z660,Z1500,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2964 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3575⟩,⟨Z529,Z1344,Z2329,Z3791⟩,⟨Z726,(R (R Z1549 u96 96) u126 126),(R u60 Z2656 60),Z3930⟩,⟨Z950,(R u69 Z1882 69),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4047⟩⟩,⟨⟨Z309,(R u56 Z1192 56),Z2179,Z3619⟩,⟨Z588,(R u32 Z1395 32),(R u63 Z2396 63),Z3841⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1714 34),Z2745,Z3954⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3324,Z4093⟩⟩,⟨⟨Z353,Z1247,(R u60 Z2226 60),Z3686⟩,⟨Z622,Z1452,(R (R Z2537 u81 81) u97 97),Z3880⟩,⟨(R u112 Z807 112),Z1765,(R u56 (R u40 Z2875 40) 56),Z3978⟩,⟨(R u69 Z1052 69),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3464,Z4126⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1114 82),Z2093,Z3525⟩,⟨Z472,Z1311,(R Z2297 u61 61),Z3749⟩,⟨Z675,(R u62 (R u32 Z1504 32) 62),Z2623,Z3912⟩,⟨Z917,(R u98 Z1839 98),(R u60 Z2969 60),Z4028⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1167,(R u98 Z2152 98),Z3589⟩,⟨Z536,(R (R Z1366 u31 31) u59 59),(R u62 Z2348 62),Z3806⟩,⟨Z733,(R u32 Z1618 32),(R (R Z2694 u120 120) u124 124),Z3935⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,(R u62 Z3195 62),Z4055⟩⟩,⟨⟨Z320,(R u56 (R u32 Z1202 32) 56),(R Z2193 u59 59),Z3635⟩,⟨Z600,(R u60 (R u32 Z1401 32) 60),(R u63 Z2402 63),Z3860⟩,⟨Z779,(R u98 Z1736 98),(R Z2751 u125 125),Z3961⟩,⟨(R u82 Z1011 82),(R Z1955 u104 104),Z3331,Z4106⟩⟩,⟨⟨Z385,Z1256,(R u60 Z2243 60),Z3699⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z814,Z1777,Z2922,Z3989⟩,⟨(R u69 Z1059 69),(R u56 (R u40 Z2017 40) 56),Z3473,Z4141⟩⟩⟩,⟨⟨⟨Z186,Z1126,(R (R Z2114 u73 73) u97 97),Z3540⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1323 82),Z2307,Z3765⟩,⟨Z718,(R u32 Z1512 32),(R (R Z2642 u119 119) u123 123),Z3919⟩,⟨Z934,Z1852,(R u60 Z2981 60),Z4036⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3595⟩,⟨Z557,Z1375,(R u112 Z2357 112),Z3827⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2710,Z3943⟩,⟨(R u18 Z972 18),(R Z1899 u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1232 u96 96) u120 120),Z2200,Z3642⟩,⟨Z612,(R u60 (R u32 Z1412 32) 60),(R u128 (R u112 Z2480 112) 128),Z3866⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R u62 (R u56 Z2767 56) 62),Z3967⟩,⟨Z1025,(R u40 Z1962 40),Z3339,Z4111⟩⟩,⟨⟨(R Z403 u104 104),Z1265,(R u112 Z2254 112),Z3719⟩,⟨(R u69 Z646 69),Z1479,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1794 u67 67) u97 97),(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨(R u69 Z1069 69),(R (R u40 Z2033 40) u48 48),Z3491,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
