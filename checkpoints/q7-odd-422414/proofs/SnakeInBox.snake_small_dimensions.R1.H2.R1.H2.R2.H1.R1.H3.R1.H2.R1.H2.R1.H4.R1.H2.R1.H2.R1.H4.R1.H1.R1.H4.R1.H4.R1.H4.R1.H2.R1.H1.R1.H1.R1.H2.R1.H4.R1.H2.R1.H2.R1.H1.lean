import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133053792796736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 1728595) (lf 3162371)) (node (lf 25840603750407) (lf 102816619585683) (lf 123709622493337) (lf 3178821)) (node (lf 100615582834823) (lf 33539064422427) (lf 1941733) (lf 3506557)) (node (lf 1288047087694594062) (lf 1876169) (lf 1666395641519816786) (lf 14362001443))) (node (node (node (lf 4764852231) (lf 16643981379) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 6241820755) (lf 3277077)) (node (lf 79724123619464) (lf 12148170901) (lf 120960977617098) (lf 3490135)) (node (lf 101715094462613) (lf 68723570860077) (lf 1908841) (lf 126453501706256)) (node (lf 35736342700049) (lf 1646665) (lf 139104664576213) (lf 12482723886))) (node (node (node (lf 9740205152083657228297) (lf 126458467762266) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 3154468879) (lf 9003002018649834406036) (lf 3309861)) (node (lf 10403111059) (lf 101717107957911) (lf 139103053766869) (lf 3309923)) (node (lf 10671579283) (lf 139101174472877) (lf 15839543466) (lf 15369175064)) (node (lf 1384611) (lf 1663051) (lf 1990839) (lf 12214362166))) (node (node (node (lf 10403045515) (lf 16242221170) (lf 10403045515) (lf 10403045515)) (lf 132504104607913) (lf 53332287348809) (lf 3506487)) (node (lf 1237015) (lf 101717107974297) (lf 1585320401323098144) (lf 3506547)) (node (lf 8043618172539877081226) (lf 1597507) (lf 925743) (lf 15369224222)) (node (lf 819747502366670982) (lf 15906480331) (lf 136905641238745) (lf 119859250413626)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 32438747488267) (lf 102158438002440724053245970) (lf 3293443)) (node (lf 87420906365063) (lf 8929043885775664726162) (lf 136904298930329) (lf 3342661)) (node (lf 100615985488007) (lf 1414162721943142426) (lf 57731273482279) (lf 86871082516496)) (node (lf 87421510402190) (lf 1026937276964864194) (lf 16443662563) (lf 15033720928))) (node (node (node (lf 79187223900077411688054791) (lf 119861129461846) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218155) (lf 7852499029) (lf 3490073)) (node (lf 1204243) (lf 16443187381) (lf 1810525) (lf 3440987)) (node (lf 828746454143238280) (lf 106115557187765) (lf 132506789404873) (lf 138548129792016)) (node (lf 1335331) (lf 729161) (lf 139104664330421) (lf 14362001454))) (node (node (node (lf 92919001391241) (lf 138553095848026) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 12617969311018801217558) (lf 3309867)) (node (lf 14161240211) (lf 66524279136309) (lf 16980353243) (lf 3309929)) (node (lf 12550627475) (lf 1581121) (lf 1941613) (lf 136349643374616)) (node (lf 1482921) (lf 14698520779) (lf 1117025763931635894) (lf 123157516910646))) (node (node (node (lf 13624369291) (lf 16913309820) (lf 13624369291) (lf 13624369291)) (lf 1080961228892078224) (lf 66526963769429) (lf 3440955)) (node (lf 30238650327059) (lf 106115288703129) (lf 1843416) (lf 3375481)) (node (lf 12684845197) (lf 811075) (lf 7584194665) (lf 136350046027806)) (node (lf 3825541159) (lf 15906480269) (lf 68727329366077) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 12550774955) (lf 133605361361107) (lf 3482023)) (node (lf 10671480967) (lf 4094074931) (lf 1794139) (lf 3342663)) (node (lf 7896026202252887867526) (lf 103366643826842) (lf 6913024071) (lf 100065222246416)) (node (lf 10671538318) (lf 15503794375) (lf 1099011914909499570) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 14832804051) (lf 3440927)) (node (lf 1812127763) (lf 1499191) (lf 68725718605909) (lf 3375457)) (node (lf 972878684850667656) (lf 12685107381) (lf 136905372803241) (lf 100065759117336)) (node (lf 811043) (lf 7047028745) (lf 9298262528114529304756) (lf 1876014))) (node (node (node (lf 1812062219) (lf 133055940280416) (lf 1812062219) (lf 1812062219)) (lf 62125695688721) (lf 119311441748119) (lf 3457327)) (node (lf 10268876947) (lf 66524279136297) (lf 15101305037) (lf 3342701)) (node (lf 14698373275) (lf 1441187618913386528) (lf 16175177933) (lf 10603577374)) (node (lf 1876149) (lf 14698504331) (lf 1693419988130267192) (lf 131953610063926))) (node (node (node (lf 13758472331) (lf 138553901154406) (lf 13758472331) (lf 13758472331)) (lf 63225878470707) (lf 136903762043093) (lf 3277117)) (node (lf 47832447049751) (lf 136902151184553) (lf 16309346531) (lf 3506553)) (node (lf 103364428988556) (lf 1859779) (lf 925745) (lf 12214255651)) (node (lf 7046897705) (lf 1654926) (lf 1711436585662906428) (lf 12885450816)))) (node (node (node (node (lf 1006706695) (lf 16107044931) (lf 1006706695) (lf 1006706695)) (lf 3288703019) (lf 8043744303020015894674) (lf 3522823)) (node (lf 97316511015053) (lf 7852204085) (lf 1558295504352788506) (lf 3277139)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 15638257863) (lf 117657408552976)) (node (lf 53328528793625) (lf 15503909063) (lf 68727597867093) (lf 16644333688))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 3288719403) (lf 16443449557) (lf 3178789)) (node (lf 5570453523) (lf 1396146674501828646) (lf 123709890978005) (lf 3514795)) (node (lf 50029859659795) (lf 16980091067) (lf 15906660555) (lf 13087473688)) (node (lf 1859747) (lf 15638143177) (lf 2040023) (lf 16643981358))) (node (node (node (lf 5033385995) (lf 15436914790) (lf 5033385995) (lf 5033385995)) (lf 106114751766673) (lf 14430036119) (lf 3309875)) (node (lf 12147957909) (lf 66524816023593) (lf 9298167940976811344076) (lf 3482023)) (node (lf 120407194820747) (lf 106115490054320) (lf 139104396091597) (lf 13087522846)) (node (lf 30239724199943) (lf 761933) (lf 16712114361) (lf 105565599039546))) (node (node (node (lf 918828891648401546) (lf 136355683172466) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 123709622509721) (lf 3440961)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 893029) (lf 3375485)) (node (lf 990895282450497676) (lf 1646787) (lf 16175169712) (lf 12885426211)) (node (lf 12416589993) (lf 6510190609) (lf 139104597410012) (lf 123158187999296))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 63227757764691) (lf 3187075)) (node (lf 9961448974183116652550) (lf 133603213631667) (lf 136903762026649) (lf 3195205)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 2007269) (lf 3539325)) (node (lf 1288047087694561294) (lf 1745101) (lf 1666395641519816754) (lf 14362632278))) (node (node (node (lf 2617434119) (lf 16644595832) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 7852433491) (lf 3326229)) (node (lf 96766755192972) (lf 16443154611) (lf 120960977617050) (lf 3539287)) (node (lf 119307280507029) (lf 68723839311925) (lf 66528037642343) (lf 131951059927056)) (node (lf 53328528744465) (lf 598087) (lf 139104664576181) (lf 12885426222))) (node (node (node (lf 84122371432583) (lf 131956025983066) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 1761367) (lf 3326245)) (node (lf 12013723795) (lf 828762948696850582) (lf 14832853205) (lf 3342691)) (node (lf 10671579275) (lf 16980123837) (lf 129757540335786) (lf 126454038577176)) (node (lf 1417379) (lf 1486229663507824650) (lf 1892567) (lf 13087719478))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 66526963769431) (lf 3522871)) (node (lf 30238650343447) (lf 106115288719529) (lf 15101296856) (lf 3539315)) (node (lf 10403094669) (lf 581699) (lf 843823) (lf 126454441230366)) (node (lf 1035920284480454790) (lf 13758980237) (lf 136905641107641) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 14630469699) (lf 1204363) (lf 1204363)) (lf 10994466657705893576714) (lf 102158438020455122562727954) (lf 3326211)) (node (lf 9731956871) (lf 8929061901273685835922) (lf 136903761928345) (lf 3162439)) (node (lf 118208171532423) (lf 103916399583387) (lf 7047274567) (lf 9663963152)) (node (lf 87421510402190) (lf 1630279) (lf 16443662515) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 6241820693) (lf 3522841)) (node (lf 1543675923) (lf 12685058197) (lf 53332555817045) (lf 3490139)) (node (lf 972861642219094152) (lf 106115557187757) (lf 132506789404841) (lf 86871619387416)) (node (lf 319523) (lf 860233) (lf 9298276040563618513108) (lf 14630469678))) (node (node (node (lf 110511187435657) (lf 15369764960) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 1540279456911474710) (lf 3326251)) (node (lf 14161436819) (lf 35737953558569) (lf 139103322218709) (lf 3342697)) (node (lf 14698111123) (lf 35738222010417) (lf 68726792233005) (lf 138548666662936)) (node (lf 1876137) (lf 1794251) (lf 2039929) (lf 12214640694))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 8855301943827363070096) (lf 66526963769417) (lf 3473723)) (node (lf 47832446984211) (lf 136902151184565) (lf 15101296856) (lf 3408249)) (node (lf 14832328845) (lf 1630403) (lf 925805) (lf 138549069316126)) (node (lf 3825606697) (lf 1062970472097464460) (lf 68727329235005) (lf 133053390143546)))) (node (node (node (node (lf 1597587) (lf 1876163) (lf 1597587) (lf 1597587)) (lf 12550758539) (lf 133604958691475) (lf 3514795)) (node (lf 711647915559436422) (lf 3557187605) (lf 1558296054712647754) (lf 3162443)) (node (lf 7896026205551422750854) (lf 103366643761306) (lf 6913024039) (lf 102264245534736)) (node (lf 87421510402190) (lf 13490512007) (lf 2007157) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 16443416787) (lf 3473695)) (node (lf 5570224147) (lf 31339772796967) (lf 68725718605901) (lf 3408225)) (node (lf 972878684850651272) (lf 139100906021045) (lf 132506789159081) (lf 102264782405656)) (node (lf 1368227) (lf 14564270279) (lf 9298276040562678857908) (lf 15435874350))) (node (node (node (lf 2885804043) (lf 136354475212896) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 14430134471) (lf 3244337)) (node (lf 99516071190675) (lf 66524279136281) (lf 16980386013) (lf 3211631)) (node (lf 102815008776339) (lf 1441187618644951072) (lf 16175177901) (lf 100066161770526)) (node (lf 1026919682631073954) (lf 630859) (lf 1693419988130136120) (lf 133053121708086))) (node (node (node (lf 11611021453) (lf 133057014022256) (lf 11611021453) (lf 11611021453)) (lf 63225610002451) (lf 119311441764505) (lf 3350935)) (node (lf 47832446984199) (lf 136902151184537) (lf 8929260084949279064226) (lf 3539321)) (node (lf 120956615032972) (lf 630857) (lf 132507057856689) (lf 12215148598)) (node (lf 11879653543) (lf 1622158) (lf 1711436585126035516) (lf 13087801408)))) (node (node (node (node (lf 2617319431) (lf 16107724912) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 8929188018558074372242) (lf 3293449)) (node (lf 97316511015049) (lf 7852236853) (lf 121510733439179) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 35738222026805) (lf 15504007367) (lf 119856431841296)) (node (lf 35736342749201) (lf 14430036103) (lf 68727597867061) (lf 16912449571))) (node (node (node (lf 7305658333200028598407) (lf 123159932829786) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 16443482325) (lf 3195173)) (node (lf 10134659219) (lf 1396146674501828630) (lf 123709890977997) (lf 3539297)) (node (lf 32437673615371) (lf 12953559221) (lf 15906660523) (lf 117657945423896)) (node (lf 368681) (lf 14564270217) (lf 2039991) (lf 16912449582))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 132504104607917) (lf 972895731106496662) (lf 3359031)) (node (lf 14295441557) (lf 66524816023577) (lf 1843297) (lf 3359091)) (node (lf 120409073901723) (lf 12953551032) (lf 139104396091565) (lf 117658348077086)) (node (lf 56628540203047) (lf 893005) (lf 16712016089) (lf 12482797626))) (node (node (node (lf 1171471) (lf 138554706460786) (lf 1171471) (lf 1171471)) (lf 102816485367955) (lf 136903762043081) (lf 3506497)) (node (lf 87421443301511) (lf 1531963) (lf 958565) (lf 3391869)) (node (lf 120958896734348) (lf 1679555) (lf 16175136944) (lf 12886237248)) (node (lf 11879653513) (lf 7584096329) (lf 139104597409980) (lf 15369502784))))) (node (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 63228026216531) (lf 3227907)) (node (lf 87420906365067) (lf 133603213598867) (lf 136904298930377) (lf 3260741)) (node (lf 100615985488019) (lf 1414163272303001626) (lf 1892455) (lf 3383707)) (node (lf 1288046537603203086) (lf 1876173) (lf 1666395641519685682) (lf 14630469667))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 5704933397) (lf 3375385)) (node (lf 96766755192968) (lf 12685090997) (lf 120960977551514) (lf 3359067)) (node (lf 101715094462601) (lf 68723839311917) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 53330676293657) (lf 5973286983) (lf 134706483601589) (lf 548910))) (node (node (node (lf 92919001325703) (lf 133055537627226) (lf 92919001325703) (lf 92919001325703)) (lf 11142049619144025096206) (lf 48934106587159) (lf 3309863)) (node (lf 14161207443) (lf 1515577) (lf 139103053766861) (lf 3178857)) (node (lf 12550660251) (lf 16980091061) (lf 15839346858) (lf 131951596797976)) (node (lf 1482915) (lf 14698520779) (lf 1892535) (lf 117659958689846))) (node (node (node (lf 13624270987) (lf 16644874360) (lf 13624270987) (lf 13624270987)) (lf 132504104607889) (lf 53332287348761) (lf 3359035)) (node (lf 47830836387863) (lf 106115288719513) (lf 15101296856) (lf 3309941)) (node (lf 12684845205) (lf 614467) (lf 201218144911406) (lf 131951999451166)) (node (lf 1384489) (lf 15906611405) (lf 1121530463204868280) (lf 15369453626)))) (node (node (node (node (lf 1335435) (lf 14631329882) (lf 1335435) (lf 1335435)) (lf 10994520700901422022666) (lf 120410953392339) (lf 3350935)) (node (lf 10671497359) (lf 1482805) (lf 9150593986187843240136) (lf 3211591)) (node (lf 118209782210711) (lf 846779546229620890) (lf 7047274535) (lf 10939924496)) (node (lf 10671571094) (lf 12027736542807803314182) (lf 16309313747) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 7852433429) (lf 3359007)) (node (lf 1812111379) (lf 16443220149) (lf 53332555817037) (lf 3539291)) (node (lf 972878684850667668) (lf 12953559227) (lf 128108608430249) (lf 10939990040)) (node (lf 352291) (lf 598025) (lf 9298276040563618513076) (lf 15033172014))) (node (node (node (lf 900812294115631238) (lf 126458870415456) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 1540279456911376406) (lf 3359023)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 15101305045) (lf 3244397)) (node (lf 12550627467) (lf 1441187618913452080) (lf 13429734148748914294828) (lf 10603487262)) (node (lf 1482925) (lf 14698504331) (lf 66528305946681) (lf 15369420854))) (node (node (node (lf 7453250302387237781643) (lf 133056342933606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 66526963769369) (lf 3506491)) (node (lf 30238650327047) (lf 136901614280857) (lf 1859683) (lf 3424633)) (node (lf 12684796045) (lf 1663171) (lf 7584194609) (lf 376867)) (node (lf 7046832169) (lf 1654982) (lf 1711436585663037532) (lf 136351925076026)))) (node (node (node (node (lf 873787397950750854) (lf 15435874371) (lf 873787397950750854) (lf 873787397950750854)) (lf 837764100167843978) (lf 133605361377491) (lf 3547567)) (node (lf 1187857) (lf 7852171315) (lf 1558296054712647706) (lf 3342667)) (node (lf 1253401) (lf 846779546229620890) (lf 15638257891) (lf 105562780467216)) (node (lf 18144022437905) (lf 118210990497927) (lf 68727597867123) (lf 16241680498))) (node (node (node (lf 13355835527) (lf 133055269191766) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 14295916693) (lf 3490079)) (node (lf 3422773267) (lf 31339772698647) (lf 68725987057749) (lf 3440993)) (node (lf 1269787) (lf 12685107373) (lf 9150666052579048063144) (lf 105563317338136)) (node (lf 1400995) (lf 15638012103) (lf 2040051) (lf 16107044910))) (node (node (node (lf 5033287691) (lf 138553498501216) (lf 5033287691) (lf 5033287691)) (lf 62126769446929) (lf 118211661586583) (lf 3162419)) (node (lf 117108257235091) (lf 66524816023605) (lf 16980353237) (lf 3285391)) (node (lf 120407194820755) (lf 106115557171377) (lf 16980484301) (lf 102265185058846)) (node (lf 1368103) (lf 6241755211) (lf 1693419987324829752) (lf 136351656640566))) (node (node (node (lf 13758505101) (lf 136355548954736) (lf 13758505101) (lf 13758505101)) (lf 92487031301390908245950482) (lf 123709622509769) (lf 3375425)) (node (lf 87421443301523) (lf 136901614182553) (lf 827491) (lf 3187075)) (node (lf 120958896783508) (lf 696393) (lf 16175169768) (lf 12482723875)) (node (lf 12416524455) (lf 13557612686) (lf 139104664527069) (lf 117660629778496)))) (node (node (node (node (lf 4764803079) (lf 16241279043) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 8929206032956583854226) (lf 3244303)) (node (lf 97316510998665) (lf 12416622771) (lf 121510733439131) (lf 3408215)) (node (lf 84628054252200188107194376) (lf 68723839311931) (lf 127008828350631) (lf 123154966773776)) (node (lf 53328528793617) (lf 15503777927) (lf 112434676543674628493180980) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 14630559834) (lf 22541666230281) (lf 22541666230281)) (lf 3288719375) (lf 14832803989) (lf 3227941)) (node (lf 10403094675) (lf 1396146674501730326) (lf 139103322218715) (lf 3162467)) (node (lf 50029859659787) (lf 139101174472885) (lf 15906463915) (lf 119856968712216)) (node (lf 434217) (lf 15638012041) (lf 1990887) (lf 102266795671606))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 132503030833297) (lf 1777753) (lf 3408183)) (node (lf 117110136316053) (lf 66524279021593) (lf 6510321753) (lf 3391859)) (node (lf 120409073868947) (lf 12953551024) (lf 9298240007367613317292) (lf 119857371365406)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 16712016057) (lf 13087752250))) (node (node (node (lf 25840603766799) (lf 138555109113976) (lf 25840603766799) (lf 25840603766799)) (lf 133603213615283) (lf 119311441666201) (lf 3522881)) (node (lf 100615985504407) (lf 33539064487979) (lf 1876195) (lf 3416479)) (node (lf 1302559) (lf 1679561) (lf 1990771) (lf 1597475)) (node (lf 15637815465) (lf 6510157841) (lf 139104597278908) (lf 126456722931776))))) (node (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 102157552558725185994768402) (lf 3260675)) (node (lf 9731956875) (lf 6863008549520194945170) (lf 123709622395033) (lf 3293509)) (node (lf 118208171532435) (lf 1414163272302936090) (lf 7047274595) (lf 83572547584016)) (node (lf 87421577519247) (lf 1876181) (lf 1666395090623021106) (lf 14631067738))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 6241853525) (lf 3424537)) (node (lf 96766755176584) (lf 12416622741) (lf 120410617757850) (lf 3391835)) (node (lf 101715094446217) (lf 11658900734477227950124) (lf 136905372803303) (lf 136349106503696)) (node (lf 53330676293649) (lf 7047028807) (lf 139104933028021) (lf 1597486))) (node (node (node (lf 110511187370119) (lf 136354072559706) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 1540279456911474758) (lf 3244331)) (node (lf 12013756563) (lf 35737953558581) (lf 14832853197) (lf 3211625)) (node (lf 14698143899) (lf 16980091053) (lf 15168258218) (lf 133051108442136)) (node (lf 1417385) (lf 1679563) (lf 1761463) (lf 119858981978166))) (node (node (node (lf 11476885643) (lf 16912449637) (lf 11476885643) (lf 11476885643)) (lf 864788446778294416) (lf 66526426882073) (lf 3391803)) (node (lf 47832447000599) (lf 101717107875993) (lf 1843420) (lf 3252619)) (node (lf 14832328853) (lf 680003) (lf 1974385) (lf 133051511095326)) (node (lf 3288670247) (lf 14832738445) (lf 2072701) (lf 126456320278586)))) (node (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (lf 102815948431499) (lf 118211795902611) (lf 3449251)) (node (lf 10671480971) (lf 3825639475) (lf 9150562459341049888920) (lf 3260743)) (node (lf 7895918115861830975622) (lf 103366643826858) (lf 57731273252903) (lf 9664053264)) (node (lf 10671571086) (lf 14430052551) (lf 16309313715) (lf 16107044899))) (node (node (node (lf 13355786375) (lf 15369683030) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 14564368595) (lf 3408159)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 68725987057755) (lf 3318163)) (node (lf 7969822186296669536392) (lf 139101174472891) (lf 136905372803273) (lf 10200924184)) (node (lf 417827) (lf 7047159881) (lf 9150688575524852891828) (lf 827438))) (node (node (node (lf 900812294652502150) (lf 131956428636256) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446959) (lf 1540278906820018198) (lf 3440943)) (node (lf 1243039680132456466) (lf 66524816023607) (lf 139103322218701) (lf 3309933)) (node (lf 14698111115) (lf 1441187618913452064) (lf 16980517101) (lf 10940039198)) (node (lf 1876141) (lf 1663115) (lf 1693419988130267224) (lf 126456051843126))) (node (node (node (lf 9731940491) (lf 136354877866086) (lf 9731940491) (lf 9731940491)) (lf 63225610018867) (lf 123709622509781) (lf 3522875)) (node (lf 47830836371463) (lf 106115288604825) (lf 13060754226330580041762) (lf 3449251)) (node (lf 14832279693) (lf 1728707) (lf 925801) (lf 1335342)) (node (lf 3825541129) (lf 13557612686) (lf 1711436585663037500) (lf 138550948364346)))) (node (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 133605361344659) (lf 3383707)) (node (lf 79724190736521) (lf 4094107701) (lf 1558296054712582170) (lf 3162451)) (node (lf 48932092911641) (lf 102816283967642) (lf 128108608643271) (lf 13087408144)) (node (lf 35736342749209) (lf 127007083520135) (lf 66528306159701) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 14832836821) (lf 3522847)) (node (lf 5570256915) (lf 30239992635415) (lf 68725987057741) (lf 3490145)) (node (lf 32437673615379) (lf 139100906021037) (lf 9150634525732254580904) (lf 10201096216)) (node (lf 1466531) (lf 13490512009) (lf 2040039) (lf 16241279022))) (node (node (node (lf 2885902347) (lf 15435874405) (lf 2885902347) (lf 2885902347)) (lf 91882494582086001678942224) (lf 14430134423) (lf 3277107)) (node (lf 12147925139) (lf 35737953443865) (lf 16980353229) (lf 3342703)) (node (lf 102815008776331) (lf 106115490054320) (lf 16980484269) (lf 105563719991326)) (node (lf 30239724216359) (lf 7315497035) (lf 16712114409) (lf 138550679928886))) (node (node (node (lf 13758734477) (lf 138554572243056) (lf 13758734477) (lf 13758734477)) (lf 92487031319405306755432466) (lf 136904298930391) (lf 3408193)) (node (lf 100615582834835) (lf 9150449853405433594024) (lf 860261) (lf 3219847)) (node (lf 120958896783500) (lf 11953940565911115726914) (lf 132506990739632) (lf 12483584058)) (node (lf 15637749927) (lf 7584096333) (lf 139104127525053) (lf 119859653066816)))) (node (node (node (node (lf 2617368583) (lf 16241942642) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 8929206034056095482002) (lf 3178773)) (node (lf 792713258540826760) (lf 12685058227) (lf 120410684874907) (lf 3424599)) (node (lf 84122774184073) (lf 68723570860085) (lf 1044962122311188646) (lf 15369109520)) (node (lf 53330676293663) (lf 8486466154191170060422) (lf 112434676557187076642734132) (lf 12214255662))) (node (node (node (lf 40133852274697) (lf 15369715802) (lf 40133852274697) (lf 40133852274697)) (lf 3154468903) (lf 16443416725) (lf 3260709)) (node (lf 12013707411) (lf 1396146124410372118) (lf 15101305051) (lf 3195235)) (node (lf 50031738740763) (lf 12953559213) (lf 15839543498) (lf 123155503644696)) (node (lf 10773348927599370633250) (lf 1044953874296258696) (lf 1990871) (lf 105565330604086))) (node (node (node (lf 10403029131) (lf 16241279077) (lf 10403029131) (lf 10403029131)) (lf 106114751733905) (lf 53332287348821) (lf 3424567)) (node (lf 954862087250813074) (lf 106115288719541) (lf 6510321697) (lf 3424627)) (node (lf 120409073868939) (lf 12953518256) (lf 925799) (lf 123155906297886)) (node (lf 100616656707719) (lf 14832738507) (lf 16711884985) (lf 117660227125306))) (node (node (lf 25840603750411) (lf 133602810945683) (lf 136904298930389) (lf 3547567)) (node (lf 118208171548823) (lf 33539064487963) (lf 1908965) (lf 3441021)) (node (lf 1288047087694594070) (lf 1745097) (lf 64329148424243) (lf 1597603)) (node (lf 15637881001) (lf 7584096273) (lf 139104060407996) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x94612882550f45 0x944387824f0e29 0x21ac2b087b284a3 0x157c2b187b490ff) (w 0x1c14316487f90fe 0x5fc441c6751103 0x193e377864e910b 0x1d0a443c06307e1)) (q (w 0x1c1433a488988da 0x223644183509117 0x24a447c13f02fd 0x185433e489180c6) (w 0x2132449c3530cfb 0x19ea444c86f1112 0x225631a83530c26 0x19e444bc6ef0dd9))) (q (q (w 0x226e1a985d11133 0xe2244ec13f0fc5 0x1c14326489f88fa 0x60c44086e88c9b) (w 0x228e37786b49143 0x148c2e748a58dda 0x210409f87e68a47 0x22a644086b0914f)) (q (w 0x174a455c7050dd1 0x1ac2456c60f0dda 0x1c1433248af8e0a 0x174c44c83528ccb) (w 0x22ae455865a9163 0x14fa459c3cb0941 0xfb245ac36d06e2 0xe641f648b78716)))) (q (q (q (w 0x22ee30986f09173 0xfc245ec06107e1 0x185431b48bf878e 0x230604583f28c6f) (w 0x63a461c1350625 0x1b6431948c58282 0x3c444746d98ca2 0xfca464c19f118f)) (q (w 0x54c18848cb8716 0x233e04683f2919b 0x642468c07b1195 0x4fc0c048d381f6) (w 0x67c0cd871c91ab 0x6dc142801491af 0x195637a8654850b 0x9d60df82750c72))) (q (q (w 0xd3246cc2cf0571 0x38c0c148db863a 0xa7414348dd8332 0x89c11485fa91bf) (w 0x238e332867491c3 0x18c40c148e58606 0x1fe425e880491cf 0x153c2ba48e98fee)) (q (w 0x23b625e84e691d7 0x60a477c54f0a7d 0x1fba478c3511106 0x74a479c805065a) (w 0x121c27448f585d2 0xd0c19c87d891ef 0x1bf435948f391e6 0x3fc0c848f98df6))))) (q (q (q (q (w 0x23f607f818c91f7 0x5247fc7510f52 0x1be2480c8090f06 0xb9c09449038c2e) (w 0x241e35c86b6920b 0x9841af49098cf6 0x2436307865e9217 0x1bf433b490f857a)) (q (w 0x1c1435249118df6 0x199a48ac6b11227 0x245e31786678dfa 0x1e1e40687870029) (w 0x24663ce88270029 0x1dee3f9877b0029 0x1e263c488110029 0x1dde3ee87770029))) (q (q (w 0x139a48dc1410286 0x121c2408389099e 0x132c1c4491d89d2 0x8bc1ae491f899e) (w 0x23d2490c3410bfe 0x11cc44f48f585de 0x1846308865088e7 0x1282328c08f0f11)) (q (w 0x196a44fc36d06de 0x22ec2e949238e0a 0x249644c85d29177 0xaf4493c9230ce9) (w 0x24ae30986609253 0x1a7a496c635057a 0x24c6318892f8dde 0x1c1434d4933889a)))) (q (q (q (w 0x18c249bc6e9126b 0x24ac15f4939921a 0x304089493b8c6a 0x1f0c3b98014927b) (w 0xb9407e81288ee7 0x22ee45d86a0927f 0x1fd43e282cf106d 0x131626283889283)) (q (w 0x1f243e284630fa9 0x251637e86fa9287 0x1a6a309c6130c69 0xb3c42946359116) (w 0x63a34dc7c90ff2 0x1e7447a488b811e 0x251e195832f10d2 0x1e0e417878303a5))) (q (q (w 0xc3a4a4c68106ed 0x17ea4a5c1b5036e 0x23d44a6c5010a06 0x1e740e9494b9296) (w 0xbbc4a5879d90d2 0x158443b494f85d2 0x15842b1852492a3 0x6fc306864292a7)) (q (w 0x190e07a818c8c1b 0x24241a8495582a6 0x2566333865c92af 0x6324adc4f10a81) (w 0x1bf4353495d82aa 0x12544b0c69d12bf 0x25961cc83f292c7 0x12524b3c38f07e5)))))) (q (q (q (q (q (w 0x247c2734969880a 0x20cc293883092d7 0x197c37788e692db 0x193e327865e91cf) (w 0x197e1a0825b06b9 0xfcc1f680650125 0x25c61b5839e92df 0xfb41b683df0711)) (q (w 0x24cc0c1497389ce 0x206a4bac7510f52 0x6324bbc8170abe 0xd6c07e893f02ca) (w 0x1014420497985ca 0x60a4bec86d12f7 0x1e9c00a497f912a 0x6cc0f149818ede))) (q (q (w 0x260e1dc857a83c7 0x26163d484630f71 0x261e11382330a89 0x15ea4c4c39d07e5) (w 0x9341a9498b8a42 0x1b7e37786de931b 0x1c1436d498f8cd2 0x15ea4c9c6751323)) (q (w 0x73417b499583fe 0xdb41f64997838e 0x24441a7499986d6 0x19724cec5f11337) (w 0x129a4cfc6dd0dfa 0x1b6a229c3ed08a6 0x7fc1df46db9206 0x26861ff88329207)))) (q (q (q (w 0x1bb42f8860f0dfd 0x42c08380148c1f 0x170c2df886c8ddb 0x20c42de88349347) (w 0xe41f949a39346 0xa741528310934b 0x26a64a286ea934f 0x1802327c64f0571)) (q (w 0x431c89ab8dea 0x14842e849ad837e 0x165e2cb85d2935f 0x1da24d8c46d0ba5) (w 0x1bf436e49b38b2a 0x26d612385788dbb 0x16544dbc5b7106d 0x26e64d188391062))) (q (q (w 0x20da4ddc5490ae9 0x20c24dec86f0b86 0x26f44dfc5b70b72 0x26ce4d9876a937b) (w 0x20d24e0c5310af5 0x20da4e1c5b50b72 0x270e4e188790b7e 0x180630186010001)) (q (w 0x1612301c3cd07e1 0xb3c3a449c58b2a 0x238c18349c7859a 0x1e7c16787a29393) (w 0x185630a866e9397 0x17c2337c5490be5 0xb4c4d849cd8b2a 0x6e427e84f29363))))) (q (q (q (q (w 0x274633286f8939f 0x151a4e9c0910321 0xfd24eac06700d2 0xf2c1f849d78796) (w 0x114e1e5845293b3 0x15024edc2cf06a5 0x164c2c149dd8a9e 0x164c18c85fc93bf)) (q (w 0x278e2a785f893c3 0x161a4f2c2cf0ead 0x18c0c749e784e2 0x16d427949e980ce) (w 0x171427949eb8b6e 0x130426249ed8b82 0x27be1c783ec898b 0xd3c4f8c9270575))) (q (q (w 0x11cc07c845a93e7 0x256418149f58026 0x17fc15685f892b3 0x27e6138830493ef) (w 0x17f42c8829f050d 0x97c04f49fb8b82 0x27fe294857493fb 0x17fa500c3ff10e5)) (q (w 0xdbc2534a038876 0x1bd434b4a0586da 0x174a503c6810d2f 0x2444c04a098b26) (w 0x1843d581551417 0x234a506c191031a 0x148428f48d38122 0x284619785fc941f)))) (q (q (q (w 0x284e3da824d0e45 0x944509424f849e 0x285616988029427 0xe2250bc415094d) (w 0x10dc1c44a198976 0x15e40fe85369437 0x11d41c44a1d8aea 0x12141c44a1f88de)) (q (w 0x12e625c8a189443 0x165450cc4670ba5 0x1ce439680149447 0xd7c152835c8e5b) (w 0x7240e68269144b 0x185c37c85f284d3 0x44d586808c2f 0x70400a49ab86ee))) (q (q (w 0xd6c0fc82f88383 0x2140c74a2786ba 0xe0c24784e89453 0xa0c18b4a2b86fa) (w 0xd7c115835a8507 0x28be18c85fe945b 0x1382518c4390bf1 0x23c0c8495792ae)) (q (w 0x28d61e583ec9467 0x272c15d892706a5 0x28de3cf87a30f72 0x28e63cf807d0e21) (w 0x5fa51dc5fd0f75 0x14744e74a3d81ca 0x28fe37e862e8a3b 0xb7601e82dd0235))))))) (q (q (q (q (q (q (w 0x13ce2df85c309e5 0xaea520c917060d 0x24941a748e791ce 0x124c30b86a4924b) (w 0x290e13085768c2f 0x1a9a522c5270af5 0x125c44786a7947e 0x1a4c1e14a3f827e)) (q (w 0x1a4e1bb86810dea 0x291e24384810711 0x1754524c2471315 0x2882525c2db06a6) (w 0x12bc24b447f88fe 0xfcc019896e9443 0x293e03488bc949b 0x125448ac91509c1))) (q (q (w 0x160435c86e094a3 0x19cc34a4a538d56 0x295600083c30c16 0x62252bc147031d) (w 0x24ac3504189810a 0xc4a52cc2bb1257 0x24e415d4a5b8632 0x1eea52fc17f14bb)) (q (w 0x228c2704a618a9e 0x24c40c148a38d3e 0x5fa532c44b14c7 0x1d42499c0f11266) (w 0xa0a533c1990286 0x7cc0f14a698426 0x29b61a1835a94d7 0x21fa537c1990e5d)))) (q (q (q (w 0x13842578a6194c2 0x223c31687050d62 0x1eea316c7510f42 0x28ec538c4af0672) (w 0xd6a51dc4a9095e 0x1a241bb4a73865a 0x1d440cc862c8d13 0x29d627187ac8c5b)) (q (w 0x29de2e8850d0579 0xaec27088af0cb5 0x29e648885f2915f 0x1e8c4e5819f115d) (w 0x21c1f848af8f3e 0x29f616985d494f7 0x1e9c2df839f07d9 0x2a0635c86a094ff))) (q (q (w 0x74a541c8f506bd 0x154c2bd813303f6 0x1ed416285210e5e 0x148c2e985cf1362) (w 0x17b437d86fd0dd6 0x15243d8876f095e 0x10fc21c85a50b26 0x1ecc53a85a10f76)) (q (w 0x16d43dc85c10f3e 0x10fe21d84390f56 0x10ec21f898514e9 0x10fe2da85bf0872) (w 0x3c445788f51215 0x154c0e9818d0ea2 0x31c13f80c310fe 0x1e9c3d8876f002a))))) (q (q (q (q (w 0x9fe257826d0f3e 0x1cbc073818d0c59 0xa1413f80c70186 0x1e9c3b783cf002a) (w 0x1ee43d485c10f3e 0x16442df87ab0b6a 0x29843d68539087e 0x19fc331427f94fe)) (q (w 0x169621b84e68a47 0x2fc2d284cd0881 0x1e9c3b783cf002a 0x14e421f827f0b22) (w 0x13a43d6427f94fe 0x16fc13f845d130a 0x9fe53f83cb0b6a 0x11061f8803507d9))) (q (q (w 0x10fe21d88b3087d 0x1eea266c44104fd 0x12a42578a3b13f6 0xc6446145a58ede) (w 0x1c0435285f31442 0x1adc35886b90e0a 0x198e0ff835e8c5b 0x1cba352c2610af6)) (q (w 0x69435bc75111a6 0x138435287a3033e 0x1dbc13e81d30c5a 0x16d44c287ab0f62) (w 0x143446c462d8b7e 0x1bf4375865d0baa 0x272c18e85f30df6 0x237c14f835b0f46)))) (q (q (q (w 0x1eec31687a1050e 0x169443f854f0aa6 0x14e429e859104da 0x1eb44c284cd0782) (w 0x143d985490ede 0x16d43dc85c10f3e 0x16fc3d5827f087e 0x1754285844c8b4b)) (q (w 0x1c1435c86e90d42 0x272c15d865b0cc2 0x18b63cf80f10d4a 0x196e1f980390321) (w 0x18b4350c7511416 0x1ec43b7827d03a6 0x1ea42e080050006 0x9b42da87b90b7e))) (q (q (w 0x272c4f888da8c5b 0x1e7c078835b0f46 0x14dc2bd82470d42 0xa1c46f81c9053e) (w 0x154c3dd862d0f42 0x1ec43b7887f0a9e 0x170400280030f66 0x16fc2da87b90f52)) (q (w 0x1174274400584da 0x14e42c88005050f 0x9fc21f85a5099a 0x9fe18787a0800b) (w 0xd6221fc45d09c5 0xf2c26645a584c2 0x1d42002c5bd000a 0xe7a266c70f011a)))))) (q (q (q (q (q (w 0x21fa316c3ed0882 0x1e9c00283890aa2 0x9fa002c5bd0f62 0x5fa13fc319063a) (w 0x1bd434046a181e2 0x1b92340c3770d7a 0xddc2ce86870d5e 0x1cbc1328a828b3b)) (q (w 0x6740cc87a30e1e 0x1bee3d8876f033e 0x1ad437ec92f0895 0x1c1615683108e03) (w 0xfd2457c5bd10fd 0x541e7854700c6 0xf04316439f873e 0x1a7c37786a90926))) (q (q (w 0x39c07886b68d3f 0x1dbc1cf869f0896 0x12bc3d4879f0f4e 0x10c43d58a75130a) (w 0xe242098411085e 0x22bc2a785510f76 0x17042df85b50b1a 0x1ec400284010b7a)) (q (w 0x221c2a240058f4e 0x10465378750873f 0x1dbc00a86ed01f2 0xf1c31644138f4e) (w 0x128235bc3890d3f 0x125a461c3c90976 0x1a1c1bb48df827e 0x67c0d384cc8d0f)))) (q (q (q (w 0x5040448014899b 0x1c3c0a186ed0322 0x67c0d388ff0ea2 0x1bb622187a70ede) (w 0xdda3b7c2250af1 0xd443d148f5940e 0x1e8c132870e93e3 0x1aaa4fdc19f033a)) (q (w 0x57c25346ab8d72 0x1dbe3b78544940f 0x21fa51dc0f10575 0xf3c1cf4a61943a) (w 0x29be44c834e873f 0x132e2d084cb0bf1 0x15e2530c7b114c1 0x10dc2744a7593f6))) (q (q (w 0x2982541c4e714ff 0xc42002c5b5000a 0x2a160a28a61865a 0x12543c3c70711) (w 0x14842e740058b7a 0x2a2e4e885f09513 0x273a546c5270ae9 0xdac28e49cf86e2)) (q (w 0x7860d981e08a3b 0x10622d5c5030b55 0x140c2d7441986de 0x16c628185b08b5f) (w 0x1072144c1b70511 0x6d410a441d86de 0x106e1b7841a842b 0xa2a20fc36f083d))))) (q (q (q (q (w 0x140c2d6428b836e 0x16ce28185b28b5b 0x157229ac4ff0a69 0x13fc29b455d8a02) (w 0x284e1a48a128a6f 0x27aa505c08f1415 0x6e44f649eb8372 0x13ce0dc84f293db)) (q (w 0x1492105c1ad0415 0xd941e1452589ee 0x8360d6820c8787 0x9da2cfc4fb0b3d) (w 0x13e42a64277835e 0x102e1b3840a8a9b 0x1022203c367080d 0x6ac0ee440986ce))) (q (q (w 0x7761b1838c8357 0x254a1c6c1b109dd 0x251c4a744ef89ee 0x180e0478602928f) (w 0x295213ac1af04e9 0x1824000494f86ca 0x182e30580008c13 0x2302c6050001)) (q (w 0x186401440018c0e 0x181e31c81be8053 0x6fa30cc63b037d 0x18fc0df46398c7a) (w 0x6fe32081be8c77 0xdda31ec68306ed 0x1b4c2b243778d0a 0x159636b85648c7f)))) (q (q (q (w 0x18a2313c6ef0c4d 0x19fc31546298d72 0xa633f80288c57 0x1a2a320c6f50d79) (w 0x1bdc35f467f8dea 0x186637b86188d07 0x181231ec6f70c79 0x1b9c31c46058dce)) (q (w 0x1a1636a868e8c73 0x18ea000c6d50001 0x1b541bb463b8daa 0x186e357861a86ef) (w 0x1a1a304c6af0c11 0x19cc31146878d5e 0x192e339864a8c47 0x52305c6730c15))) (q (q (w 0x71400a41b38366 0x6e60dc8014838b 0x520d4c1a90029 0x6dc00a41b5836a) (w 0x70e0e18014836f 0x52339c74f0029 0x1e5400a468b8f1a 0x1abe3c880148d1f)) (q (w 0x5235cc7990029 0x1c0e940158e1a 0x3600681d2800f 0x74a008c01103a5) (w 0xda41c641d38efe 0xdc44f5438d89ea 0x1afe1b889ec8d7b 0x6e2279c37109e5)))))))) (q (q (q (q (q (q (q (w 0x1df40d441b986e2 0x74e40981d28353 0x1a2a339c7590ce5 0x207c347468b902e) (w 0x1abe40d86ae8d1f 0x5235cc8230d71 0xcbc4a540158e2e 0x3400381b68da7)) (q (w 0x1b5e26884e68dab 0x1962373c6a70301 0x24dc22546598c12 0xf1431646ef8ba6) (w 0x1bd62ac8a1c878b 0x183237bc1810ea1 0x1740b9470d864a 0xd723a7c143031e))) (q (q (w 0xaac06f477d867e 0x6340b981770176 0x1e3630586c28eff 0x1e461a988990ba9) (w 0x15e42ba82470a42 0x4400389808f2b 0xba412d8799801a 0x1ec41ad835d05de)) (q (w 0x18c423386fc9027 0x252e19785fe8dfb 0xe224a9c5490bd9 0x1e9c3d889eb94fe) (w 0x1bbe07386ee93db 0x21fa52ac2c506b5 0xbc43cc4a7f8b6e 0x1252547c7b105d6)))) (q (q (q (w 0x251c1ad4a918d4e 0xc740a287a0928f 0x10ce21985fc9527 0x157254ac3390bf9) (w 0x14fc2a3855d8452 0x1bf607286fc952f 0x112a54cc5c310fd 0x27b42734a9b81ce)) (q (w 0x1bbe16986ee93db 0x174a54ec5c50f3d 0x39c54e460f8c1e 0x1b2254ec44b10fe) (w 0x6545324a9f8d0e 0x112a550c46701ca 0x27842e94aa381ca 0x24d433e86e9069e))) (q (q (w 0x1a1c3674aa58d46 0x1b1c2924aa78a9a 0x1e341c646198c32 0x1e3628885808d8f) (w 0x2240c84aa9888e 0x293c22089809557 0x15fc2e9449f893e 0x10bc4594aad8576)) (q (w 0x27d40818980955f 0x198e0fe866293eb 0x2ac60ac81551301 0x2ace12d832b06b9) (w 0x1a8254bc3cb152d 0xab42ff4ab5826a 0xab615685ae956f 0xd6a529ca530925))))) (q (q (q (q (w 0x2aee1968ab985ca 0xab62fc82ad0bfd 0x1e6255ec3df0a7d 0x29c42ff47998f62) (w 0x135c1c44a718952 0x2b062ff8abf89aa 0xab4518c4371461 0x2b160d2834e9587)) (q (w 0x1e8a563c6ed0e5d 0x1532376c6ed1026 0x2b262f685f10446 0x2872366c6cd0a99) (w 0x14844dd4acb8b86 0x1d424ddc5cf0bda 0x9941ae4acd8df6 0x2b1a568c343159f))) (q (q (w 0xe342c14ac7834a 0x2b561da857495a7 0x14fa56bc2650af5 0x2cc2054ad989e2) (w 0x1e62059c447089a 0x3144c04adb8676 0x12940c680650112 0x1e6256ec18f0946)) (q (w 0x101a56fc33d04be 0x101e2c185810172 0xd7a570c33b0019 0x40c2084ae384ca) (w 0x204a208c4130216 0xd7c130825b15b6 0x104e16285c71396 0x17c4572c8f909c1)))) (q (q (q (w 0xd3c48484e095cf 0x1a1c3678ac895d3 0x101e47a84068d9f 0x17fc18582270429) (w 0x27d422d48f58946 0x1e9c47a84c515aa 0x126c15648f58f62 0xf241e888f5081a)) (q (w 0x170c4e7853f0a82 0x3d44c0440d8a9e 0x6ae32281aa91eb 0xa22322c70109c1) (w 0x27d61898701853e 0xee44754ac9862e 0x40c07c898095d7 0x1294064841a81f3))) (q (q (w 0x12ec1e488c315db 0x254c2ba43c98706 0x251444b89ba9187 0x2bbe1c685809377) (w 0xe22578caeb09d1 0x1572261c4c70986 0x131e29f854707ca 0x157631c86470415)) (q (w 0x1cbc04281a30e1d 0x63447f818f0822 0x2a32323c7a90ea2 0x51c56e48ff8a9e) (w 0x2b7647c85f2951b 0x15d2579c5390ae9 0x154429f4af58aa2 0x11ec238838895ef)))))) (q (q (q (q (q (w 0x122c241838888e3 0xbce179835e88f7 0xd3a576caed0941 0xc741a84af9863a) (w 0xc4c063828895f7 0x7e42bd4afd861e 0x2bfe2ba85530f32 0x2c062ab83470bfd)) (q (w 0x99a581c0490261 0xe0c4f64b05844a 0xf0424c4b0786fe 0xd141a387989613) (w 0x2c3618e89569617 0x2b6a587c4a91601 0x1be44614adb867e 0x156c2fd48c3895e))) (q (q (w 0x2c4e1e088b69623 0x124a58ac08d031d 0x24d448984471626 0x131c1c18aec9627) (w 0x15441c44b17952e 0x1ed424584830aea 0x1e9c0d183ff0e5e 0x10440c844838f62)) (q (w 0x191c3878a67011a 0x10460cc81a30ea2 0x1d4438781471629 0x63a323c1990346) (w 0x1d443d1808d1526 0x120c4fd835b0e1e 0x1be42f984e10632 0x15ec58985490d62)))) (q (q (q (w 0x101443f845d0aea 0xecc31644838f52 0x1eac1e58a6787da 0x16e42ed85df0906) (w 0x1eb43d387bb0b6e 0x110c20844838f6e 0x1ec50586f68823 0x176c475887e8bbf)) (q (w 0x772241c4830b6e 0x182c4a7869106e6 0x125401280590162 0x2c622584470926) (w 0x129c09a8ab10ded 0xe2c03d84470802 0xdce1f683f10882 0xfd237bc2290429))) (q (q (w 0x21c4c0494f810e 0xf4c3494a938116 0x161c14a859e9563 0x164558459f8b02) (w 0x124c24a846108be 0x17ea02cc9131626 0xf341f64ab18aae 0x2a6e2328a9a9633)) (q (w 0x1c1258bc3cb162d 0x17943cc81530546 0x2b5c54782610126 0x164c2f242a39302) (w 0x1be41a985ed058a 0xa8c3d180590cea 0x18c2bd8215048e 0x110429785490aa6))))) (q (q (q (q (w 0x18b429f854707e2 0x1ea43d287af0f4e 0x15d40fe879880b3 0x15e411382150652) (w 0xc642f985490a82 0x17a41a847059026 0xf6c2bc86cf048e 0x4ba2f4c5670a92)) (q (w 0x4be4b88039005e 0x1e6413d81350bbd 0x14f42a9827f0626 0x9fe18e87a10632) (w 0x99c157827b1525 0x15042bc82110f32 0x36c09783f304fe 0x175c29785310712))) (q (q (w 0x16e42db87a70bba 0xc641e387b10d7a 0x9fe3d1831d0f42 0x164c2f282ed15fd) (w 0x17a430b85ed04fe 0x118422f87050f46 0x1be454d84e10e5e 0x19f431b892f0d66)) (q (w 0x1ab4354895f1226 0x1641e083cf0926 0x1ec435e87a50f5e 0x21fc20285bb0f3e) (w 0x1eec2db85b90f52 0x15ec151821480b3 0x1104297855300c6 0x18b429f854707e2)))) (q (q (q (w 0x2b6c409427f8f4e 0x1aa44978a9b0e5e 0x1a9413f83c10926 0x1e7c3d886bd0b6e) (w 0x9fe2dc87a90b76 0xf3c46988f50321 0x1cbc151c3f10ea2 0x1e8c0d284cd033e)) (q (w 0xccc3cc427f84fe 0xf3c47085fb042a 0x14fc2a085d70a62 0x9fc02c854f11d6) (w 0x1ec435e85b710fe 0x1662dc87a9080a 0xcc457f85b10bc9 0x32c18885f7152e))) (q (q (w 0x2bb410a815d094e 0xdfc1da80631302 0xfb41f8844106fa 0x14fc11487a70c5a) (w 0x1292114c3cb0a8e 0x16dc114427f8986 0x1eac3d886bd0b72 0x1eb43db848300b2)) (q (w 0x1d442648a8c80b3 0x8a60d3819f0e1e 0x112c223802503b9 0x173c2b485ec804b) (w 0x155415644838b2a 0x101405845558712 0x15a654488c28163 0x16c635989bb0d69))))))) (q (q (q (q (q (q (w 0xf6c36745df89c2 0x221c2a345e98bda 0x1232382c3cf0bef 0x230e2a78aeb1462) (w 0x2aa22b4c6e90ad1 0x16542b489351322 0x1a0c57748f5880a 0x23d42b4863f1322)) (q (w 0x18fe20285670b2a 0xfb2341c437155d 0xf2c45c49bb8722 0x2a3e1e38af6951b) (w 0x22cc25280c9093d 0x354066449f8796 0x229645284e09527 0x1e6231ec63d0d19))) (q (q (w 0x96456f468d867a 0x1a3254bc35f06b6 0x104c397468d8682 0x1e7c3dc85d505a6) (w 0x16542d84aa98b8e 0x2aa429088eb0f76 0x2aa63dc86b5112e 0x1bfc44b84130ba5)) (q (w 0x1a343dd85950be2 0x1e8c37686a50632 0x13842088ac70e5e 0x10463dc87ad1552) (w 0x21fa376c9530f75 0x1edc02c85c30822 0x1a3455887988823 0x1a3654b82ef05d2)))) (q (q (q (w 0x1e943d786f90bd1 0xe3c50e49538ace 0x3e4249840108b6 0x14fc1e583cf0f56) (w 0x17b4367854907ae 0x159c3d287af0f62 0x332367c7b90b2a 0x1c144c080d50292)) (q (w 0x1e841c7839b0712 0x1004136827108b6 0x141c07085810b06 0x1e9c20985d114ee) (w 0x170c3d985c70f3e 0x248c3d884f3151e 0x225c2ca89531322 0x254c48986cf0dfe))) (q (q (w 0x13cc3dc87bb0b2a 0x2b2a066c5c30f62 0x104c2e840d5871e 0x170c3d98a530a0e) (w 0x1eac24986a9112e 0x238419c82148827 0x100420985930bf6 0xf3c07c80d508b6)) (q (w 0x10342a0853f0782 0x11ac22e80cd0a9e 0x2a64236872f08d2 0x1edc02c87b90822) (w 0x3363d884f30f5a 0x15bc2f689a90b9d 0xdca06ac5950ad6 0xe4426240f98796))))) (q (q (q (q (w 0x1eac1e5849f07da 0x1ba449a89130162 0x1ec43d3856f0b9e 0x157c43f876d0f4a) (w 0x1ed43d480d50f76 0x1643dc80cd130a 0x60a1b9c7ad0f6e 0xd0c2fe440d81e2)) (q (w 0x8a43d144118992 0x2c43d580f90822 0x1ac431b89351226 0x1edc3b687a50d76) (w 0x16406689850f52 0x164c3da855f0f5a 0x8a62028b1281f3 0x17543d584118dd2))) (q (q (w 0xa8a209c2d30c8e 0x1a343d1819f099a 0x15bc38784130e5e 0x164c07c84e107fe) (w 0x1e7c06a87bb06e6 0x1ee43da887f0b8a 0x3344c287a90f6e 0x15d206ac7ad00b2)) (q (w 0x173c29088eb0dda 0x159207cc6e90df2 0x14fc30689cf0a0a 0x152411182970796) (w 0x18fc2f685f10f56 0x25142b3876d0f5e 0x174c2e781f10d66 0x88e3db86b5112e)))) (q (q (q (w 0x148411188eb0f75 0x88e35a88970b9e 0x3844c38a0d1599 0xe2c3d1844d1026) (w 0xfc41f6872f099a 0x8a43d583cb0c8e 0x3e449a822309c2 0x7f458540f98f6e)) (q (w 0x153c2fd88eb0af2 0x3e42c985950f76 0x1ea43db87b901aa 0x1eb402c80cd130a) (w 0x33628a88ea80b3 0x60a06ac28f04e9 0x286a07cc44d11a2 0x272c1a9422387be))) (q (q (w 0xa5e1e783f084eb 0xa8e20b815d094d 0x68c50580f50e5d 0x104e1be869e86e7) (w 0x153c5758a310711 0xdf41c1848c882f 0xfd4034818e8a0f 0x15e4119835c80d3)) (q (w 0x14ac521456584b6 0x1e84141879e8ad7 0xa0e0c188d501e2 0x4fc24b86a70309) (w 0x191e2a785788c7f 0x1cbc40982ab0265 0x1e642ea82c505a6 0x96c29083b9077a)))))) (q (q (q (q (q (w 0xaae2bc857504c2 0x282c03c80bf02f1 0xa0c18c8751011a 0x14e429e85f30b22) (w 0x19403d85490aa6 0x1e8a141c3cb0f56 0x15e4155824704ea 0x100409a85930506)) (q (w 0x13642498a210b62 0xfb41e083cb0f56 0xdfc1be879f07e6 0x1ee43dd887f000a) (w 0x19f42e085bd0f52 0x1ac448986bb0c6e 0x1ad444b86b3128a 0x16d42df898509c2))) (q (q (w 0x2bfa13ac7ad00b2 0x1cbc098812b054e 0xecc22680e101ce 0x9d41c583b5076e) (w 0x1e7c27086b1126a 0x16d44c2887f000a 0x17042de85bf0f52 0x63213ac7ad00b2)) (q (w 0x9943a8870f06e6 0x13343d1857914ea 0x1d440a08a0a8507 0x204a141ca750506) (w 0x1c3c0d1872f0676 0x1bec3cc8751011a 0x1e8c35282830aa6 0x23143a84373899a)))) (q (q (q (w 0xf3c2bd898113f6 0xfcc1f883b50726 0x21fc002827506e6 0x9d63d680590b7a) (w 0x225c2ea82ab1395 0xa0c29084e10d6a 0x1456a83f30aea 0x26142e0879f0a9e)) (q (w 0x22bc2da87b90b7e 0x1663d6805904ea 0x9d649a89130161 0x1252141c4e10d62) (w 0x24d407c42ab8dce 0x12a424f40f98c6e 0x16425787ab06e7 0x162266c7bb0f5a))) (q (q (w 0x9c44f9437386e6 0x170c3d445b1863a 0x15041e782148d1b 0x2c3c538869f8a7e) (w 0x273c43f86cf8a9e 0x1eb43d5868d0dcf 0x92346c059099a 0x27c2376c9490cfe)) (q (w 0x17f437dc3190686 0x2a04370476d8b26 0x16042b8876c8f43 0x1a741c6867d0dba) (w 0x252437686410d46 0x1e943d787b507f6 0x16425584ad0952 0x1edc34684050f5a))))) (q (q (q (q (w 0xfee28284cd0f56 0x15dc33e82470df5 0x2c2c2c0852b0dc6 0x278c27685ff0b26) (w 0x12a41fd86cf0a9e 0x1a3420287ad00b2 0x1b9c26687ab0f6e 0x1eac3d68059099a)) (q (w 0xe0c2ac82ac87f7 0x1eb426e83fa855b 0x7821b9c37300b2 0x14cc47543fb83e6) (w 0x153c2ff8b0b000a 0x13341b988af0952 0xe4c1f9437380b2 0x16426f8372899b))) (q (q (w 0x101422540598f5a 0x13760a0818a86e7 0x29f226fc405088d 0x17043d9879f0a16) (w 0x124c20287b70b7a 0x18bc318895f112e 0x3943dc818312ea 0x120a285c7a90ea2)) (q (w 0x1ed411486e90df2 0x120c45787b68907 0x142c0cb87a315ae 0x1ec04683c10ea2) (w 0x1ea43d583f307da 0xee41d987b90e5e 0x291c50f84a9097e 0x139c22e89ed08fe)))) (q (q (q (w 0x1e9c3d884e90dae 0x2492241c0590f76 0x1014532468d8b2a 0x139c02c46cf81ca) (w 0x1bb6082818c8dcf 0x1bee2ca84050ddd 0x1e643b6c33b02e1 0x5040c680bb0d4a)) (q (w 0x16442008b128f33 0x9b41a985b30cea 0x99c51b87a30392 0x14e412380790f32) (w 0x22bc2ba857b0aa6 0x39c16986fb0f6e 0x282c0a086ed0f3e 0x1eac25484830a16))) (q (q (w 0x1ee41dc845d0f76 0x287c3d48a470e5e 0x1ec25f83cf08fe 0xecc1f683c107e6) (w 0x1b9c26889ed09d2 0x1e9c3d88059160e 0x154c03c87988a17 0x1bec3db88af0aea)) (q (w 0x282c0a086ed0f3e 0x6840ca87a30ea2 0xfcc1f683cf0a16 0xecc3dc872f0f52) (w 0x11fc5238a1f0772 0x1e9c3d884e908ba 0x27b4241870f0f76 0x1b9c25f87ab09a2))))))))) (q (q (q (q (q (q (q (q (w 0x2584227448380b2 0xecc51a450b8926 0x1bee1c88a348b67 0x1ec458385b70d6d) (w 0x121423b80590f4e 0x247c2aa470f80b2 0x1aa44978a9c8aab 0xf0437384a90926)) (q (w 0x1ea439783ed080a 0x155423a84870766 0x120c3d387b1160e 0x1edc387845d00b2) (w 0x149c35b46e78f56 0x11fc23b85590aea 0x1e9c3d88b07090a 0x1552242c0590906))) (q (q (w 0x120c3d387b1160e 0x1b9c575848500b2 0x121602c84e90906 0x105a35bc87f0b7a) (w 0x1e9c3d884e906fa 0x16424286b7000a 0x12f424f40058906 0x1602c8483000a)) (q (w 0x15d202cc0e311cd 0x106a241c38907ca 0xaa41ad40cb8196 0x127e07e8190890b) (w 0x1f5a25ec08d0321 0x2c3235bc4af0672 0x5043b946e7895e 0x1e661ff87d08e1f)))) (q (q (q (w 0x1f523d3c5610f3d 0x13c42a347ab85b6 0x1c3e0a1870e8f5b 0xc5a3d7ca7915f5) (w 0x4ec30547b18426 0xc8c1a7460b826e 0xa642f847b385aa 0x181a14cc323069e)) (q (w 0x2bea3dac2490496 0x18223ddc31d1392 0x27aa09cc139027a 0x92c0df481389a2) (w 0xa7c18b48af8492 0x343b9429f8626 0x18f2468c7cd0022 0x2c401284b30962))) (q (q (w 0x2c62028913126a 0xc4a258c5950b01 0x28d43e344b382a2 0x23863d387d08c7b) (w 0x1e7a1fdc03307f5 0x147c4a9c7cf0ac6 0x15ec2ba83fb0a72 0xecc1f988e107da)) (q (w 0xf841f749758772 0x165425785de9303 0x234600388d08bbf 0x17844e78abd13c5) (w 0x23ac2a784170a4e 0x176e2ed85748bc3 0x68c3a9808d0e21 0x8a435884e10332))))) (q (q (q (q (w 0x1cc43e284af07e6 0x11fc23d84710f92 0x17843eb85db0aa2 0x1f4c22e87cd0f86) (w 0x15a447a80b088e3 0x2b5c3df40b18b2a 0x1cc40d181a50e22 0xeac05887c508e6)) (q (w 0x1bfc44b85cf0a42 0x1f0c25785df0bda 0x1f2c3b887c10f9a 0x1be2058c59508ba) (w 0x139c3e445db8452 0x1f5c21b80b10bbf 0x15242a8854f0712 0x1f4c4ba87cd0f86))) (q (q (w 0x12a425785de8163 0x13b429f83c10926 0x1f122f0c4050b02 0x244c4c885e11596) (w 0x11742ca85cf0dd2 0x2c42ba85210fa6 0x25d43e684710faa 0x247c56588c28bc3)) (q (w 0x17843eb8417055a 0x1f0c23887d50162 0x104a058c9750f9a 0xfca238caf50a4e) (w 0x2c431e45e187f6 0x2c42de89528163 0x18f619c85fe8163 0xa0a058c0b111c1)))) (q (q (q (w 0x9d42b448f5895e 0x1f5425787c50b2a 0x278c2db87d70b86 0x16f43e987710f82) (w 0x10bc20c42758f9e 0x154435e8a1c930b 0x1f3c2af87d1151e 0x146c29f49878f9a)) (q (w 0x16dc273848c9353 0xf1c1c189a907ca 0x2c44ba89870732 0x10dc13a85de8163) (w 0xe2434187c70872 0x254c282845d12ea 0x2c43cf85610fa2 0x1282058c7c30f9a))) (q (q (w 0x63a13ac4a50192 0x25842234383828a 0x9f4187479f8932 0x23463e688d092c3) (w 0x97c4bac2ef06bd 0xcec174835a930f 0x1df612c877c9353 0x1f244e5c0b109d1)) (q (w 0x27b636b8a4693d7 0x27c62db85c31285 0x23424f9c33b06b5 0x14da4fdc33f0676) (w 0x14641da862d0b72 0xe422c8110941b 0xc4c063830e88b3 0x28c61158578818f)))))) (q (q (q (q (q (w 0x5cc0ba823100f1 0xba417788d082e7 0xe6e1cd88c08463 0x160a460c4c50945) (w 0xc40db4a3784e2 0x27241a84a438186 0x294e49483529393 0x2572538c0c3036d)) (q (w 0xb34529495d820e 0x1a6047806894a7 0x196a53ac1a50e79 0x1bdc29f465b8122) (w 0x41c0c646f78a8e 0x1cec083872c94ef 0x29f61e5854694f3 0x161254bc4010b0d))) (q (q (w 0x9c42c24a9d931e 0x2abe13882b89553 0xae255ec57510b9 0x2402563c6751246) (w 0x1292565c109020a 0x281e503841b0862 0x2132566c4310835 0x10cc4604adb83b6)) (q (w 0x10ce502837f0982 0x25c2260c0911311 0x50c0c748c1876a 0x2bbe297857495bf) (w 0x2bd62a083e10a8d 0x112a56dcadb0f91 0x1d40534af781e2 0x1d5c0ce871495ff)))) (q (q (q (w 0x5140c64b078ff2 0x2c36071897e9617 0x2c1a587c5530a81 0x1a3a589c0a711ae) (w 0x2c6e430800d000e 0x1f9400680070eed 0x10c420e4b1d8022 0x34339441d893a)) (q (w 0x1d840088761000e 0x34008877a963f 0x174a590c7fb000e 0xa941874b23914a) (w 0x2c9e19b8afc964b 0x16ba594c4310831 0x11c09545af9406 0x280e14e8b24808f))) (q (q (w 0x15da2d6c5af0b59 0x50453b45af8a9e 0x2c962578a5094ef 0x2cae39485950e49) (w 0x63c596c0630625 0x290c1884b2f82ae 0x228c1b94a43831e 0x290e5978a429147)) (q (w 0x292597c32906b5 0x7ec0944b318092 0x5d41f380789667 0xbc41af4b3582e2) (w 0x2ce6254843e966f 0x16442df849d1651 0x2b1e563834c893b 0x2cee3b185630ea1))))) (q (q (q (q (w 0x2cf6043808b0ce5 0x2cfe12e8263163d 0x278a5a0c32f06b1 0x17ea55bc54f156e) (w 0x153c5a1c5a70666 0x2c7c29888ea968b 0x153c34f4b45968a 0x2d143b086bd168f)) (q (w 0x2d262a785fa968b 0x91c4494b4b8632 0x2d3e0a884a2969b 0x1d925a8c4af0eb9) (w 0x2d562a78b538ac2 0xe22377c4670ddd 0x17fa5abc5510a52 0x10142854b598952))) (q (q (w 0x1fb4233873296b7 0x1f54233873096bb 0x118c233873e96bf 0x1d24232885296c3) (w 0x11b439d4b6396c2 0x2d8c41b8b659056 0x2d9e36d85ee96c7 0x2da63a3846510a1)) (q (w 0x2dae19f833b163d 0x17fc02f83e900f1 0x13a202fc17502f6 0x96c58f4b6d948e) (w 0x16f43b34b6f84c2 0xdcc3d0858696e3 0x192c34a4b73880a 0x1c240d3875e8d2b)))) (q (q (q (w 0x97c46848d791ae 0x12fc2734b7584b2 0x2de62688b6c96ef 0xe225bdc0d90265) (w 0xbb45bd4b7d8b52 0x3ec3b94b7f88f6 0xef40994b8181ea 0x1af21dec5370772)) (q (w 0x13f435f46bd89fa 0x13ce27e84f28d7f 0x2b2a20ec0c90839 0xb941184acb821a) (w 0x2c1e46b8b068463 0x2d924f8c5c513e1 0xdb41114b6196c2 0x2cf60468b3c8447))) (q (q (w 0x1b525b2c0fd1701 0x3ec55546d58022 0x28361b58a0c9703 0x1a4a5abc50116ad) (w 0x5f4589469386ca 0xe1e1c384329627 0xf12219c1d116fd 0x74c36a43c586fa)) (q (w 0x181430e80828dab 0x18163f28b1c8107 0x187626f85951175 0xcec06b81411669) (w 0x14042bb40d78016 0x50437647e589fe 0x2c7607e818c9177 0x2b6403582250429))))))) (q (q (q (q (q (q (w 0xd542fd4ad992b6 0x2dfe04884cc966b 0x1c00680110d71 0xdcc4154b8390ca) (w 0x165441c4b859076 0xf2c2204b87906a 0x229645285d49713 0xfb25c5c55b0af1)) (q (w 0x3041884b8d8a7a 0x252e2a7894a971f 0x16025c8c55b0bfd 0x14cc2bd4b93880a) (w 0x156c2d68b10972b 0x2e5e2688a1e9623 0x2194430859510d1 0x24642ca8b1a90cb))) (q (q (w 0x1c00680110d72 0x440dc486590ca 0x21a627e8007001a 0x21ca13cc2790da9) (w 0x19c25ccc8770b2a 0xdac1f646718c76 0x5442524a6794ce 0x2e7603086729737)) (q (w 0x283a5cfc46706e5 0xc45ce4a0f8716 0x1b6e36d89cc973b 0x27325d0c2610af5) (w 0x15ea47cc4e111f2 0x2e961308ba38a56 0x1d463b285610ea1 0x2cea5d3c55f0ec5)))) (q (q (q (w 0x1d44130857b0a56 0x2ea61958329163e 0xf2c51a836b0c59 0x2eb613882ba9757) (w 0x29e25b3cb670b05 0x1cb253cc4430216 0x1cb2082c1050212 0x1c3a0800d0022)) (q (w 0x2a741844baf8e82 0x129425081350802 0x4400381b48943 0x2ec60da89dc953b) (w 0x74c008800d000e 0x2d2428185a710d2 0x169e1ac825b0b4a 0xd040e988691761))) (q (q (w 0x14042ba4bb1867a 0xcf40038bb389fe 0x325dac5a70682 0xd0419e8bb11766) (w 0x425d8cbb50b4e 0xcf41a08bb11766 0x9844e045a78b4e 0x18c22d3c5a71763)) (q (w 0x2cd42bb4bb58dbe 0x169c2ee85d90a9e 0x1766197830e8b4f 0x17ea2eec5630d15) (w 0x38c39d4b35865e 0x158c4374bb781e2 0x4400387889773 0x3943ef4bbb801a))))) (q (q (q (q (w 0x1f125dec7330eaa 0x2efe5db873101ca 0x2f060ed80e30e85 0x2f0e0ca81990e39) (w 0x2eea5e2c00d0029 0x1c3454bbb9096 0x21640068011178f 0x2f2e19e835a9793)) (q (w 0x21ba58dc0111635 0xaf20edc7d503b6 0xc40c64bcd81e2 0xb340cb834e979f) (w 0x5c403a84d897a3 0x158c42644d982ea 0x2aa62028aa897a7 0x1ffa5eac8eb0b55))) (q (q (w 0x291a127c24f04a2 0x11e441784d11012 0x1d0c0cb876284a3 0x2f6612c835c97af) (w 0x6025edc3b309d1 0x2f6c1c44bdd80fa 0x2f6e417880907da 0x20a25efc4b50d0d)) (q (w 0xc8c3864be18796 0x2f8e0a189008e1b 0x290c0c64be5831e 0x1d6c5f3c1451487) (w 0x12dc25a868897d3 0x2f7e25b8bde896b 0xc425f5c3db0bd9 0xb243064bed84f6)))) (q (q (q (w 0x51458a42c985a2 0x2fc60a4890097df 0x27625f9c06f02e1 0x5043214bf580f6) (w 0x12bc45988288c87 0x8141844bf78952 0xcdc199878297f3 0x20d45c38a36866f)) (q (w 0x29ee1e68a7a946f 0xd4a4c4c08b1311 0xf2c13a4bfb9282 0x2ffe0a18a2897fb) (w 0x30062c1898f0605 0x101a601c6970f69 0x11ac25784b71322 0x1a344ce867508d2))) (q (q (w 0x157c4184407869e 0x1b3631c86cc980b 0x1414419896d0af5 0x301e1e9868892db) (w 0xf2c414813f1441 0xf1c2a24c098782 0x182c3614c0b8aa2 0xc1451b8023071a)) (q (w 0x19944c888d9175a 0x179c3c088071246 0x8e41a8271063a 0xebc1ee856d154d) (w 0x27342f78221084e 0x1be446d85d30ba2 0x2e1c01186750dd2 0x20b440388371282)))))) (q (q (q (q (q (w 0x20d43fa831d0bce 0x2a5c25340238f8a 0x4fc2a3882909da 0x26441828c09026a) (w 0x13a21eec6651226 0x2ce44ce442793da 0x2a5e213882a8adb 0x1cec404882f033e)) (q (w 0x3d426e4c09832e 0xcec19f878289bb 0x303e2de8830981b 0x245e18389170309) (w 0x16ba608c0ed0c01 0x10fc2e94c138a56 0x305e5ca8388982b 0x174260cc4d309cd))) (q (q (w 0x15ea60dc6e903da 0x4d45fc4c1d8a5e 0x307e21c85fc97f3 0x1e0a610c2a90bf9) (w 0x16f40114c238682 0x26f2011c5631062 0x309e2e58c258ac6 0x1d6c41c87a90046)) (q (w 0x172c61287a88047 0x8e01187de984b 0x11a41c684b70d01 0x1a34203899d08d6) (w 0x2e040a08be2880f 0x69c39d8719162a 0x20d45c38407034a 0x20e441688070b7a)))) (q (q (q (w 0x17dc37b44079062 0x158c20345f78796 0x20e418e882b0f52 0x8c41b89410fbe) (w 0x183a011cc250fea 0x13a4273845d0952 0x20e441b8941170e 0x158c41885bd0b6e)) (q (w 0xf941c444078f52 0x8a307c5791306 0x20e43fa831d080e 0x256415c40238fbe) (w 0x101c13889a2880f 0x26ba340c5630f8a 0x11ac2774959912e 0x174c2e886c5135f))) (q (q (w 0x19a41c688970c82 0x268c13883031802 0x1f1434081d71372 0x1ea42b1882b0fbe) (w 0x12dc5534681906e 0x27342f7846b08d2 0xf7437486f90ba6 0x81c4dc89a304e2)) (q (w 0x20b44038681040a 0x20e441587df0f8a 0x20dc3d485630ac2 0x1ea42b18c0e87bb) (w 0x20407486088d03 0x243412282bf00fe 0x19ac33486c10c22 0x9c46008303071a))))) (q (q (q (q (w 0x201c3408835170e 0x158c3ef87c50f02 0x28da335c8370f52 0x1b7c361838d0b7a) (w 0xc0c48b86690c16 0x76412182b3056a 0x1f7c3c088070cd6 0xf743d485631062)) (q (w 0xad63e288370eb6 0x153437c84b70be1 0x28dc1388b671322 0xe342de8835170e) (w 0x81c16486c30da2 0x1e0441683dd056a 0x20ac3ad87df0f8a 0x158c41885611072))) (q (q (w 0x91215ac8370f52 0x26bc2e843dd8c9e 0x28dc4c886e90ba6 0x183436186cb071a) (w 0xc842b18781105a 0x193e5c38839063e 0x1c642e882651315 0xf74491807d0dd2)) (q (w 0x9c432781d70572 0x1f7c3408835170e 0x20ac3ad80230f8a 0x20dc3d485611066) (w 0xad418c8a55056a 0x3b436343dd8046 0x1b740c28a3701d2 0x201c330865d0c26)))) (q (q (q (w 0xb444d6466b8f02 0xafc55780e901da 0xbf42de88350cd6 0x90411f82090602) (w 0xad4190831f07ba 0x1f7c3c0882d100e 0x20c43ad88390f8a 0x82641b87a90ac6)) (q (w 0x101c4918c1b0c9d 0x2e1c11d8239155e 0xd7a15ac83504e2 0x1a0415a82fd858a) (w 0x1f1441b8209048e 0x1ea441580230fbe 0x75c15c4209984a 0x117454442b585a2))) (q (q (w 0x12a42a484e30aea 0x225c37c89cd0bde 0xb4618186690cca 0xe445798a4d0a3d) (w 0x123c5ed82650a52 0x139c12884d10c1e 0x20244178a8309d2 0x158441985631062)) (q (w 0x3042180cc250f52 0xc0410443dd81d2 0x22ac5d642098046 0x1cec180c2d31362) (w 0xc4047890101ea 0x19ae0c6818f01c2 0x273419082c90c9d 0xe3420086c317ee)))))))) (q (q (q (q (q (q (q (w 0x1be415a8a370b0a 0x19a4332890d0dbe 0x2e1c41c8781105a 0x193e2b1883504e2) (w 0xba44918b630ad1 0x51c3c18aaf1052 0xd6c130825b058a 0xc2418c823f06ba)) (q (w 0x19ac09a864f13f2 0x9c441585611066 0x20e441b8b87106a 0x1f7c3d487c50d02) (w 0xd6a104c0230412 0x12bc2f842eb85d6 0x193e2b188308ad3 0x8263d48c270411))) (q (q (w 0x134423fc47f09d1 0x19041c6466989ce 0xad451b86070cd7 0x1e0c2918991051a) (w 0x98412d87030df2 0x81c254860f139a 0x13a41688a8309ce 0x20bc41685611066)) (q (w 0x20d413888090f02 0x1f142b18b871072 0xa1c2e94207906e 0x2abc49186e9056b) (w 0x20d45c3831914aa 0x17441d784ee85a3 0x22ae4c886e90ba6 0x2e1c455838d146d)))) (q (q (q (w 0x75c30686c30d96 0xc7c52a856305a2 0x20dc10383190642 0x1f1441c8781105a) (w 0x1f7c3d48681184a 0x1ea2011c0230412 0x2b642bc42078ac6 0x1ea42b088330a9e)) (q (w 0x8e420342098046 0x82441a8271158e 0xb463d487c50fbe 0xd3218fc2091061) (w 0x9c411d823f11ca 0x1f7c168831f106a 0x250441887a90f8a 0x20ca168c2070fea))) (q (q (w 0xc7e418856111fe 0x81c16880230f52 0x2afc2948bd485a3 0x101e2ff85fb09aa) (w 0x20bc2b088330a9e 0x158c41886811012 0xb4418c80230f52 0xb442b1831e85a3)) (q (w 0x308a168c0230f52 0x153c2b58407067a 0x20bc2b082091066 0xb4401187a91012) (w 0x8263d485631062 0x20cc18fc5610f51 0x8c10485a7080f 0x1fc304402385a2))))) (q (q (q (q (w 0x2efc3ad407f8102 0xb4621b860e8413 0x3262c880c90939 0x20c224ecaf112d5) (w 0x1ea4307c5630b8a 0x9743c146818046 0x2d406a48ab84c6 0x28a06ac3070606)) (q (w 0xa942fd48e580e6 0x7f447548ff8552 0x262e123864692d7 0x2dea4d6c9ff1581) (w 0x1cc0bd49af85c2 0x2936167834e946f 0x211a32cc65904ed 0x174a52ac87d095e))) (q (q (w 0x2a26374834f0bd6 0x16124edc24d13b5 0x24e45e64aa7880a 0x1a1c1ed85f29273) (w 0x113a1edc2c7115e 0x1962457c36306ce 0x1a2205ac1af016a 0x94c1a9465997d6)) (q (w 0x158c00242538596 0x1d942de8ba69583 0x3c452e86a0958f 0xc9e338832694bb) (w 0x21c2338c5631081 0x1f44784ad98ac6 0x270613189c095e7 0x1382579c24d15e5)))) (q (q (q (w 0x12bc4514b6788c6 0x2f5603a8388974f 0x1cc25edc5610e89 0x1cd23d5c9c70f56) (w 0x22924e3c9c7142a 0x39c39548a5895e 0x1a4a50ac443177e 0x1a4e249813d07a6)) (q (w 0x2a72587c211161d 0x2a1a54ec1d3001a 0x2e2a543c53f06da 0x1b642064be384ba) (w 0x15842a787fe8db3 0x2fde1c584de97d7 0x142b0854f109d 0x2c6e4308b1a9803))) (q (q (w 0x303e4348a9d0a81 0x93439382cf0e21 0x28ba608c351069e 0x118c3ca4a2f8952) (w 0x1ca4257871a9837 0x2d465a8876a9847 0xd42612c23f0611 0x199c33a83070472)) (q (w 0x2ba2613c62f1102 0x17fa574c463059e 0xd1c5c84c298a9e 0x8f412087ba9723) (w 0xc7409f8c2711aa 0x13ec27b85ce8f77 0x20a407887c69857 0x249e4938bcc985b)))))) (q (q (q (q (q (w 0x153c323825d181d 0x239612e88e4981f 0xd4a617c3a503b9 0x30c60cf8927924e) (w 0x25fc318823b121d 0x90c618490f8306 0x30d603980a09867 0x2fc261bc4630505)) (q (w 0x1cc0bb4bf1829a 0x1bc04380a09873 0x30f6024809e9877 0x29a25ac70d0969) (w 0x445e24c3f824e 0x12bc43b4bc5800e 0x310e09f87bc9883 0x4a261cc3471871))) (q (q (w 0xdb437b4c4581b2 0x5d2623c371001e 0x2c0a624c0d9068a 0x98c5d142e785ce) (w 0x2e561318b949607 0x312e0a681490f11 0x1cc10885530469 0x313e0248128989b)) (q (w 0x16f4628c5630ec5 0x315607b867298a7 0x315e16784630ba9 0x1e0a629cc530ecd) (w 0xb3c5c14c598662 0x50c0c44c5b91a2 0x1c00886ae8313 0x10142c34c5d801a)))) (q (q (q (w 0x8ac5c54c5f84e2 0x3186117809e9717 0x1e8e3fe85630f45 0x15da631c5630ff9) (w 0x89454e4c658466 0x2c42634c1fd18cf 0xcf44344c6b8682 0x31be1308c6d8682)) (q (w 0x2f62638c5610d5d 0x15844274c738656 0x67c0cc873498eb 0x67c0d2872a98ef) (w 0x34003878698f3 0x153c2b54c7b8022 0x217642e8c5c8ad7 0x2f1a41fc83f18f5))) (q (q (w 0x2a742ec4bc7801a 0x31ee4a6827918bb 0x31f639d81a30e31 0x2f6263fc71f1789) (w 0x15943ce4bd98682 0x13842b084af10ee 0x1d6a640c8810d62 0x223a641c71917ba)) (q (w 0x97c59b4c819902 0x6740d1872a990b 0x1c240cc8706990f 0xb8c4854c87990e) (w 0x322623287429217 0x68c39e84af0e95 0x10f406f4c8b9846 0xd5a06fc17102ee))))) (q (q (q (q (w 0xcec58d443d84b2 0x323e35f85f6991b 0x20fa648c8cb0899 0x2102649c33f0676) (w 0x323c25785630b8a 0x20643c78283192b 0x325e43b88731086 0x3e635d80f90d61)) (q (w 0x2124394807d0d9d 0x138464a8ae310f6 0x1704072819901f2 0x325a367c465191e) (w 0x119464785c10332 0x212264bc5610ac6 0xb7c64a87ef1902 0x325c07c86cf09c2))) (q (q (w 0x3942328199191e 0x1b3e0e68c6a81f3 0x171436789cf168d 0xdcc498888e98d7) (w 0x32562e2887e9903 0x16ec2e080f918d6 0x2a7416f8b2e81f3 0x14fc2a385010aa6)) (q (w 0x2cbe07c86bf0796 0x2cbc58bc6bf162d 0x21b2597c5c10886 0x21c43c5881511ea) (w 0x158c2e288f59082 0x6642e08b2f192f 0xb7c1ad4b2f88ca 0x1b3c13c830f153a)))) (q (q (q (w 0x3254197894d0b4e 0x3e607c8b2f0b82 0x325a367c56311e9 0x11940cc85c1191e) (w 0x17042d38c6a965f 0x2c5a597cc95165e 0x170464b84431216 0x2c5e07c84650332)) (q (w 0x2d3c18883870195 0x3252065c1510992 0x2cbc58b8b4104c2 0x28fa07cc0f905c6) (w 0x4fc42443878782 0x21c1f94b178fde 0x1c6c09f8712965f 0x2d060c1817f00fa))) (q (q (w 0x20ca570c33f15c1 0x171c3074b4f980a 0xd0455840f981f2 0xd061a085570b5a) (w 0x3e607c85c518a1 0x67438f89a91789 0x16b657083568aaf 0x3e4307c5630e85)) (q (w 0x3400885dc9563 0x98434f8501000e 0x26a41ad835f067e 0x171455886bf10fe) (w 0x2ebc2b28bda8d7f 0x1afc16f82e505c6 0x171430746bf81f2 0x6d42a340f981f2))))))) (q (q (q (q (q (q (w 0x1afc55d80f89563 0x10f6195843c81f3 0x140400680070bb9 0xd7c19f82610d3e) (w 0x273c45d89f306b6 0x1a7e2e085c501f2 0x1afe3a284651065 0x325255dc1431115)) (q (w 0x27a410a469f8d3e 0x2b860848aaa93d3 0x2f1612d8c6506b9 0x15942b18859178d) (w 0xb8c16f80f91176 0x171443f869f0b8a 0x21665cf883e8d3f 0x29e25cec1871739))) (q (q (w 0x3f40824a7981fe 0x28561588a14820b 0xf121a0c1cd0681 0xdec20943c586f6) (w 0x104e0618b8e86f7 0x313206bc1cd01ad 0x7345884b8f84ba 0x13e627c86cc9623)) (q (w 0x9fa366c19b15e5 0xce4065427f940a 0x2bce0608b9c8197 0xb425c7c335171d) (w 0x6d418642d18fca 0x37c01882c100ba 0xcb445d818f031a 0xb7c11881d3028a)))) (q (q (q (w 0x3e41588a7305c6 0x37e64a869f1566 0xb06420855f1085 0x1cca171c6d518b9) (w 0x2f2a186c7130346 0x157c426469f85be 0x2e7610e83028fcb 0x37c5e3c5c517a5)) (q (w 0x30162b088749797 0x1e22626c15114c1 0x2a0c2474c5d97fe 0x274a632c4e9091f) (w 0x15844394c8f8212 0x64404d835e992f 0x13407e82e512f2 0x23dc4bc81910056))) (q (q (w 0x8a2026c90b01fa 0x286437484e70952 0x2e0c41f878308ce 0x96c58d8baf10ca) (w 0xd6c1ae82c505be 0x2f2c64a804d1216 0x6cc28f868a92f3 0x2dfc1dc83b3001a)) (q (w 0x158c2748c650702 0x242c43481d31176 0x27cc1af822b009a 0x6ce5e58c9512f2) (w 0x74e2748983091d 0x2f2c64a804d06aa 0x2f2c5bb81b312f2 0x1c6c0ca873c809b))))) (q (q (q (q (w 0xca458d41b38eba 0xcb4259448f8656 0x139c25d8b6c8967 0x260e19d835692f3) (w 0x139c49a84bf10b1 0x2ebc0728a190dd2 0x2c6c3c188651706 0xb7c12d8b6f1776)) (q (w 0x37c1ad835d058a 0xb7e64a890b009a 0x74a42cc5c51099 0x1c4b741d384ca) (w 0x13a463283810766 0x2f1c0e985650676 0x242c02680df05be 0x176c41f404d992a))) (q (q (w 0x139c25484bf0be2 0x1e7443284e908ba 0xc644d48c0d1636 0xd6c1af822b10b2) (w 0x242c2b1804d05ca 0x1362dd80df192a 0x242c32f8c7b18d5 0xcbc63540df8d3e)) (q (w 0x16ec0268c9501be 0x157c437404d8b82 0x6da0e9c87501bf 0x1f9442742df8502) (w 0x1f7c23187e285cb 0x20c423387428703 0x17c613a868e8bb7 0x20e2026c04d0009)))) (q (q (q (w 0x138234fc85508c6 0x171c026479d895e 0x1f7e2b08004809b 0x1ee643785630f71) (w 0x139c3f2c26505a1 0x2196102830290b3 0x1e0c5c184631775 0x20cc231884e9217)) (q (w 0xe043f649f390ea 0x2f1e12f83568703 0x1d5a5e5c073014d 0x1c52606cc7718f2) (w 0x6943994c6b8346 0x2b942b44c7b8fb2 0x171c3404ae5895e 0xa5a64dc4631933))) (q (q (w 0x53c13f4c9d810e 0xc4414081b4993f 0x3f462a4ca18626 0x1004254864498ab) (w 0x1cd2322c4a7094a 0x2c745148ca398d6 0x19cc62a818c994b 0x31543964ca78e5a)) (q (w 0x232c3cf4ca98182 0x1e423cfc3f10782 0x128a2b7c5710ade 0x67c3b145718992) (w 0x69465347918ffa 0x329e19c8ca09197 0x32ae3bd819f0ce5 0x32b60a181410d5d)))))) (q (q (q (q (q (w 0x161a657c04b0141 0x1c120d7c1af0362 0x221a0d8ca69139e 0x329c47a488780d6) (w 0x1a2c418801308c6 0x6c400285c70ac6 0x1bd41c441b18b82 0x23d603d80a08deb)) (q (w 0x1b3a534c5630fcd 0x89c58846cf88c6 0x3262653cb4713ba 0x144e78ca70d9e) (w 0x6c62e0887f0362 0x123cfc07b0f3d 0x2c5034c998ce2 0xf44503406b80d6))) (q (q (w 0x32ce02687a29963 0x2814650806b0625 0x28160058cb080d7 0x78c0fb8a6b0aed) (w 0x1294062853d0586 0x2b9c16284a90946 0xa0418b85950d1a 0xa062b1886c83c7)) (q (w 0x2b6400285dd03c6 0x140358319140a 0x171c65981b110fe 0x171c231864e80d7) (w 0x14fa035c06b000a 0x6c443f854f0796 0x17da035c06b139e 0xc7447c41e3939e)))) (q (q (q (w 0x6c403581e28947 0x6c6126872080d7 0xfb2035c5c100d5 0x101459241e395aa) (w 0x1e1c34789191202 0x273c4ea81350292 0x15dc2318bf08aef 0x1ac0a8806b0b8e)) (q (w 0x1436786808aef 0x2ac2367c5c70aee 0x12a41e58a05913e 0x1dec18e859515ce) (w 0x273c3bb868f1232 0x326c4e789d50296 0x1ac02685770d9e 0x14fc1b681b48297))) (q (q (w 0x5242a789dd13aa 0x52c035887f139e 0x15de5a686ba80d7 0x21fc0a589cf194d) (w 0x1c1a035c5c100d6 0x28a40a5c1a7034a 0x1dea07ecca501fa 0x1bb40c680fd1196)) (q (w 0x158c3c840fd82fa 0x13400280fd0d9f 0x32a425e40fd80d6 0x1dec0d381a5002a) (w 0x1ac0a0814302fa 0x1207ec0fd009a 0x1ac02680fd0d9e 0x1d840cf87fa80d7))))) (q (q (q (q (w 0x1b3e03587b881fb 0x273a465c4051611 0xf2c4eb86f7073a 0x57c5034a298006) (w 0x266c2f74a078016 0x263e4c789f89337 0x287a503c3cd140d 0x287a535c36d078e)) (q (w 0xfb450e836b0aa2 0x138c23a8a6b1172 0x82650a820894d7 0x13a250ac7050125) (w 0x42c5554ab1943e 0x1c8c0d087449557 0x2c260d0801495cf 0x15042ba81fd1609))) (q (q (w 0xe744eb4b258af2 0x1b1e1b486c6969b 0x12524e3c9c70f7d 0x223c3538c9b827e) (w 0x32a60d0872a994b 0x321c39f8bc30ebd 0x32c62ab8bba9787 0x32ce3ae819f0fed)) (q (w 0x1fda65ac33b05d5 0x97c0534a7594ea 0x65c3f94cb78092 0x2f4407188849973) (w 0x1cfc0d0871c97a3 0x32cc41d414b8296 0x27ec56787109967 0x32f61f28a1c9977)))) (q (q (q (w 0x204a65fc2651449 0x89c4f44cc18742 0x67c48a88de844f 0x2456496817e91bf) (w 0x328e0a58ca30ff1 0x2f0a661c7ab06a5 0x11e42744cc5959e 0x33260908170998f)) (q (w 0x332e429819f0ed1 0x33363e4819f0ea5 0x2732667c269144d 0x1d4a4e6c30513a2) (w 0x1dba104cbbf0412 0x24c4227476f8aa6 0x2efe23b84e89263 0x5ea668c2d109d1))) (q (q (w 0xfa61c483e907ca 0x2de21080b71355 0x2b621580ad1355 0x26ae0c681410d1d) (w 0x1a3a669c1891702 0x28266ac089010a 0x334c3924cd782d6 0x1d9c0d28747034e)) (q (w 0x32bc55f4cd3833e 0x3ec5ff868e99b3 0x1d1c3928cd301ea 0x67c0d281a70ece) (w 0x3ec07a868e99a7 0x157c4c4886c99b7 0x2c6a66ecacf10e6 0xcfc19d816913fa)))))))))) (q (q (q (q (w 0x63c0168cdd13fb 0x334c4008cd50d1e 0x336c3a381a30e4a 0x30458a4cdd9576) (w 0x1d1c0d1872519ba 0x2c6a66ecabb19b6 0x27c5168cdf84be 0x338608f812101b2)) (q (w 0x338e4008265192d 0x27c02481250b59 0x1bc03087b719c6 0x1c943a3880110c2) (w 0x338e1748b1a8b5b 0x33962488a7302c1 0xabc21c8a6d0b55 0x339442281510516))) (q (q (w 0x2c6c17484330266 0x1cc4fe881f04be 0x338a672c16300ea 0x33941ab8ce385de) (w 0xb44fe80a100e6 0x16b434780310202 0x1c943a388010182 0xcec5988b1a805b)) (q (w 0x16b60398ce306ae 0x136626d8a6d09b1 0xabc0618a730515 0x10dc26c84c90b56) (w 0x10cc5bd80f902ea 0x1edc58d80d90676 0x338c2d6825f013a 0x3e640f807300ea)))) (q (q (q (w 0xcec58d825f1879 0x3e46708171067e 0xa2e671835e81f3 0x97c58d80d90ed9) (w 0x28b2145c28b0132 0xa2c039833f1992 0x1d1c392802d01f2 0x33743b38199033a)) (q (w 0x5c2016ccd31002 0x1cc19f8a2d187e 0x32dc58d40f984b2 0x323212cc0f901b2) (w 0x96409481710092 0x2c6a12cc0f919c6 0x3640b6828b978e 0x260c58d42af99c6))) (q (q (w 0xabc0948049013a 0x1c9407c8ce304b2 0x20040c68767033a 0x2c6a07cc02d19a6) (w 0x338c09480491352 0x59406c828a84b3 0x9663be8ce304b2 0x1c92145cc4f1635)) (q (w 0x334c400819d04b2 0x1a3a12cc0f9005a 0x64403081410122 0xb407c82590ece) (w 0x1f3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,46),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,117660227911766),(18,103375185313602399407587400),(20,130868802688602808906743815),(22,1089954130602762273),(35,7969898747490334834823),(38,1581239),(44,16926990841650492131713038),(47,9335043396580691574928),(52,13288857739),(53,9150620989088540336225),(63,122406174417886809864421391),(65,163421989087055435124835434502),(86,16617236399593237087901235419493253126),(88,14564114486),(89,846853145309220565352855535686),(90,282270278373146871828672757766),(91,16617236416925606785221221818539524102),(99,103366643761299),(100,9003105606939358675099),(101,1139543761330290875),(102,139104396042467),(106,52174511276858908223245567086349860904),(107,869294244556333200),(111,136354877866097),(124,1089955230114390049),(126,1031429878388105249),(130,824246153117777944),(151,569517707961641409315949715604),(156,122407096840658888262115334),(165,1008889889078911009),(185,8117486211428514922634),(196,87421241925771),(212,80273610948643),(213,14905428604010761609222),(215,203417369329699),(216,8486150848332190588975),(217,8043492068451037167649),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,136355549855864),(237,9150620988537844391975),(238,1468229558448218118),(240,100066833784966),(241,132506990493897),(259,14362140758),(260,963870386419859479),(261,1342097980676988938),(262,1342104577746755594),(266,102266125508746),(273,1026942225639629000),(275,103916332474527),(276,15237528569424879747159),(280,869296444452053046),(295,1080969473349263407),(296,1013431426757107798),(297,11806208971389213605905),(308,131954348826768),(314,120960977551507),(315,11289920815357093109778),(316,8412557571359201657000),(319,1026941125121343642),(320,133056342933551),(321,19109721485375914416294164928141738016),(322,8965991420966902775942),(323,1843289),(324,1089971177462849682),(325,4908798740426169514289282929533042),(331,1163403),(332,114859759342597481028821024),(335,102816485294234),(337,1094495119531794579),(341,27808651527870649867649038),(342,9335169527061703000269),(346,1693477163070554168),(352,131956832157786),(356,123617129618052973334986786),(360,1085489020795371696),(366,693282995252667918627511648273),(367,7158178974346951868550),(369,76472970675220451356410024),(370,131956832206944),(371,7969817691493336531089),(373,136902151209141),(377,136902151110809),(382,12953452601),(384,299616552599018869327990562838),(390,6862873421734660751393),(399,14362222678),(403,307039355139028688265558687778),(411,9335016375533689962582),(416,1139547061408506029),(441,12618090910408166268950),(443,14794739153262386675778),(445,15436792013),(448,9150593984536695742522),(449,12550660238),(451,61356379956211997005307926),(454,23757373539),(461,14429593735),(463,1933451),(478,74961998034774438123348116),(481,181424519471114),(482,126458535788749),(484,1089994819580379341),(493,284361177655804617240669902433188085618758873109618722),(494,117570471175457090184601610),(500,71637267482337475342860436),(509,100067437764751),(515,16107880534),(516,12470512451469814947858),(517,12470512453668838203410),(518,10551929453568162258958),(520,13909362996117792030807),(521,103366643605651),(523,9335137994166119268546),(524,981902380739747986),(525,1089988771796639890),(526,133055739748507),(527,1089990970954113170),(531,125359426650265),(537,9187397389696116138120),(542,869297544769151121),(543,15101296729),(544,1654919),(553,14698602650),(556,896316391606640786),(568,1121528812729376962),(569,8412692696941886718105),(573,9187505488733100589209),(575,1121521666641985730),(577,72846340947973834312057026),(578,134703127953589),(583,8929093430319905046642),(590,1139543212178546882),(591,100615985504398),(592,544759813427198308464242081834),(593,2535600816706162261670369016897568),(600,13651153631026661310546),(601,120409476784298),(602,20771215915288153484462613428554760226),(604,8412728729038447247554),(606,10671538321),(608,15503450247),(609,1026942225773822146),(610,9335079443522806939842),(611,1135039062661112010),(613,1139544312227045589),(614,13490045063),(622,87421443268750),(623,12618090910408166268998),(631,1621353595046060072),(633,1859799),(636,33853944681719847509622818),(643,1117015867454570701),(645,27808651550416138681237526),(654,133056142303399),(657,3547447),(658,13282160193960348811304),(666,1117024664621465768),(667,1117020816129196200),(678,1639371844329504812),(682,626472622208469602207538938050),(683,477896845173195353846318374943),(686,247603725590029681966163705866),(690,16174817453),(692,14020088509750865256508),(693,1139543212379611305),(694,557110800890329562071922311200),(695,4464621020978478514208),(696,139102919475354),(699,1589867979603378208),(715,13872496542212319518776),(718,2515308503280075497729613917339700),(719,921139219441970303187357958226),(722,1085473625686343849),(723,139104932995265),(727,139104396050608),(728,309519768837001462063827255318),(729,14698619081),(748,1139516821147631786),(749,8486466127797655748697),(750,1035908187906162735),(751,120958493655094),(752,108863866413223),(756,7707625169460437396075983185444930),(760,73148129640476875603099762),(763,15168397498),(768,14351864145614343323654),(769,14698143883),(770,837768498281513018),(771,14315123789751604543522),(772,14942159955973048975366),(773,123615100291544634567647238),(774,15089887040847405711394),(775,126454038126616),(776,3481903),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,2271889873848535090615370251567138),(781,3318025),(782,309521584070549424160954171448),(785,3350805),(787,3449113),(788,3514649),(789,3547417),(790,1035945575597015234),(794,2810177),(795,3547423),(796,14647165183078376472610),(797,14794739135668052885538),(798,139104060407995),(799,27808651491856696255627278),(800,3187043),(801,10671562899),(802,542278793642921171429886263318),(803,16980517040),(805,3350827),(806,3383599),(807,126458199195695),(808,8264857497636577525856),(810,3186995),(812,8276163990502950379972210094309442),(813,1302663),(815,139104395731117),(817,15637946537),(818,3383611),(819,3416379),(820,136904500322498),(821,26106183779),(823,1711498158918041660),(824,126458467663919),(825,711649014735487006),(830,3547457),(831,3187015),(832,14362820694),(833,14698619093),(834,3285319),(835,14942313105852063088706),(836,15052993570294320398402),(837,1035908187906162790),(838,309521584070535900715876286496),(839,1089951383434608754),(841,7017961338679986579646068434395163),(842,2711851),(843,3187027),(845,9150593972441799458873),(847,9298167937122211668057),(848,10551929453568162258970),(850,16174817449),(851,2842911),(853,3514715),(855,1080944184179867760),(859,57128644878783260614418486),(860,1116972981198831736),(862,2040035),(863,8855401009271242760281),(867,3763581666092763922438),(870,2398346971400487747601),(871,1117019163707097185),(873,9334921798841869369497),(874,1026919683100868776),(875,1843405),(876,11179118752074287013902),(877,13688047119174080364604),(878,3416435),(879,3449203),(883,309514329630174497402702397472),(886,100615985512595),(887,4464634531228745654297),(890,626472622171585122908642017474),(891,124258371453066),(893,15503941833),(894,10588976081698453446681),(896,1089975025887764626),(898,1851531),(902,123617277192009961460531234),(903,819742553758810166),(918,684627416971264024),(935,120956950577291),(936,16107421726),(951,16174891181),(953,819735405792378934),(955,837749804301860922),(957,864771402066083904),(958,12953428113),(959,8117522242974715674764),(961,963869287847886934),(963,981864992377716826),(964,1008886590141939808),(966,13651113095330674655303),(968,8486367051903113371681),(970,72846488039968136470396960),(972,1080963972637048849),(974,12987070831177367224352),(975,3357703786016605945871),(976,3039575),(977,15436611648),(979,12214738998),(981,1116992773347090489),(982,133606166577322),(983,309517654212968340240143351840),(984,102816283836555),(985,11806479223652350337056),(986,117269494144196338226946082),(988,16644882552),(989,37782289463144991374442527),(1007,113),(1010,8892326058355685073041),(1033,1026944424931295426),(1055,981883686357368922),(1068,8892344072754194555025),(1070,1080962878159519856),(1074,1414224295265525810),(1076,124806650757288),(1087,1966310),(1088,3383583),(1089,2629919),(1090,1445673074652561430),(1091,1400971),(1092,9150621011629736509529),(1093,10671571083),(1094,1292568831210160160),(1095,10551947470165694996502),(1096,770202407363797126),(1097,1950094376537817120),(1098,1292568830941724704),(1099,3449209),(1100,3088705),(1101,36574286156377732283760672),(1102,8264979067335235330075),(1103,14765744323),(1104,1697874653785276430),(1105,284755528881373903497283764246),(1106,309521583664748077786442694688),(1107,8486484160886587252763),(1108,2892063),(1109,8892294512816187121750),(1110,1896081971361808440),(1111,188022327369750),(1112,36574286084320138245832736),(1113,14765744338),(1114,1933507),(1115,1654855),(1116,15503909066),(1117,12282224787),(1118,13557260427),(1119,1679502),(1120,1049465171377447046),(1121,9335169526510806311126),(1122,10671513742),(1123,86441553801713007995387935),(1124,708131022280062442320593084447),(1125,12766061192959392145434),(1126,846779546229530771),(1127,13288857745),(1128,819754099772031030),(1129,10671562887),(1130,10551947470165694996494),(1131,1008893187613794337),(1132,11437526296992653131814),(1133,11806479192865622130736),(1134,10551974489564368805902),(1135,240188176272918688670088126495),(1136,16107618358),(1137,2629947),(1138,132502762168462),(1139,16926990841650492131688462),(1140,8154325639884241059904),(1141,16980517096),(1142,16980386011),(1143,139104396001482),(1144,19647258394216945615552526),(1145,103912170848314),(1146,79723989368847),(1147,15101141145),(1148,309521584070576447957808676896),(1149,118208171548814),(1150,118208171557017),(1151,139104060121269),(1152,963850593868234838),(1153,7969898772231695442056),(1154,6752269523437428572296),(1155,3514721),(1156,2892097),(1157,74961665921321318558793817),(1158,3449143),(1159,160949132097927575430135726094),(1160,3121473),(1161,3383643),(1162,16926990787607296603275286),(1163,18136064199188363872485390),(1164,1134987379708313724),(1165,837756952268292154),(1166,1139536065151385753),(1167,9335079445721964413122),(1168,139102986444973),(1169,3383607),(1170,36574286084320138514333728),(1171,215421213946507966182341214239),(1172,1445686270402805782),(1173,2810167),(1174,1292563883072208918),(1175,3449175),(1176,1292580927314640918),(1177,26599578080272879938953242),(1178,3383639),(1179,3088727),(1180,10588822942266880737311),(1181,1292563332980850710),(1182,7896026205551691227270),(1183,7121267458605139001480),(1184,9150548936445525671993),(1185,9150593984536427307062),(1186,3416445),(1187,7121289991997713752188),(1188,14315123807345938333762),(1189,1139543211641413819),(1190,16980418748),(1191,111063963148427),(1192,138554572242991),(1193,15436529718),(1194,102815008759955),(1195,29319845722916825407553568),(1196,1896143544348737592),(1197,133606502359210),(1198,120410952949907),(1199,3416411),(1200,1094478076094881962),(1201,1544785255830536218),(1202,15503909006),(1203,14430052494),(1204,12765664863547799822362),(1205,139104395600041),(1206,9187518997880835539030),(1207,108862255530118),(1208,1035945575462789254),(1209,1026944424327315654),(1210,106114684625049),(1211,16108011715),(1212,1026944424797028505),(1213,8486484121853924925523),(1214,8929260079443331440723),(1215,19647110820264355939139598),(1216,130305886830734),(1218,981904030141407378),(1219,106114214731921),(1220,15503335559),(1221,16980516913),(1222,11806208971939372072977),(1223,13688002049638943612954),(1224,3383667),(1225,3039553),(1226,132503567728809),(1227,1116998273120780461),(1228,195),(1229,37783211994006760236449824),(1230,37783211921949166198521888),(1231,3039543),(1232,1080981564823355409),(1233,7651246166),(1234,10134601863),(1235,102816753819802),(1236,12953493657),(1237,8928940286488809095282),(1238,76473450484245344258900156),(1239,972878136973926536),(1240,13872496542762679066649),(1241,9298275992726473170974),(1242,16175169585),(1243,127007955288150),(1244,1135024761694109782),(1245,15503802569),(1246,8053899350),(1247,16710942806),(1248,136905372278929),(1249,8053997654),(1250,13651153631026661179442),(1251,9150449851754151936057),(1252,19647258443765338347929626),(1253,15100985398),(1254,309521584070553912365539541018),(1255,16242229475),(1256,3121467),(1257,10671538311),(1258,15167873163),(1259,14698463374),(1260,1794190),(1261,96718529974000387191210001),(1262,139104396001450),(1263,1666466560019808306),(1264,139102985822269),(1265,139104597450972),(1266,7084261359569871495198),(1267,13651108582383788974135),(1268,102266125508767),(1269,12214599734),(1270,1026944424662810777),(1271,14430060745),(1272,127008626122806),(1273,9150666047630171045977),(1274,73146911988722182323912850),(1275,139104060407989),(1276,11585073225236054728730),(1277,869298644146520118),(1279,132506990731465),(1280,1090003058870198289),(1281,102816753819818),(1282,68312426362018359441178758),(1283,1089991520709730443),(1284,1693488158186602552),(1285,87420973473838),(1286,128106662256808),(1287,1040455769877454919),(1288,1139544860908855483),(1289,131951059542065),(1290,1017900386869174406),(1291,1094495120404332698),(1292,13872496542762007986201),(1293,8412710712439907877058),(1294,9150670557827942875336),(1295,8412728726839155589314),(1296,12765709902292852490266),(1297,113643639274792352479641625),(1298,12953493680),(1299,9150454358654328406168),(1300,1089991518830313607),(1301,1117016417008984216),(1303,139104059367485),(1304,132506990387373),(1305,10671538315),(1306,1794246),(1307,990895283725566097),(1308,819734300642762767),(1309,11437373169657520209951),(1310,10551929440923711389721),(1311,27808651491856696322809878),(1312,1292566082363932698),(1313,873801694353547418),(1314,136905372786864),(1315,8412728726838417309849),(1316,16174096433),(1317,931027632500050764523907579929),(1318,11806461178467179749408),(1319,1269899),(1320,29319845736440270149648410),(1321,19647073926779507122053142),(1322,9298276025712023183453),(1323,14698143886),(1324,1544765462205054998),(1325,102815746965565),(1326,26296202859679909463449626),(1327,16926990841650492131721238),(1328,106115422896282),(1329,1544752266454679566),(1330,26599578134303431016497166),(1331,126458401571018),(1332,126456319918127),(1333,9150670553429560754391),(1334,16980123832),(1335,1697892797673570336),(1336,873796744135131270),(1337,12953542840),(1338,8043645190835213647905),(1339,14429708435),(1340,968361341193633816),(1341,14698029195),(1342,15168397482),(1343,2040048),(1344,3514711),(1345,1843413),(1346,106115422896287),(1347,1062974871553343688),(1348,8357145076113027251948350610014240),(1349,1418702609883824188),(1350,15503941847),(1351,16175087821),(1352,1292583676697788442),(1353,64383048328715367900954771),(1354,139104597278907),(1355,8412679174594709160022),(1356,1966295),(1357,12618009843415447429145),(1358,1026919682631098536),(1359,13318999627365622546498),(1360,36573216146123571549315086),(1361,12617969311018800898073),(1362,849303339624973870246088081440),(1363,13651113095329869389874),(1364,111829918476942290041921591),(1365,118208171483271),(1366,7626953570371634206016490371997718),(1367,11437499272096421175334),(1368,1026944424528675010),(1369,132504104689837),(1370,10552235715936553009183),(1371,139104395952309),(1372,106115490046105),(1373,1302667),(1374,129757943210096),(1375,1139536064882999490),(1376,103),(1377,9335169527061367455961),(1378,11806353092076122865689),(1379,133606770196510),(1380,8929066404872709161106),(1381,824246153117778006),(1382,1089992620221554834),(1383,132504104698001),(1384,139104395731089),(1385,13652184952592550117426),(1386,132506990485703),(1387,132506721984657),(1388,138553901154351),(1389,8486511180284925698087),(1390,1589839395187032124),(1391,10671472779),(1392,100615985438855),(1393,132504104665233),(1394,37783211944481459865616416),(1395,8855121781696299016225),(1396,299610809352780439751368302624),(1397,139104395927753),(1398,8929215044004330766538),(1399,136905372827849),(1400,139104395993289),(1401,85222285762590),(1402,15168282794),(1403,12617969311018801094687),(1404,11806479192865622130720),(1405,11806479192865622065184),(1406,8929070911221921120426),(1407,112711754195080),(1408,16980345005),(1409,132506654679185),(1410,864788446711185552),(1411,1008911880251637793),(1412,44131105699797613446176793),(1413,12550660246),(1414,160949132097932079029763121166),(1415,132506319282349),(1416,9335169527061702738093),(1417,67706930240854047609593887),(1418,10671571089),(1419,9298140900131283918875),(1420,14698463371),(1421,1089970077414260850),(1422,100615985512601),(1423,810742502202261534),(1424,864790096045736000),(1425,36574286124867380446691360),(1426,1085497267736543376),(1427,76473487157030168680571050),(1428,995415378779332754),(1429,9298248963432396005392),(1430,846779544618786955),(1431,13288743051),(1433,6789199049178161004692),(1434,1139544861982597307),(1435,136902151110825),(1436,15100256345),(1437,15436333086),(1438,80274080784414),(1439,8892141388778314014750),(1440,708167595791243854139286085654),(1441,1139547610761617589),(1442,9335174030106943537182),(1443,1139543212044009644),(1444,139104597450940),(1445,139104597450813),(1446,127008291012743),(1447,131956832125014),(1448,9298140884736309698590),(1449,131951998918686),(1450,1139541008456212510),(1451,8892398124748299206850),(1452,139104060145757),(1453,34760011924705551143452694),(1454,9150422813659485626426),(1455,9150404799260976144438),(1456,1008923974476701785),(1457,1117015867252736089),(1458,716156463526002742),(1459,12987052816778924843040),(1460,8929233021562488823895),(1461,869298643206914078),(1462,1026944423790395545),(1463,8892199937224012447774),(1464,127004197142558),(1465,34760233285634986286137366),(1466,7121262966551994310710),(1467,1843419),(1468,1026944424931246233),(1469,972878686729740424),(1470,76473598022154291630325941),(1471,13490184327),(1472,87421443252359),(1473,1116991675178483832),(1474,846818694760842776950768074774),(1475,9298249001915302977622),(1476,1794183),(1477,139104395698349),(1478,15906422955),(1479,132503701921937),(1480,139104395952301),(1481,13651113095330339184727),(1482,132504641413265),(1483,8412728729038313152706),(1484,9298249016208954138736),(1485,120960977551547),(1486,11585046203638290464813),(1487,103367622207080622914215958),(1488,132506721984681),(1489,132506654736553),(1490,132506654875817),(1491,309519770017737215563647942678),(1492,869298644481982494),(1493,126458535788744),(1494,11437499272096421175318),(1495,810742502202212376),(1496,136905372475561),(1497,1974501),(1498,3039519),(1499,963853886832238615),(1500,136354877866031),(1501,1008905284121591904),(1502,7896044219949998620695),(1503,16711950551),(1504,69518842685763405895426071),(1505,1008893188151312417),(1506,132506721984685),(1508,1035926881885814886),(1509,96768634265736),(1510,11437373169657520111647),(1511,87421510344839),(1512,19647258425742143007178777),(1513,126458870366255),(1514,8412670170696741167245),(1515,8486213926217247629345),(1516,139101174341777),(1517,131951596265496),(1518,10551749296938616569873),(1519,122408351372412926619615298),(1520,117661368008790),(1521,139104395567249),(1522,7895922616162319384662),(1523,106665245892767),(1524,7896080265242041040926),(1525,1139541010738053167),(1526,846779546430816403),(1527,12550660241),(1528,963873134997454934),(1529,846761402274291851),(1530,1794063),(1531,12618469225971206258775),(1532,1414224301640867890),(1533,6490985156112635803088851235635232),(1534,14765744275),(1535,10671497355),(1536,139104127549536),(1537,102460152853917130836795426),(1538,136355548954671),(1539,15052993570294253289538),(1540,963817603619627039),(1541,16174915754),(1542,864778000075071521),(1543,9335137994163635945617),(1544,792356585258722879859044245536),(1545,1139543212379472041),(1546,13872964974300141355064),(1547,72846193301954303540723881),(1548,2072801),(1549,596758430023459518457370312736),(1550,136905372541104),(1551,1139531666568159420),(1552,1139531664621772981),(1553,9298140877039728304144),(1554,11584821018158558404634),(1555,86742825904327641916506138),(1556,139104395952316),(1557,206716307021912),(1558,8043744286519219970071),(1559,1468229559589068806),(1560,240186664156269352916145717279),(1561,1967609152768158539089066319929359),(1562,95117487751304),(1563,20106906165920360379722851519379554336),(1564,1139531663614886033),(1565,9731924104),(1568,9298239938639344410715),(1569,6863008500583537827867),(1570,828761847507370120),(1571,1597626),(1572,1139531664151756953),(1573,1008909131271159904),(1574,120409476784306),(1576,126454440779806),(1577,86869069389854),(1578,6752197464743073595422),(1579,113643491624268673533354039),(1580,7896057746693142413398),(1581,74960116241692341310070841),(1582,8264857497636711743584),(1583,111829881506892948957519927),(1584,8744535893397986181256),(1585,126456722620463),(1586,1117016417008943256),(1587,1026919682966642856),(1588,1049464069583937707),(1589,7084198295981418356761),(1590,1139535513248047272),(1591,9335137993614752719025),(1592,1080944184179867695),(1593,106115422855313),(1594,131956428505135),(1595,864774697848676383),(1596,711652310518341665),(1597,7084387477404552478753),(1598,7895891089862395871265),(1599,810742502202146832),(1600,284753715345052498618726211606),(1601,708166385832406592823859871770),(1602,136902151053457),(1603,711652313672720417),(1604,8486186877131357364311),(1605,76170370100764090078830625),(1607,12282224775),(1608,1540309143792574486),(1609,981890834323800154),(1610,1966263),(1611,133057014022191),(1612,15436824666),(1613,12765561280206010277919),(1614,1187979),(1615,1026941125121343627),(1616,58639839069354975732777094),(1617,1008911879848984609),(1618,27808651527885493341773846),(1619,9335169527061703049402),(1620,5829855710171921367057),(1621,58034269170230913495998497),(1622,1080951332146298992),(1623,905307647472943244),(1624,4543737650481146651058823999266847),(1625,8265123235304366096417),(1626,16711688373),(1628,878307482668359705),(1629,8892199938322919243792),(1630,74962293182703810289180872),(1631,132504104640657),(1632,1026944424931246153),(1633,96723215973969593341706272),(1634,72846045642424522435133473),(1635,15101255833),(1637,9150593953745940783137),(1638,8264961087019841667105),(1639,74962256122560483807133840),(1640,1085491220087062704),(1642,8928940284290255675506),(1643,995380739531980936),(1644,626466576804455115991618273420),(1645,8928940288138948984946),(1647,73147133340642768206307442),(1649,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6340a08cd50321 0x6640d187670e4a 0xb601680f90e8e 0x1eda07cccdf06bd) (w 0xabe43982598ac2 0x136601684e710a1 0xaba2d5c2d109cd 0xb442884e910b2)) (q (w 0x98416845ad903e 0x2dfc034868e8edb 0xecc3b68b1b01ae 0x21cc2b284d91026) (w 0x214440f88610fbe 0x1c940ca8767005a 0x214427487470b5a 0x204c27344d9805a))) (q (q (w 0x23dc40f88610b5b 0x13643b6c02d10a2 0x13940b3812a89b3 0x55e0ab87b090b3) (w 0x204c27483b3119d 0xb4428881f10c2 0x68439281970ece 0x1364400876d0e8e)) (q (w 0xb6016885109ce 0x1fda26cc54f0c79 0x65439a463d86e6 0x165449b8a188edb) (w 0x257c24947b1973e 0x41c3bd49378d3a 0x24c40c249838216 0x28b6495844c93fb)))) (q (q (q (w 0x17f2598c4050931 0x263c5544bc7854a 0x30f65a28768931f 0x2bf2353c6a70931) (w 0x39c3df4c3f9406 0x1eac4e34c4f8e6a 0xab626782ac8f57 0x13924e3c271057d)) (q (w 0x27fc48f4c8d89a6 0x23522fac4e30bea 0x17e2353c13f0d4e 0x14bc2eb8573157e) (w 0x14be47586471766 0x14bc2fcc54f1169 0x38c0cb8a528a5f 0x2f460cb8bd0996f))) (q (q (w 0x82a551c4671545 0x16c1ea83c30d2a 0xc1464d84990436 0x1b8430a86ab0612) (w 0x86e09f85870dc6 0x2fa21e1c3cb094d 0x2fb21eac8091812 0x8a24cc90117e2)) (q (w 0xcb45674695809a 0x139a5f6c68117d3 0x6944158cc999a2 0x33465f687f51012) (w 0x2e045ff89551201 0x334c604875a99a7 0x1fd43408cd10e76 0xf543fa4c0997da))))) (q (q (q (q (w 0x3024455833117da 0xd721eac4070d02 0x7e40524bed865a 0x334601880a09813) (w 0x6743ad84dd17c9 0xf544158c7d0e32 0x8c196831297cb 0x24040308063163a)) (q (w 0x6743ad864317ca 0x31f438c81a70fea 0x2ae25f2c3d51056 0xac011893f02ca) (w 0x3ec0c68191028a 0x6743fa875b17ca 0x1c6441581a718fa 0x944273402b87aa))) (q (q (w 0x94601584e90056 0x1a540a28bcf0705 0x6843fa81950eb6 0xf5438c82510e76) (w 0x319c5f8831284a3 0x1340118251105e 0xe0e1ae835b03f2 0x1d6c0c680d70221)) (q (w 0xba439d819517e2 0xf5438c835b0706 0xcb4026802304a2 0x1cea128c04d0046) (w 0x9443fa81a1084e 0x20241ea87190056 0x2c74011402b905e 0x3ec047890084a3)))) (q (q (q (w 0x9444aa818d031e 0x9440a2868084a3 0x114080890484a3 0x249410389b88707) (w 0xb1417a845d106e 0x81e01581290256 0x80c04f85311425 0xd441628941048e)) (q (w 0x5fc4408675069e 0x81c07080370062 0x1fd43c180450706 0xce4198816502d2) (w 0xac18c832d066a 0xde5f881350eb6 0x1d4123847b17f5 0x20e40bd805f014a))) (q (q (w 0x20ac270879d0952 0x2024099845d13da 0xdc0a88829105e 0x2fc40188045038e) (w 0x5fc44086b10cea 0x4d4128875b01c2 0x1a0453987f50056 0x14cc2968b4e80bf)) (q (w 0xe45f88045077e 0xfaa0b2c12317e2 0x17fc41c8a210782 0xe244c0862f12be) (w 0x48c272882b02ca 0x17c06d816302ce 0x544414882f1012 0x2fc401c8031006e)))))) (q (q (q (q (q (w 0x1d6c34080e102fe 0x17e015813504a2 0xd4c48a823b0009 0x17c16282ef0fea) (w 0x3840bf88810cea 0x4d4128875b0056 0x15ec419405f8f8a 0x7fc3d485610247)) (q (w 0x1e7454b416583f2 0xac417880908ba 0x1c3460342038d62 0xd3c41b846908d6) (w 0xb1417a879d1442 0x80c42c81311056 0x22044af86750d62 0x201c3c0882d0c5e))) (q (q (w 0x54441481350056 0x1a045f8804503ca 0x17ca103c7f500be 0x6fc19283510442) (w 0x19f44a286090532 0x288435d86b300aa 0x139c415879d095e 0x59c22e82031226)) (q (w 0x3a40b281290262 0x1fd4103818102fe 0xac4038781105a 0x5c09a82510eb6) (w 0x2fc402281e50f8a 0x1a040a8882900be 0x81e1778a7282cb 0xecc55f8c1f0919)))) (q (q (q (w 0xac641800487ab 0xf540b1812a87d7 0xec1f58427013e 0x20bc404818100f6) (w 0xdc09a875b0056 0x1a045f8804504a2 0x7d617a81f503f2 0xac1a982550245)) (q (w 0x29c38c41238fea 0x117409581630246 0x87c193829b0ba6 0x225c33a834f06a6) (w 0x20dc0fa86311102 0xb140fc81ff05ea 0xbec0158781105a 0x17c5f8804503ca))) (q (q (w 0x81c0b288390fea 0x15644d041238d02 0x2024244847b1056 0x25042e941f5905e) (w 0x1c640fac1f5106e 0x60431888970116 0x4d43ad802b00f6 0x17f42c9813108ba)) (q (w 0x48c09481670bfe 0x20e45f8804500be 0x94401b820702ca 0x1ba40fa42558d02) (w 0x22041f541f588ba 0x4c409a871903ea 0x59c2fe85930bfe 0x11402f81230252))))) (q (q (q (q (w 0x20e4128803717e2 0x284340820702ca 0x48c094816304aa 0x1a045f8804500be) (w 0x58c6308782808b 0xaa417b405f81b2 0x8bc05341238bc6 0x59606c81630f06)) (q (w 0x18c441b89411159 0x3841f4817f0916 0x10e409181650252 0xac41788090b26) (w 0x224a0b2c45d026a 0x11ec35d82471282 0x5ac26b84e1014e 0x20240b285fd0952))) (q (q (w 0x2fc4021802b105e 0x59622e87f51056 0x10240f3857f0571 0xb1434c860706a6) (w 0x41ee8423064a 0xa642f9805f0252 0x38407480550bda 0x125c33e894500f6)) (q (w 0x1aec359818102fe 0x294444089231226 0x20e425782030f3a 0x1e04416845d02ca) (w 0x4d43ad802b100e 0xdc00b81511052 0x10c02287c504a2 0x109c415868117e2)))) (q (q (q (w 0x15243fa882f1012 0x38402f812a8003 0xac0c0817f00f6 0xc40954017826a) (w 0x10c05380a502c6 0x17a0fac24702cb 0xb1409881330062 0x220433a81f506a6)) (q (w 0x1d6c0158001002e 0x2fc4021804504a2 0x602000c7f50d02 0xd4c33a888111ea) (w 0x58c6688131058a 0x2fc402181350056 0x3844428352802f 0x5c099812b058a))) (q (q (w 0x2fc402181350056 0x20e4483879c802f 0x48c1a985fb0cf6 0x11743fa802b058a) (w 0x20e40b585fe80bf 0x5fc44082030142 0x1d6c01580e10062 0xdc0a88829026a)) (q (w 0x1a045f8804304a2 0xb2c303416b8002 0x19f402a835307ba 0xc8c0c0817f1442) (w 0x255c44089130d76 0x20e425782030f3a 0x59c3c185ff042e 0x17c0b5812901b2))))))) (q (q (q (q (q (q (w 0x1e04416801708ba 0x4d43ad802b100e 0x94401b81511052 0x2fc402180450f8a) (w 0x2024213882b0d02 0x5e00087f5105e 0x2fc40218163014d 0x175441b405f848e)) (q (w 0x1d4303847b03da 0xa6404f83dd064a 0x225c03d8055069e 0x5fc510867d128a) (w 0x1aec35986b50302 0x80c3ce88811226 0x48c2fd8839095e 0x11740b58129058a))) (q (q (w 0xac4038781105a 0x54441481350eb6 0x20ac5f880430f8a 0x91c4178809084e) (w 0x1fd4000801700be 0x1a041288037008a 0x2fc400b824702ca 0x26a43c140018d02)) (q (w 0x602280010efa 0x5e4178809084d 0x60201bc263080d 0xcd462c4045912a) (w 0x11a42ca865880ab 0x1954270827708d6 0xc9c303860d0952 0xc64148821f02ea)))) (q (q (q (w 0x251433a86b1069e 0x44c31788810152 0x20dc0c188e712fe 0xb1417a80e10062) (w 0x1e0441681330256 0xbec3e2802b100e 0x8c10387f503ca 0x29a02fc07b0eb6)) (q (w 0x4c4037816583f2 0x34440481130382 0x20ac024800100be 0xefc5ea4167802e) (w 0x7e40ff80a702d7 0x59c01880350262 0x20bc404805f01b6 0x402480171056))) (q (q (w 0x4a406d848c80bf 0x22820b3c1ff0772 0x14840b385d501c2 0x11ec41b89410af6) (w 0xac417880915fe 0x8c1038049002e 0x1d6c02f845d00f6 0x2504015856e82cf)) (q (w 0x202403a847b106e 0x8c10387f5105e 0x59c419805f08ba 0xde01b8049014e) (w 0x11ec41b89410add 0x20bc40480a100ea 0x81c3fa80490056 0x28202fc0370046))))) (q (q (q (q (w 0x344089803902d6 0x17c099813101b6 0x20bc40481f903fa 0x12405280370092) (w 0x22ac052405f806e 0x1240e4805f1066 0x3024099405f806e 0x17c22e80370092)) (q (w 0x5ae01c83be82cf 0x1d409881c10712 0x2840fc81fd00de 0x59c06d80d1014a) (w 0x202401b805f08ba 0xde1288049105e 0x1b41ef8caf0711 0x36c0688901041e))) (q (q (w 0x2024039817102ee 0x8c01b8055105e 0x15dc052405f8002 0x1b6254845d09c2) (w 0x3640b8806f0931 0xdc02a80010f06 0x1e0a02fc05f0046 0x40b88073134e)) (q (w 0x59e011803700aa 0x29cc3fa894100d9 0x1e0c219816716f6 0x5d40b883e700e6) (w 0x154415802b1012 0x5c0008023006e 0x1e0a036c05f0086 0xdc03680d9186a)))) (q (q (q (w 0x95a02fc05f0086 0x194c1fb806d8476 0x79c0df86390d0e 0xd4c1a782bd043e) (w 0x2504270846b08d2 0xa3421987f5106e 0x26404b878306ba 0x5c425483e700e6)) (q (w 0x243433a86b102ea 0x44c318888101a2 0x384018818317e2 0x201c3c0882d1012) (w 0x20ac3e280950056 0x154669875b002e 0x17c03d8023006e 0x15bc03688d882cf))) (q (q (w 0x1954329859504ee 0x7b43038639064e 0x60c2ea821f01d2 0x148c44b8353069e) (w 0x1aec35a867d0c6e 0x20dc3fa84e11646 0x10cc174845d058a 0x1e0c0958129051a)) (q (w 0x12a41f38073012e 0x20b4404817502e2 0x1f1404a802b0f02 0x1d6c00b882b05f6) (w 0x8c01b805519a6 0x5e0b3805f00f6 0x3440458b2d1201 0x15402f8001002e)))))) (q (q (q (q (q (w 0x1e0a000c023006e 0x186200bc3290656 0x14144de403783da 0x91c290889a80ab) (w 0x15d202fc5790aea 0x334419406d8a2a 0x20ca0b3c9cf063e 0x1b64e7831f00da)) (q (w 0x8c29d8c3f06b5 0x1b6011832d00da 0xac1678b871335 0x15244db81bf9072) (w 0x79e18c87f5139e 0x1541678b8700bd 0x1fd44e7802b03ce 0x17c29d8afc83cf))) (q (q (w 0x1fd401582cf170e 0x20cc0b3806d03ce 0x15401187c5063e 0xc7c4b64055939e) (w 0x7340e48267139e 0x19e20f3c06d00aa 0x2e1c4ed857b12b2 0x99c0f388371282)) (q (w 0x1ea43e2802b0e32 0x1fd40b3831f1066 0x1540e681c900da 0x79e28b83ec80ab) (w 0x12a422e84e316c1 0x251444b85ed0ba6 0x91c1a986770cf2 0x14e400081e70af6)))) (q (q (q (w 0x25045c3805f0a92 0xc7c419802b106e 0x1fd40b38839139e 0x273c2db805500da) (w 0x12bc5cd882880ab 0x178428f406d8952 0x54c50a83f082cf 0x9ec06383110a7a)) (q (w 0x1c140b3839d1202 0x2b5c1308783002e 0x15ec2ba822f00aa 0x31e011831f1066) (w 0x20ac03684af17c1 0x174c254845d09c6 0x19e44a288970bda 0x2e1c4a083530cee))) (q (q (w 0x20e40158023106e 0x31c2db806d8fea 0x91c2b1883111d6 0x20cc2ba857b0a92) (w 0x17ea063c7a9063e 0x17c2c98b87066e 0x2f9c10441e78056 0x8ec38c82bd0002)) (q (w 0x19f4291806d13b6 0x6fc2e883190de6 0x79c2a4854f170e 0x202401187f51282) (w 0x14843d487c50056 0x31c29388370a56 0xd72000c31f1066 0x20cc063852b002e))))) (q (q (q (q (w 0x2cd2036c023063e 0x9ec46641bf8b52 0xd6a0fac4c11202 0x20aa101c023134e) (w 0x288424b85cf1672 0x18bc318895f112e 0x7d410181351906 0xf041e583cf1052)) (q (w 0x14843d4802b0a7e 0x20dc5c38839002e 0x96c3c181bf0a4e 0x1b42b982650a56) (w 0x20cc02a80c70002 0x2a1a000c023063e 0x154417806d0ae6 0xc7c41980c70a52))) (q (q (w 0x2d5c0f340178002 0x400b87f51282 0x8c2958527106e 0x31c18f88331012) (w 0x23fa000c7a90c9e 0x26541ac40178a9e 0x158c4d1402384c2 0x14000857d00ab)) (q (w 0x2eb42e68aa88003 0x1ab429180f115ee 0x101435486df125e 0x287429c862c80db) (w 0x13cc35e84fd06e2 0x19d43748a4a818f 0x79e29e8578837f 0xd741ad81f918cd)))) (q (q (q (w 0x80e387818c83eb 0x2522107cb650319 0x88a10fc3f907fa 0x9561f883f30766) (w 0xd3a12bc319122d 0x954274428d910a 0x137c20289368523 0x1134616875c85eb)) (q (w 0xb3c3ec431f89be 0x24cc3e943238fda 0xa4427343378ece 0x145c2a143bf811a) (w 0x1d9c016840c87ab 0x4fc3f443e78fa6 0x31dc3fc43e99086 0x55c10989f487d7))) (q (q (w 0x84e1cb851e82af 0x17621cbc92b1759 0x16242c78b350a76 0x2d1c112864687ef) (w 0x16dc43c422593ba 0x96c1308b1a880f 0x7e41548b1a8813 0x191a211c35d06b6)) (q (w 0x269c0fa443992d6 0x51419c831314da 0x122e1668b0c88d7 0x7d224cc6bd0a81) (w 0x16227ec35b053a 0x286a28ac2cd032e 0xeee094812d0776 0x1552293c2471825)))))))) (q (q (q (q (q (q (q (w 0x1032240c481090e 0x25da243c0f11262 0x6643a1452b8bf2 0xfaa296c763109a) (w 0x1cfc3af83eb832e 0x24442b44533981a 0x18f43fa454186a2 0x155635f884e8a87)) (q (w 0x212a2bbcb510ebd 0x27c583458f81fa 0x1d8c36687208b9b 0x12bc65245d98ffa) (w 0x32fc5e145e1880a 0x17e6073844c8bc7 0x1a140ee461988ca 0x146c063462d8cae))) (q (q (w 0xdf454783c707da 0xdac1b683f4818f 0x12765d9849c8c73 0x18f664d857f0ad1) (w 0x199c4af8945060a 0x12bc46a813f0c5e 0x195e0e68b268ca7 0x19660ae815f0d1d)) (q (w 0x13320c9c0910325 0x2cbc4b746858116 0x1a660808c548d2b 0x251a1f5c11507d5) (w 0x65c24546bd865a 0x1b365d98a1c8917 0x32f238cc439181d 0x6b42ae437d86fa)))) (q (q (q (w 0xde27b8036835b 0x1a52240c4890901 0xd9c05b44898006 0xc7e221831e816f) (w 0x17d20abc00b02ad 0xd2c1ed44f78a06 0xf6e04683f08697 0xdf2035c5cb00d5)) (q (w 0x22340c0437d870a 0x1a1c2c07d049a 0x322281c2ef05d2 0xcbc1888a1107ee) (w 0xfde4f287528193 0x7d2287c50f03b9 0x2534171455d9352 0xa6431d42e3865e))) (q (q (w 0x31ec3f145f58496 0x15e463485748c77 0x1fb234acaf50aa2 0x289a39dc73305b6) (w 0x1840b04781865a 0xa3e14780b48f07 0x1da23d4cccb1005 0xc8c3de47c587ee)) (q (w 0x1ffc16788748647 0xb3c57c47f58fa2 0x1743c181789013 0x129456684a680bb) (w 0x20a64d48bc282f3 0x1b123d7c31d0f5d 0x1ec4fe46c58cfe 0x20ae1f6838b07e2))))) (q (q (q (q (w 0x109a417c3cd193d 0xa0c3f048379766 0x1dd43ed87eb0fc6 0x1f3c07887629073) (w 0x10de21b848290b3 0x1da2241c0430255 0x2ac2442c72b05b6 0x101437746d78dae)) (q (w 0x224e2e18000911b 0x1d863b087591025 0xd5a44ac5b90001 0xb3c02f489b85d2) (w 0x4c4153812a9143 0x73c5d9826a854f 0x2a440bf41cb8396 0x22ae23381be84d7))) (q (q (w 0x199c4fc89e11551 0xd0c51348ad8dba 0xb343fb48cd809a 0x310c3e348f58e7a) (w 0x1da4233872a9203 0x77433f861e920b 0x1094149803f019e 0x2e431381190236)) (q (w 0x119c0c18aa10c62 0x74313811a83bb 0x1640c181dd0c62 0x76169846701c6) (w 0x1c1a0eec2a9178d 0x1c7c5838197148e 0xa4e38487150e2e 0x1d7a212cc1d0711)))) (q (q (q (w 0xe22384c7c914ba 0x2b22d9c6830b66 0x13cc2a34683875a 0xc1e54583069223) (w 0x245e323843904cd 0x1dea492c5bd0f45 0x2582495c18d0282 0x109c3b649378652)) (q (w 0x1db63fd87f30e2a 0x1c1c38b871f084d 0x66e3b681970336 0x1b464d4717960e) (w 0x1654554476d880a 0x22407d818a8ff7 0x51c5e78a56927f 0x13464785329283))) (q (q (w 0x1342e287a2928f 0x2566217812a92ab 0x258629b83b909d1 0x2c94003853d1405) (w 0x25ae1c983ed161e 0x1344b585bb0a6d 0x7fc27f85c1139e 0x16ec29a496b8b8a)) (q (w 0x14d62e281ff12d6 0x20f442f8b931059 0x305a27ac4fb09ea 0x15cc16182791506) (w 0xfcc59280310066 0x2a3c27f8009009a 0x273c29a887f161e 0x21c2019c5c10b8a)))))) (q (q (q (q (q (w 0xa0c25484af09b2 0x21b4437884d08c6 0x9e642088150f16 0x2e2443f85bb0ac6) (w 0x235c00285c10b8a 0x1714327803312aa 0x80401d4033800a 0x4245bf853703ee)) (q (w 0x17142dd80330122 0x2a8441b87428067 0x21bc4be827900fa 0x7de2b187630e42) (w 0x193a100ca830b99 0x7f4647820103ee 0xd401785370712 0x1403c80330726))) (q (q (w 0x21fc2dd8a8f161e 0x2e240018009009a 0x13fc2e085c5139e 0x1346478b06805f) (w 0xd601889a48067 0x17042b182791061 0x2a84213874283ef 0x21bc4be876300fa)) (q (w 0x158c0fb87211062 0x32a414941fd8b82 0xcc27484270336 0xf842dd8c8f03fa) (w 0x11042bd81cb0aea 0x2554004804d000a 0x325401785c51712 0x1d240cb8768805f)))) (q (q (q (w 0xe2c4678c508337 0x72e20284df1546 0xa040e58935037d 0x251c5b186710c9e) (w 0x25543078b89005e 0x22c2668c648397 0x72c5dc41fd805e 0x1704002887f03fa)) (q (w 0x21343c881f68397 0xbc5c0804d0ac6 0x20dc0e580051712 0x171443f81cb0012) (w 0x220c44741cb8b76 0x2c5c51e41f795f2 0x21020fec74b0ed6 0x80656c87630f76))) (q (q (w 0x123213cc2e11889 0xb9c01d80db0726 0x30d400381df0706 0x171c647858f04f2) (w 0x134019808b0086 0x5da019c1010b76 0xee03b823507ca 0x251a03bc43512b1)) (q (w 0x3041e140338066 0x19f45444177818a 0x27120efc6a3126a 0x16c433a84451322) (w 0x9e64848af8846b 0x42c53c81a30029 0x1dbc10a4107820e 0x213210acc0b078e))))) (q (q (q (q (w 0x16ec35c42939912 0xb8608581908587 0x2952173c46d1149 0x147a1c1c4a9156e) (w 0x27fc1c9c3ed0a72 0xe241f0c5290722 0x158c4368a831816 0x13a4273825507f6)) (q (w 0xa021f2c81f10c2 0xa741ad43fb974a 0x134144c7010512 0x54c061818c853b) (w 0x16dc1404153853a 0x338c02c8746853b 0x1024559835f058a 0x1343e9856110e6))) (q (q (w 0x1edc392802d00fa 0x9ec0a9876704da 0x12366398ce282a7 0xa2e246843d0515) (w 0x1e0207cc43d01f1 0x31cc0268b1b05e2 0x2fc0a9828b01f2 0x13414480c304f6)) (q (w 0x30e369835a817f 0x21cc07cc40906bd 0xcac1948ce304b2 0x54c2ae830e82a7) (w 0x336a0a9c0bf10c2 0xa260c6818f011e 0x7d2145c29d0f6d 0x123c1ae429d85d6)))) (q (q (q (w 0x9942b1886d1606 0x9dc01f862c85d7 0x112c22681d90172 0xaf415d859b0236) (w 0x2c8c3158523126a 0x21e435d86b105a6 0x2da407385b709c2 0x1f4c2b1805510da)) (q (w 0x21443a382fb009a 0xcbc2118b48807f 0xbac392803f10f6 0xabc55987b702a6) (w 0xcb42118a94807f 0xfc25484af10f6 0xabc559884510a2 0x27fc1c88b8c807f))) (q (q (w 0x21b414e85c318ca 0x10241f285630652 0x218427384e905a2 0x54c02687b7103e) (w 0x2a1464340b9855e 0xbac05c8851007e 0xabc0a980bf0f6e 0x123c1fd87b6807f)) (q (w 0x2e615780bf0622 0xfc05c8b890cb1 0x20d400e8336807f 0x2e5c43c802d0e8e) (w 0x16dc273883708ba 0x158c439886d09d2 0x1f4c40f88610ac2 0x1d9c09f876700fa))))))) (q (q (q (q (q (q (w 0x763928845009a 0x15944f483e50b55 0x207c2b0887309d2 0xfc3f5801d009a) (w 0x1f94439401d8f6e 0x7427484e70ac2 0x2c6a00ec7b7103e 0x15e45818553144a)) (q (w 0x158c439886d04ca 0x33465340b98ac2 0x158c439886d0b4e 0x2fe01f87b70ac2) (w 0xe9c28786c50a49 0x186415e82e703b2 0x118c07382d305ba 0x24d435d85230c56))) (q (q (w 0x54e2578b670d62 0x3e643989a901f1 0x338c2ea85211789 0x54c3a380f9058a) (w 0x118c5b386b5112e 0x21b439285b710f2 0x15842b180b910e6 0x1edc05f887b095e)) (q (w 0x2144422804d0fa6 0xb8200ec02d003a 0x170c43640b98122 0x1edc00e88350ac6) (w 0x273c28d8a34803b 0x7600e803f0bee 0xdd41d380b31069 0xdc1e588b90d2e)))) (q (q (q (w 0x92c14d886d0c0e 0x158c2e985d50492 0x24d444b8353158a 0x1aec35886b50cfa) (w 0x6943db885f0f26 0x7440082db0922 0x17c201fc25908da 0x12a4059c3cb1712)) (q (w 0x69453d803f09c2 0x1d1c236801d1002 0xfc1458878807f 0x2fe2e18834807f) (w 0x3e65b4846d1385 0x33a14dc4db0e8e 0x166408d811d0156 0x174c31080370762))) (q (q (w 0xa642fa82db05ce 0x191c522887b10f2 0x217c3c982470492 0x14142b388450f6e) (w 0x251435d862b0cfa 0x138435a88970d66 0xde00e8801034a 0xd4c14cc2db080d)) (q (w 0x138435d867d006e 0xde00e8801034a 0x12bc43d8ab70e31 0x211443080370952) (w 0x1edc64b87b70502 0xfc3a384db01f2 0x7414c8800806f 0xfe3db856310da))))) (q (q (q (q (w 0x17542148a9f09dd 0x13842db88790ba6 0x19e433d8897120e 0xff414d803f131a) (w 0x69442f881d07f2 0x1c9400e88010e8e 0x1edc2b1886d006e 0x1a2431180ce81f3)) (q (w 0x46c08e842b0156 0xfe41fe829b09c2 0xf40de885f103a 0x19ec48386790c4e) (w 0xb5c0d28725131a 0x1edc3a3803701f2 0x15201bc01d1002 0xf63a387b708ce))) (q (q (w 0x1c343658cc109dd 0x217c3c984a90be6 0x20043db881f10c2 0xe441c94055803a) (w 0x1f4c1c585f88157 0xfb207cc5c50a3e 0x20d407c85390a36 0x158c436805514d6)) (q (w 0x251433a893510c2 0x153c43d85490cee 0x15ec0f981e50f2a 0x19e444b85d50a42) (w 0x20043a381a1131a 0x21e401e87b7003a 0x15ec133803710a2 0x17543ca85210aa6)))) (q (q (q (w 0x225c1458879007a 0x6843db898d0cf2 0x7440087470e4a 0x1edc64b8747007e) (w 0x3942e38834807b 0x1ec245897f0fa6 0xb427484e704aa 0x21841df87671002)) (q (w 0x214401e801d0e8e 0x207c664403d806e 0xf4123803710a2 0x21e201bc7b7192e) (w 0xb343e982db0b76 0x744008747006e 0x218440f8427006f 0xfe0b78132807b))) (q (q (w 0x3c402ac5c50fa5 0x158c43685c3106a 0x108420540e58f6e 0x118c2258b670f3a) (w 0x19d435887b31806 0x21ec3188881125e 0x2914323818310f2 0x1e4c123823d01ca)) (q (w 0x2004016885110be 0x170c41a80a9003a 0x21b464e89890d1e 0x96443987b70ac6) (w 0x2cc42240e5807a 0xb45b3879d0952 0x2ce01e885108c6 0x19f41a982cf00a9)))))) (q (q (q (q (q (w 0x200401680b30d76 0x32742e18835003a 0xb14069812c80ab 0x153c12e87951636) (w 0x21ec32384391186 0x74400802d00aa 0x20d4428887908c6 0x32744c4868f0b86)) (q (w 0x25fa02ac037007a 0x3dc3e982cf1866 0xa2c43c805501c2 0x1a3c2e1883501ca) (w 0x158c4368c9d1312 0x200401688510f6e 0x21cc01b803d003a 0x2ac13f405584b2))) (q (q (w 0x293c4e785170a3a 0x224404985470a8a 0x27641e58b89146a 0x2ae02a817d10c2) (w 0x1b9c41c8a5b12ad 0x118c2a7887b095e 0x24c4488835073e 0x214422083f11172)) (q (w 0x21e4422824d02fa 0x21b42b088730b6e 0x15439280ab0ac6 0x1edc400803d005a) (w 0x32841f340d3803a 0x20e44ab86370632 0x1e7425786e70d76 0x9340be8851103e)))) (q (q (q (w 0x2ac2b1884500fa 0xf401680550e4a 0x3963db801d1002 0x3de48b8b8b1621) (w 0x1aec017863707cd 0x20d423180b301ca 0x21e403e817d10a2 0x3dc43d87bb0fd6)) (q (w 0x21cc2b1886d0b6e 0x34c1e788450ac2 0xb402a87250156 0x1edc00e8801007a) (w 0x1edc2b1886d0b86 0x34e1e08a20805f 0x1a3c317844112be 0x53409a814917ba))) (q (q (w 0x21ec3dd87eb005e 0x16dc422885101ee 0x158c436856110e6 0xb402a87250156) (w 0x743db8801007a 0x2ffc66d89aa805f 0xbc3b380371702 0x1fac0a2828880ab)) (q (w 0xdc00e8801063a 0x2fa01bc02f0ece 0x16dc55d88790166 0xbc3b3856310da) (w 0xdc1a8867b120e 0x1edc00e8801005a 0x1edc02a8725049a 0x21ea017c01d1002))))) (q (q (q (q (w 0x1584439802f1316 0x315c3e940378f6e 0x17144d1852110f2 0x225c43688eb0b6e) (w 0xdc1a886790ac6 0x21443db856110e6 0xf400e8801005a 0x3da016c02f10f6)) (q (w 0x28044758b490bae 0xb418c80550e4a 0xf4428802f10f6 0xb4c15e401d803a) (w 0x153432586d0805b 0x119c2fc402f8416 0xf4c11084f8806f 0x1561678c30807b))) (q (q (w 0x2ae318892f1921 0x2ce156841709d1 0x2ca05fc4f71691 0xf5c01740b38b6e) (w 0x1ebc24b821d00b6 0xbe57d86751226 0x1d1202dc37d14d5 0x22e43a1805b0abe)) (q (w 0x1ce450f8477078e 0x396274805b8e82 0x1cba07bc5bf0039 0x50458a40f98ac2) (w 0x1d0c64e89890e5a 0x7208ec72f0ac6 0x12b44a4414d8b7a 0x47463c41bd8956)))) (q (q (q (w 0x1cb208ec14b0e7e 0x7ce5ff8aab14ee 0x82e0a283391485 0x8761c4838f119d) (w 0xc0a110c5b50039 0x8de1388aaf046e 0x1d1212ccc85175d 0xa06567826781f2)) (q (w 0x1d12144c11d0e6a 0x97c0ff80f90af6 0xd7c19d833f175e 0xcfc19d8baf04be) (w 0x3e608e87350512 0x257452b808f0e59 0x3e607c8bc31282 0x97e02682110cad))) (q (q (w 0x8bc187858b0bf5 0xcbc4a6835d03ea 0x214a117c25f039a 0x97e3b48727033a) (w 0x333a144c5a714fd 0x158c3e7428b809a 0xa6e00b8a268533 0x3262d1827d0191)) (q (w 0x9f63a280e70fa1 0xd640ff801705c5 0x7fe197826515ae 0x1724064802305c5) (w 0x21fc117832f009a 0x253423540238512 0x12a44a540c9865e 0x1ac41ff84e10fa2))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c51c81831102 0x2d7c38881a30192 0xa2402687310002 0xa740ff88e0853b) (w 0x23820ffc04d045e 0x1f243e1849d009a 0x9a20ffc04d03fe 0x1341ad8a27002e)) (q (w 0x38410484bd065e 0x7fe026828903fe 0x245414081991801 0x2afa134c35b058a) (w 0xdac28c81b50426 0x52413481d507da 0x2534064820916aa 0xa2c00281ff0046))) (q (q (w 0x14f429d8135002e 0x23fc50189a700ce 0x13451382a91422 0x5e197835b0512) (w 0x289c15484d31421 0xa24197835b009a 0xcbc11780c3002e 0x8e07180e4802f)) (q (w 0x9844ba40678412 0x8e0118bb68187 0x117423b83730001 0x3962c4801c8193) (w 0x7fe59883c11055 0x84e47b876109cd 0x8be073811d189d 0x1cb2134c11d0e69)))) (q (q (q (w 0x155c58f42898346 0x4fc18e8304853b 0xb464ad801c855f 0x7216bc4150039) (w 0x168c00e42dd8b82 0xb8e2c8801c85c3 0x72173c4f10039 0x163400e4285850a)) (q (w 0xbc62d0801c85d7 0x107a195c57d0835 0x15f42e4432f8afa 0xd6650b801c866f) (w 0x721bac57d139d 0x15f4576437d8996 0xa8e151801c871f 0x2b0a1c9c57d0791))) (q (q (w 0x15f420e43a78afa 0xf1e2be8b2a877f 0x2e621e4c57d1621 0x1eb400e43d78afa) (w 0xf9e563801c87cb 0xd021fcc57d15f9 0x15f406543418afa 0xfee2be8ca68197)) (q (w 0x281a203c57d1451 0x15f415644098afa 0x55e2be8156855b 0x1202205c57d1591) (w 0x15f40bc44158afa 0x106e49b801c82f3 0x13d200ec9250039 0x15f4059441d8afa))))) (q (q (q (q (w 0x107e0d28c6a8167 0x2df2210c1410319 0x7442ff85fd0ab2 0x20ec231884683a3) (w 0xc0c4e885ee8847 0x10ae49d81848853 0x317221ec1a50239 0x2d9410144819556)) (q (w 0xd0c51b82308407 0x28f420286fc891b 0x116c1df80f6891f 0x116e2678506877f) (w 0x1efc64289fb06b9 0x1f3455f4491834a 0xe4446744978f86 0x2b3c3e8855f0f9e))) (q (q (w 0x1d4c3df87110686 0x125c0cc81a50346 0x2dd21c8c73113d6 0x8c41af835b067a) (w 0x197c3cc449797b2 0x69c3df8a6d0462 0x132e26987c90722 0x133649f808919ad)) (q (w 0x62c050806f16c9 0x133c042820e899f 0x2afc02584cd0e1e 0x2f2a107c7cd0f86) (w 0xd6c174823116ea 0x83c66687bf0686 0x134c26587110096 0x1f0c3e68391157e)))) (q (q (q (w 0x2dd40938bca841f 0xd6c174848d0462 0x83c66687bf0686 0xe463e187cd123a) (w 0x4a42fe81f90245 0x58c0b48b650906 0x284267806f0e1e 0x80a091c497014a)) (q (w 0x48e09180850112 0x1c3c61c8c4911a1 0xe4409180430092 0x30845ba4123841e) (w 0x80e1a18a6d06ba 0x80c3df81a50bbd 0x48e0918731041e 0x68c39889210461))) (q (q (w 0x83c53684e70f92 0x177a101c1230e22 0x80c1c8c7bf034e 0x48e0918711041e) (w 0x13aa101cb75014d 0x2dd201fca47007e 0x33343df820f9352 0x1efa241c12916ca)) (q (w 0x58c5ba84cf199a 0x1bc01f848301b2 0x1f3405080a500ea 0x24fc66644838f86) (w 0x3441ab87730f7e 0x5b6037816d02c6 0x21604280890ee5 0x18406080310ee5)))))) (q (q (q (q (q (w 0x123605881328113 0x1efc24bc4271999 0x132e3e187cd16ea 0x29c03a803f02d9) (w 0xfe24687c30f9a 0x21401f80d90995 0xfe241848d01a2 0x5b60fc82a511a1)) (q (w 0x3440b1893f0ee5 0x1bc0588b650256 0x1cc11887bf092e 0x58e01f87c30f9a) (w 0x27ec04f808902e1 0x48417482ef16ea 0x265c0b680a68113 0x3334060866902e2))) (q (q (w 0x1f0c3e68b650ee6 0x58c04487bf0242 0x2840188087007e 0x58c050408782c6) (w 0x19a40b282f68113 0xd240448085199a 0x58c01f87c30f9a 0x21c09580d1054e)) (q (w 0x80c3df403f8162 0x58c04382a7007e 0x18c01d403f8162 0x36c06883890ee6) (w 0xee3e187cd02e2 0xec119857911c1 0x1efc0468ccc8077 0x234406c81710676)))) (q (q (q (w 0x1df4118403b8076 0x33343df89fb06ae 0x10c025803b0e1e 0xfc04b809b0092) (w 0xee3e187cd084e 0x18e3e687c3084d 0x1efc666870f031d 0xfc024804313f6)) (q (w 0x2d92024c0630076 0x1c3c0c5811f17e6 0x12401d803f0086 0x1efc092835a810b) (w 0x1240318085199a 0x83c0514087807e 0x21466687bf0076 0x8c41dd403b80c6))) (q (q (w 0x1f3401d807500e6 0x21466687bf0f86 0xd5a01dc08700c6 0x21e06c812716ea) (w 0x1cc04e823106ad 0x1efc043803b02f6 0x18c0248085199a 0x2d94094403b807e)) (q (w 0xfe4ba874f03f6 0xfc3a9819d0bbd 0xec388835b13f6 0x5ec116835c807f) (w 0xe4401f8231067e 0x1dca01fc03b0e22 0x126469870f1116 0x1f240ce87530c86))))) (q (q (q (q (w 0x1f343e1803f16f2 0x1d4a01fc03b0e22 0x18c3e4819d0092 0xec388803f01a2) (w 0x1e9c4ca87d08077 0x124451389fb06be 0x1efc0d1871116ea 0x1cc44e587c9034a)) (q (w 0x6944f5403f8076 0x2382024c03b0e62 0x272c3e481a31976 0xec39880490f7e) (w 0x82201dc03f0392 0x157c3e8403f8b86 0x15243d740498f9e 0x5343664063848e))) (q (q (w 0x16dc295408586f2 0x2265c583c8810f 0x27fc63140978a5e 0xbc404281a70712) (w 0x27fc5e9409b8bf6 0x1c8204ec8110712 0x26c1c489ff0ac6 0xbc40e7809d010a)) (q (w 0x14044855b0bf6 0x156c2ff84d704b6 0x134c5f1855b0af2 0x156c518855b0bfe) (w 0x73c5778abe810b 0x2c04042855b010e 0x158c45087fc810f 0x141688bb905a2)))) (q (q (q (w 0x71c0e6864718ce 0x164c2978087039e 0x156c1a380970bf6 0x29bc2e840878cbe) (w 0x31bc5a34089859e 0x2c1a04bc5af1692 0x32ac408409b9052 0x4204ec009001e)) (q (w 0x2bbc12e83bd11fe 0x153c4ff85790aea 0x2c1c2c78abf172a 0x27e29980d10026) (w 0x4208fc25d1795 0x4c1dd82e905de 0x3440b880c1129a 0x2145688bc300f2))) (q (q (w 0x135c04f85a70686 0xbbc006409f8016 0x3061af800d85d2 0x4863c4819d0029) (w 0x48428185a5000d 0x2b3c03c817101b2 0x135c264809f02c2 0x2142f386bd0686)) (q (w 0x341ad40798b4e 0x169c042834300f2 0x1e61a18cc4801b 0x22c655400d801a) (w 0x27c58980a500de 0x48658385330096 0x2bac0998beb11fd 0x98c0028b2101b2))))))) (q (q (q (q (q (q (w 0x12c08f819f0242 0x1e22090cb070a66 0x5bc037812b0206 0x40c6258782824b) (w 0xd1406c82a702e2 0x2c4c66c82631776 0x12c08f84c9024a 0xe2458381210a66)) (q (w 0x135426b809f013a 0x15cc0b54125801a 0xa9c5bd88ff0226 0x27c1318bbb135e) (w 0x1e2208fc04b023e 0x5bc037812b0062 0x49408f8b13014a 0x2c1c09085330096))) (q (q (w 0x135c04f809d0712 0xe24575800d09aa 0x135404f800d013a 0x2bac1c4400d89ae) (w 0x3426a875909ae 0x47e59e80a480df 0x145bd8b5511fd 0x12c037811f167e)) (q (w 0xe2404f8b070a66 0x135426b800d0eb2 0x1be4d48b6e8097 0x3041ab85030ce5) (w 0xd0c03c808500de 0x27c006804b0b4e 0x3f41a1894c801b 0x1d44006c00d1096)))) (q (q (q (w 0x1be3ef884e8097 0x6640be84d3001a 0x134c002800d17b6 0xaa45a4407982fa) (w 0x7e4133865f175e 0x9a41a18a6d06ba 0x169c14d8a6c813f 0x2962060c04d0686)) (q (w 0x29b41388373058a 0x5c3f488430aaa 0x47e18687e281fb 0x48c07387df01f9) (w 0x27c060802b009a 0x1ff2060c4d30992 0x45c5b985130b6e 0xafc16688f50f56))) (q (q (w 0x45e13882b1175a 0x4862a181a51709 0x113c28885b71099 0x2d8c41d840518be) (w 0x2a0436e812108ca 0x8bc08b86610cba 0x2c5208bc02b0562 0x2d8a091c495026a)) (q (w 0x27c08b803b0b76 0x49626980c10992 0x1fe420281230295 0x1a744af85331076) (w 0x29d42028122824f 0x1a744af8127083e 0xac04f81250242 0x30429984a90992))))) (q (q (q (q (w 0x6243bd412189a6 0x69420f80330842 0x12f40a540338a66 0x48407080330ff2) (w 0x27c31d81170076 0x134c06085330992 0x51458a814a8067 0x134c01980c10a66)) (q (w 0x27c3f9820a813f 0x134c06085330066 0x2ffc555877a8067 0x9a43fc841f14ee) (w 0x27e01984d30a66 0x2aac5678c710009 0x30653b834317fe 0x13cc2dc83fb0515))) (q (q (w 0xcc060846b0686 0x1d040d1871e822f 0x134c06081171096 0x134c03c804b0066) (w 0x2044425821c8097 0x9a404f814b034a 0x135c019804b0a66 0xdca019c4d309aa)) (q (w 0x1bba025c40512c6 0x267c62f40798b2a 0x1b6c3fd409f955e 0x1e240d3877a8183) (w 0x264c1a84117802a 0x48e31a898c8243 0x228a092c4051535 0x295442941278952)))) (q (q (q (w 0x4ce20280788253 0x140427f87df1579 0x5864918aae8297 0x58e16784630add) (w 0x282a0b2c4bf113d 0x5e40a6416b8ac6 0x7040b58bc90b86 0xc404781c3038a)) (q (w 0x23e24d80c506de 0xcba0b6ccab0f11 0x1945798b7102f2 0x22e401880c50ce6) (w 0xc433980651676 0x10241974065818a 0x19414b417b85ba 0xd408741898d32))) (q (q (w 0x6260628189021f 0x62422a806507e5 0x6262748b0680cb 0x62e2b183cf0d15) (w 0x43a0e1c4e90a65 0x29f2087c457018a 0x43c08081b9036a 0xb72080c0c506de)) (q (w 0x314080810f865e 0x71e1e7810188ae 0xf9418c85630bb1 0x253c1fa889100ba) (w 0x71c0028003009a 0x1064197843502f6 0x115c08080e11652 0xe0808b19018a)))))) (q (q (q (q (q (w 0xfc4227807b14c5 0x1a041e6838b0802 0xedc61d8b0680bb 0x13402e882f097e) (w 0x53c252405d8296 0x3840bd83cd00ba 0xc22a80c500ca 0x1960cf87fe80bb)) (q (w 0x10641bf85c512e1 0x1154062803900ba 0x1154087405d8006 0x6e453e80c50006) (w 0xc01c805d036a 0x44a001c0c506de 0xe00180c5006a 0xa02ec69f10f9))) (q (q (w 0x1ec31f400388ae 0x1d740cc873c8203 0x139c25c89848227 0xdbc08888f709d2) (w 0x13a20a7c14b018a 0xd40a741c788a2 0xcac16e414f838e 0x3142718431038f)) (q (w 0x73e001814f021a 0x3140e7842f038d 0x53e001814f021a 0x314340817b1595) (w 0xb0a0bdc003021a 0x17140c541c785b6 0x3140018109000a 0x540918448839f)))) (q (q (q (w 0xfc41f6808d0716 0x1420080e1039e 0x71c0d2817b08ca 0xc084810512aa) (w 0x180c0874105818a 0xc082810d018a 0x19440e783f0820b 0xc0628109020a)) (q (w 0xd40884105829e 0x170c0c580048213 0x42400180c50216 0x62a082c105018a) (w 0xf2c1978005029a 0x41407f80fb018a 0x23c1f881058006 0x23e0828003094a))) (q (q (w 0xc0c3810507dd 0x6e42fb4109811e 0x56c0ac81090072 0xe00180c5011e) (w 0xf9417387050369 0xcbc20c837f12e2 0x3141b784550072 0x4141f68003020a)) (q (w 0xcb42ae83128007 0x52c36b40398296 0x3160a58694811f 0x2472082c14b0711) (w 0x52c48f41098296 0x43e0a58472821b 0x1312088c14b12e5 0x52c50f41238296))))) (q (q (q (q (w 0x56e0a58a46829f 0x1a008c14b0021 0x52c20b40078296 0x61e0a584c282f7) (w 0x2afa0e3c14b08f5 0x52c36a41cf8296 0x83e0a582228407 0x2db210ec14b1359)) (q (w 0x52c33442238296 0x8be0a58426845b 0x9fa12ec14b1539 0x52c37a42638296) (w 0x9fe0a58a6a84cf 0x2e5a145c14b0971 0x52c55842978296 0xa960a588128537))) (q (q (w 0x7d212ac14b04a9 0x52c2ae41f58296 0xb0e0a584148553 0x10da168c14b0849) (w 0x52c14842f18296 0xc360a585ac8523 0x13f2197c14b12f1 0x52c2d9433b8296)) (q (w 0x2ce0a580b286df 0xb20a5c14b08fd 0x1a0c08d402d81ce 0x121bcc3d90232) (w 0x1bec0c3438998a6 0xe4600983cb04ea 0xede1b383690961 0x201a1ddc5c3002d)))) (q (q (q (w 0xbfc51d43bd8b86 0xb3c4c5835285ff 0xd9c1b489e68793 0xf3e2db882086d3) (w 0xf3a1f2c361045d 0x1cdc1f2880f08c6 0xd8c22388af01ce 0xda43708a8106ce)) (q (w 0xe9a1b4c3bd029a 0x20942a7817b08b6 0x111c34e86dd076e 0xd9c1b0836308ba) (w 0x202a1d3c8071042 0xd941b182f50196 0x1f6c0a685c3100e 0x203a065c4a906d2))) (q (q (w 0x2ce1b084630166 0x24d44f186e91411 0xb3c05984470196 0xd9c1b180170fe2) (w 0x170c40385b71042 0x2ce1b487db029a 0x12a419784931015 0x111c231880f09ca)) (q (w 0x1b8439b8a810d56 0x2cc41283b700f2 0x170c4108807074e 0xd841b283630b6e) (w 0x61a059c14d06ce 0xb5c1e588b313de 0xb5e5fc85468197 0xbd640a85630f49)))))))) (q (q (q (q (q (q (w 0xb9c2fb40b38166 0x20642b087a4865f 0x17143e040b38166 0x26ec13140b38166) (w 0x2ce05982f486c3 0x5fa17ac40f1525 0x14414743639482 0x1a8420682bf179a)) (q (w 0xa3e05986370a46 0xd963ac8cb90e71 0xd8a04ec0130139 0x12ac2ce4363827e) (w 0x26321b3c0b3095a 0x20243f443698342 0x21dc3ff87d110ea 0x2f344b28000874f))) (q (q (w 0x8f41a986751246 0x224a1dbc07b0486 0xedc48787d101e2 0x21fc1a487f50fa2) (w 0xef61498830876f 0xfe21e7c56310d5 0x352108c3350422 0x18541a8834f03d6)) (q (w 0x22a45b340d58cfa 0xcd6365852483d7 0xd3e0028391079d 0x21721c8c22d10e9) (w 0x21fa1e7c2ef05d2 0x2c5439143e5829a 0x3f21f7c7450346 0x20cc02687d104fa)))) (q (q (q (w 0xd4c16d859e87eb 0x1a8c34e867d0dba 0x19fc372838d004a 0xff410f86870c82) (w 0xfd43ff824f0166 0x12b425584af10ee 0x1c8c00285630506 0x10143a2885b0f1e)) (q (w 0xfbc41986bf09b6 0x210c32183e50282 0x50458a80b3069e 0x93e1668368843f) (w 0x28ac43b84d302e5 0x1d1441985cb00f2 0x4c0c680bb0722 0x50437687d10016))) (q (q (w 0x210c202821f109e 0x190c1f28833069e 0x4e54c8141162a 0x87e52688830819) (w 0x30521b4c29109cd 0x1d121c8c5fd0b26 0xa541b343ef845e 0x1ac42e984e10f3a)) (q (w 0x18c444083a3112e 0x67c350893314ba 0x1f4442d87ff0fea 0xeac1b343f590ea) (w 0x1754270879d052a 0x220444b86b10ba6 0xd9e0bf8a5f0c62 0xdda1fcc0b30c11))))) (q (q (q (q (w 0x2cc34343778166 0x1026059894887fb 0x1802207c0b30d11 0x2cc09c44158166) (w 0xa0e05982828273 0x2f7a20bc0b30c15 0x2cc03f44198166 0xf7605983dc80ff)) (q (w 0x17a21a5c0b30695 0x2cc05a441f8166 0x2b605980ac816b 0x12d2041c0b30105) (w 0x2cc0de44218166 0x10960598c36837b 0x1a02059c0b306f1 0x136c21e437985f6))) (q (q (w 0x10be0268a26884f 0x842033c17d00cd 0x24c43504211839a 0xbac382443181e2) (w 0xd641ba870485d7 0xd661e688b9079a 0x2c0bc82eb094d 0xf3445e83cd06b2)) (q (w 0xbac5fe8a0485d7 0x9d613a82eb0372 0x165c13984150811 0xe7c10a42738576) (w 0xb3c55642158aa2 0xc0c02b830486b3 0xe7e4b28680860b 0x2a14196833b0625)))) (q (q (q (w 0x12b40564313828a 0x46427083ad0032 0x198431489070236 0x16415d8a5f00a2) (w 0x2ca02cc0e30332 0x23742708019027a 0x184c483811b02fe 0x6607181990c52)) (q (w 0x4f4256857f14a1 0x195420a837704ee 0x10b4067861f0c42 0x4641d8801b015e) (w 0x6e14a81990236 0x12b41d582730169 0x2374270813d003e 0x18ac44086bb02fe))) (q (q (w 0xaf414a801b0c4a 0x1bc433089b10baa 0x66407180590032 0x68c3a1401988da) (w 0xa2400a401b8e42 0x2b61e5827480b3 0x178c58f40af9712 0x9942bc8b030aa6)) (q (w 0x14cc5e187650a5a 0x142b18561022a 0x16dc5d182f88167 0x4541328ae3144a) (w 0x3f462040b5809a 0x435f814d0096 0x38408581351086 0x12f458a86af14ae)))))) (q (q (q (q (w 0x2d40098abb011a 0x142b0811509b6 0x5a405140b5809a 0x994567808d162a) (w 0xec05a887f019f 0x136c0cc80b3009a 0x1304462877a816b 0x2d43fe808d193a)) (q (w 0x2cc0028563034a 0x5205ac4db0332 0x68c0c781410982 0xf1c44640fd9576) (w 0x304c0bb87270e36 0x31fc0c68261166e 0x29dc06b81410002 0x53407e8091002a))) (q (q (w 0x13401d8abb0aca 0x2d465187230036 0x142b085630166 0x136c08a81a30332) (w 0xc64060811e8167 0x1d24645874b0e7a 0x304c0bb835d17da 0x6340a68261166e)) (q (w 0x5042b280010022 0x1d143a18a7701ae 0xec05984db0e5a 0x158c2b08abb009a) (w 0xc6406086b8816b 0xdca07ec35d05e6 0x2e0c48587fb0f42 0x12bc07e82610b6e)))) (q (q (q (w 0x17dc5a387871232 0x63401c80e10eee 0x5344d4856509b6 0x170c12885610d5e) (w 0x2aec321868b0372 0x2e0a01cc0050ac6 0x98436f85b70ff6 0x12bc24a80fd0d52)) (q (w 0x2d1c3c38919080a 0x4d40a281471236 0x26a40a682510072 0x1abc0dc85650b86) (w 0xec05a86430d16 0x158c2b08abb009a 0xa7201cc65b000a 0x2f0c2b289a90186))) (q (q (w 0x6743b240b589b6 0xe405a87df0e46 0x234c32180148073 0x2cc1348b071576) (w 0x24aa00ac4db0072 0x3f65838a330982 0x3ec07a8abb0ef5 0x540d387a301fa)) (w 0x136c01c8269160e 0x158166 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(1,1728663),(2,46),(3,98967590600839),(6,9335137991967364071457),(8,98967590600851),(9,131952066846832),(10,9664471073),(11,139102583791803),(12,20106601917395090568547027024315932697),(13,8486186900221437157409),(14,12885835840),(17,1013393482733314071),(18,103375185313602399407587400),(20,130868802688602808906743815),(21,14362001441),(22,11437526309087280939033),(23,170159794518617228824233075964402372706330),(25,1139532211961094177),(26,1237127),(27,12618117929805699014681),(28,106112536551457),(29,12214255649),(30,33853944677216248217796642),(31,1040431580085157911),(34,19647110820264355939172366),(35,7969898747490334834823),(36,131956831862838),(37,34760011924706101771321366),(38,1581239),(42,299610809168213914324107051039),(44,45944568243219653464956961),(45,1013429227599626264),(46,9298276029016866521177),(47,72846488039983529633185824),(49,71635385522569407101362208),(50,8855301908088200896543),(51,8301854571868054609943),(52,13288857739),(53,1035928528602734689),(54,859166961513258265664530341919),(55,16107962464),(59,959382729375531144),(60,37783396492984790827851801),(63,14942074387581001416719),(65,13903901385238838151036934),(66,1139547061341233185),(67,139104395567159),(68,36574286156377732552253472),(71,15101255874),(75,76473561187228332060000428),(77,1008905832937685025),(78,1008913531800895521),(79,284755831075917288663650066470),(85,1292611164287197206),(86,14765744262),(87,1802459),(88,14564114486),(89,6509830169),(90,8892199925127169450017),(91,2028471242300489109506482273075206),(92,14429708423),(95,76473450461724046781857980),(96,2535600816705977789725482202652727),(97,132504104542361),(98,132506319429812),(99,1974477),(100,846826250805483333048840445974),(101,120410953236594),(102,139104396042467),(103,132504104460433),(105,12766061198457352970266),(106,71946777714161043026866710741162213408),(107,869294244556333200),(111,136354877866097),(114,16443531378),(123,1761394),(124,8265127751547974066200),(128,43222492662000807533862934),(130,116561924391106),(131,64985629549024475609833505),(132,139103321997465),(134,1139534415615557826),(135,977399330331181209),(136,123709286842566),(137,8043492068447883051041),(139,67706930105748257946779681),(142,1008889883777048600),(144,1670871199909281824),(145,1139532216458084546),(146,103367400765086945107173401),(147,547204257560530228344279793686),(148,9298276029017134923869),(151,569517707961641409315949715604),(153,37783396492986990186651673),(156,14942272545964605792262),(165,136904298823874),(166,1892466),(167,1013429227600052418),(169,1393961290185014667518567250128259823287083025),(171,6899902026121064046707),(173,1013429226861772953),(176,15237528551280588808230),(177,36574175444400187866800160),(178,15101288643),(179,8560329705973257519281),(181,87420973473895),(182,67706930159792552986853409),(185,8117486211428514922634),(187,14698078355),(188,8080637785666051260531),(189,1139543211440177346),(195,121510733349058),(196,972883083232673825),(197,1035939524524425263),(201,87421510402183),(205,9150296712871999447073),(212,80273610948643),(213,14905428604010761609222),(214,30225064158939170161885194),(215,203417369329699),(216,8486150848332190588975),(217,8043492068451037167649),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(222,14315123814493904920648),(223,124528251295934270784405529),(224,873791246241448070),(225,972883083232739361),(226,873797843311214726),(227,1121515617918664857),(229,117660295028871),(231,139103053611202),(232,76473450412170705508991157),(233,136355549855864),(237,9150620988537844391975),(238,139102986379445),(239,849264650346164774728439889952),(240,100066833784966),(241,132506990493897),(243,132504775688363),(245,10588976087196683132960),(249,968361341260800024),(250,106115490021547),(251,309512515282083774287235506198),(254,5801393134317497642352485331558432),(255,856689267160496350483743719446),(256,5111736738430579021288643240517664),(257,98968060395688),(259,106115422822553),(260,963870386419859479),(261,139101241565343),(262,1342104577746755594),(263,121510599155912),(264,102816552427635),(265,123705662578718),(266,16174915770),(269,284755831075894770665110487071),(270,9335137998565105221820),(271,299607786041985620508739362830),(272,2039922),(273,123708749922457),(274,139104396001466),(275,103916332474527),(276,15237528569424879747159),(278,16711950530),(279,15101083801),(280,869296444452053046),(282,3579439765654531617179110517549393493321203744),(283,6369444173129812637842476311650351),(295,11806208971389616201745),(297,11806208971389213605905),(298,14832836750),(299,57123921881760154756759566),(300,75262753524965619140796440),(302,98967590625448),(303,9150593953747551846433),(305,120410080870554),(307,76473708761179823499968706),(308,1008911879848075288),(309,27808651527870649867649046),(314,120960977551494),(316,13023964301730452537376),(318,8855256894083166822423),(319,1117025213840326871),(320,869298092377251864),(321,2332729673507802052770283804442656),(322,7158178972145177116786),(323,1843289),(325,1013431426891710658),(326,19647258430245742634549270),(327,71946777681972486200700469567958466566),(328,15101304974),(329,8486511163792654278743),(331,1013431426757615810),(332,126456051449903),(333,123709488201922),(335,102816485294234),(337,986399381619105906),(338,123709890822338),(339,972877035583225992),(340,106115489947801),(341,27808651527870649867649038),(342,9335169526510873321587),(343,94905288935630121780789279),(346,1693477163070554168),(352,131956832157786),(353,9335065930523223466099),(356,123617129618052973334986786),(360,9187564032779477336240),(363,11585573202866460909618),(366,1499250),(367,7158178974346951868550),(368,139104664068210),(369,1099002567986659442),(370,131956832206944),(371,15504007282),(373,1794187),(376,8892375600152152965314),(378,64987621918987124745617555),(382,12953452601),(383,767549120744280908782603853851),(384,299616552599018869327990562838),(386,1414163272303001611),(387,37783211921946417352228890),(390,15101132994),(393,12953542815),(399,846816880043695580120248672326),(401,9150449853955188408377),(403,307039355139028688265558687778),(405,963886882650996851),(407,127008291373170),(410,15053047625036465766440),(411,1117019165787865203),(413,106115490013355),(416,1139547058120007795),(421,4237311745521495003114192187113910479922520098),(423,131956093378672),(428,7626953570371634206016490975977494),(432,127008291504282),(433,27505276271257128777539606),(434,878307491057958945),(435,1349350269887736214376938461898709597021224982),(436,1843342),(439,120411087536322),(441,12618090910408166268950),(442,15436898419),(444,14362001467),(445,15436792013),(446,1139540463198052466),(448,9150593984536695742522),(449,74962293128634769458602077),(450,19647258389713345988214801),(451,61356379956211997005307926),(452,10604134430),(454,23757373539),(455,8117553798412569755763),(456,113648362109707314510372920),(457,1013430327044579443),(459,12654984380961251581974),(461,14429593735),(463,127006076420182),(467,6490995069910590485377454237941792),(475,614090801749844775826272550943),(477,139103724642491),(478,8486511197880870289497),(479,8154433776309922652310),(481,14698561690),(482,126458535788749),(483,9297807598024261525520),(484,96723400707105666021908512),(487,8855306451825036828784),(490,8707912668511236317354),(491,9298239943588489093232),(493,13557293201),(494,14351814606019314769930),(496,132506654941350),(498,1966194),(499,131951999467550),(500,8855419042361449373723),(501,1008911871862104089),(503,1080987618647080984),(506,2765619107595204950145381918234197714673066010),(507,7084369466306188484638),(508,1823976541990764550),(509,9335169526510940274803),(510,1824012830304206920),(515,986390582506086515),(517,6899902032168378056819),(518,10551929453568162258958),(519,1837523629186318408),(520,13909362996117792030807),(521,103366643605651),(523,15089702383366206349318),(524,14942425704640249831496),(525,869297544567799922),(526,1666451723256750181),(527,940872213068901049325681541192),(528,2535548817784198423395765091368994),(529,9150593986729276547159),(530,2454456319082075241665387148099616),(531,83569393803297),(532,37783211994004011390222378),(533,16624574865262352122691598),(535,1116998823077904536),(536,26297162157928485549760538),(537,9187397389696116138120),(540,16980517033),(543,15101296729),(544,1654919),(553,14698602650),(556,896316391606640786),(568,1121528812729376962),(576,8265109706362737270880),(578,134703127953589),(579,26297162157928485549760526),(580,13288849547),(581,2398324453952106733582),(583,299616249482075199291347124249),(588,16712040618),(590,139104395993282),(591,100615985504398),(592,544759813427198308464242081834),(593,2535600816706162261670369016897568),(601,120409476784298),(606,10671538321),(608,15503450247),(611,1135039062661112010),(622,87421443268750),(623,12618090910408166268998),(631,1621353595046060072),(636,33853944681719847509622818),(645,27808651550416138681237526),(650,2398324455051618361358),(657,3547447),(659,1139543212379414577),(662,8486511167094544711713),(663,16980582641),(665,1008911880251703329),(672,309520072249192106574746091552),(673,846816881224440323224990384150),(690,16174817453),(692,14020088509750865256508),(693,1139543212379611305),(694,557110800890329562071922311200),(696,139102919475354),(699,9298167939323516395550),(723,139104932995265),(728,309519768837001462063827255318),(748,569510452340436130371662635030),(749,8486466127797655748697),(750,1035908187906162735),(752,2535585955985303265378411156332566),(763,15168397498),(770,837768498281513018),(771,14315123789751604543522),(774,15089887040847405711394),(775,126454038126616),(776,3481903),(777,3514655),(778,3547451),(779,37782916774058281973399612),(781,3318025),(782,309521584070549424160954171448),(795,3547423),(796,1597582),(798,517286689366230118061172669833153459150879),(800,3187043),(801,10671562899),(802,542278793642921171429886263318),(803,16980517040),(806,3383599),(809,2535585955985303143781221217329166),(813,1302663),(817,15637946537),(818,3383611),(819,3416379),(821,26106183779),(823,1711498158918041660),(830,3547457),(832,14362820694),(834,13490069639),(837,1035908187906162790),(838,309521584070535900715876286496),(841,7017961338679986579646068434395163),(845,9150593972441799458873),(848,10551929453568162258970),(850,16174817449),(851,27506087995559712257204238),(855,1080944184179867760),(859,57128644878783260614418486),(860,1116972981198831736),(863,8855401009271242760281),(867,3763581666092763922438),(870,1117025214578606280),(871,1117019163707097185),(876,11179118752074287013902),(878,3416435),(883,309514329630174497402702397472),(887,4464634531228745654297),(891,124258371453066),(900,4543710409148386094868209466605594),(902,123617277192009961460531234),(907,864777999537676319),(925,9150422813657874776121),(936,16107421726),(944,1013431425616298014),(950,299616249518986732075724759071),(953,819735405792378934),(957,864771402066083904),(958,12953428113),(959,8117522242974715674764),(963,981864992377716826),(964,1008886590141939808),(966,13651113095330674655303),(968,8486367051903113371681),(970,72846488039968136470396960),(974,12987070831177367224352),(975,3357703786016605945871),(977,15436611648),(980,9150593972440189042721),(981,1116998272919207993),(983,37782916774043986778521632),(984,309521584070549423609117614102),(985,11806479223652350337056),(986,117269494144196338226946082),(988,16644882552),(989,37782289463144991374442527),(994,9150449851754554531870),(1007,113),(1021,916113412467674390415538610231),(1028,96718677800160054364004384),(1055,981883686357368922),(1068,8486322015906839584791),(1074,1414224295265525810),(1076,124806650757288),(1087,1966310),(1088,3383583),(1090,9150296712868308394014),(1091,1400971),(1092,9150621011629736509529),(1094,36574286205931623916429337),(1098,16711598166),(1099,3449209),(1100,3088705),(1101,869298094323663001),(1102,8264979067335235330075),(1103,14765744323),(1105,284755528881373903497283764246),(1107,8486484160886587252763),(1108,2892063),(1109,124528251295933721028591641),(1110,8458391268877788209022059355234330),(1112,36574286084320138245832736),(1113,14765744338),(1114,1933507),(1115,1654855),(1116,15503909066),(1117,12282224787),(1119,1679502),(1120,1049465171377447046),(1123,86441553801713007995387935),(1124,708131022280062442320593084447),(1125,12766061192959392145434),(1126,1139547058120065176),(1127,13288857745),(1129,10671562887),(1130,10551947470165694996494),(1132,11437526296992653131814),(1133,11806479192865622130736),(1135,240188176272918688670088126495),(1136,16107618358),(1137,2629947),(1138,132502762168462),(1139,16926990841650492131688462),(1140,8154325639884241059904),(1141,16980517096),(1142,16980386011),(1143,139104396001482),(1144,19647258394216945615552526),(1145,103912170848314),(1147,15101141145),(1148,309521584070576447957808676896),(1149,118208171548814),(1150,118208171557017),(1152,8043618185727237677083),(1153,7969898772231695442056),(1154,9150296712869919252510),(1155,3514721),(1157,74961665921321318558793817),(1158,3449143),(1159,160949132097927575430135726094),(1160,14430060714),(1161,3383643),(1164,1134987379708313724),(1169,3383607),(1171,215421213946507966182341214239),(1172,1445686270402805782),(1174,1292563883072208918),(1175,3449175),(1177,26599578080272879938953242),(1178,3383639),(1180,10588822942266880737311),(1182,7896026205551691227270),(1184,14698143879),(1185,9150593984536427307062),(1186,3416445),(1192,138554572242991),(1193,15436529718),(1194,1499200),(1195,29319845722916825407553568),(1199,3416411),(1200,1117020816129401000),(1202,15503909006),(1203,14430052494),(1204,12765664863547799822362),(1208,1035945575462789254),(1210,106114684625049),(1213,8486484121853924925523),(1215,19647110820264355939139598),(1217,7932964730244871307328),(1219,106114214731921),(1220,15503335559),(1222,11806208971939372072977),(1223,287236849089221411937397956634),(1224,3383667),(1225,3039553),(1228,195),(1230,37783211921949166198521888),(1233,7651246166),(1235,102816753819802),(1236,12953493657),(1241,9298275992726473170974),(1242,16175169585),(1245,15503802569),(1246,8053899350),(1247,16710942806),(1248,136905372278929),(1250,13651153631026661179442),(1251,11437499272096353927190),(1252,19647258443765338347929626),(1253,15100985398),(1254,309521584070553912365539541018),(1257,10671538311),(1258,15167873163),(1259,14698463374),(1260,1794190),(1262,139104396001450),(1263,1666466560019808306),(1265,139104597450972),(1268,102266125508767),(1269,12214599734),(1272,127008626122806),(1273,9150666047630171045977),(1275,139104060407989),(1276,11585073225236054728730),(1279,132506990731465),(1286,128106662256808),(1287,1040455769877454919),(1292,13872496542762007986201),(1296,12765709902292852490266),(1297,113643639274792352479641625),(1302,1400667868462891030),(1303,139104059367485),(1305,10671538315),(1306,1794246),(1311,27808651491856696322809878),(1314,136905372786864),(1316,16174096433),(1318,11806461178467179749408),(1319,1269899),(1321,19647073926779507122053142),(1326,26296202859679909463449626),(1328,106115422896282),(1330,26599578134303431016497166),(1331,126458401571018),(1332,126456319918127),(1334,16980123832),(1336,873796744135131270),(1337,12953542840),(1339,14429708435),(1343,2040048),(1344,3514711),(1345,1843413),(1350,15503941847),(1351,16175087821),(1361,12618117929806504124441),(1362,849303339624973870246088081440),(1363,13651113095329869389874),(1364,111829918476942290041921591),(1367,11437499272096421175334),(1370,10552235715936553009183),(1371,139104395952309),(1373,1302667),(1376,103),(1383,132504104698001),(1385,13652184952592550117426),(1386,132506990485703),(1387,132506721984657),(1388,138553901154351),(1389,8486511180284925698087),(1390,1589839395187032124),(1391,10671472779),(1392,100615985438855),(1394,37783211944481459865616416),(1395,8855121781696299016225),(1396,299610809352780439751368302624),(1400,139104395993289),(1403,12617969311018801094687),(1404,11806479192865622130720),(1405,11806479192865622065184),(1409,132506654679185),(1410,864788446711185552),(1411,1008911880251637793),(1412,44131105699797613446176793),(1413,12550660246),(1415,132506319282349),(1418,10671571089),(1419,9298140900131283918875),(1422,100615985512601),(1423,810742502202261534),(1424,864790096045736000),(1425,36574286124867380446691360),(1433,6789199049178161004692),(1437,15436333086),(1440,708167595791243854139286085654),(1441,1139547610761617589),(1442,9335174030106943537182),(1443,1139543212044009644),(1444,139104597450940),(1445,139104597450813),(1446,127008291012743),(1449,131951998918686),(1452,139104060145757),(1453,34760011924705551143452694),(1454,9150422813659485626426),(1457,1117015867252736089),(1459,12987052816778924843040),(1461,869298643206914078),(1464,127004197142558),(1467,1843419),(1471,13490184327),(1473,1116991675178483832),(1474,846818694760842776950768074774),(1476,1794183),(1479,132503701921937),(1480,139104395952301),(1486,11585046203638290464813),(1487,103367622207080622914215958),(1488,132506721984681),(1490,132506654875817),(1491,309519770017737215563647942678),(1492,869298644481982494),(1493,126458535788744),(1494,11437499272096421175318),(1496,136905372475561),(1498,3039519),(1500,136354877866031),(1501,1008905284121591904),(1502,7896044219949998620695),(1503,16711950551),(1504,69518842685763405895426071),(1505,1008893188151312417),(1508,1035926881885814886),(1510,11437373169657520111647),(1512,2398346975798534291481),(1513,126458870366255),(1515,8486213926217247629345),(1523,106665245892767),(1524,132504104689809),(1526,12953542832),(1527,12550660241),(1530,1794063),(1531,12618469225971206258775),(1535,10671497355),(1538,136355548954671),(1544,792356585258722879859044245536),(1545,1139543212379472041),(1548,2072801),(1549,596758430023459518457370312736),(1553,9298140877039728304144),(1554,11584821018158558404634),(1555,86742825904327641916506138),(1556,139104395952316),(1557,206716307021912),(1558,8043744286519219970071),(1559,1468229559589068806),(1566,9335137963375833579550),(1571,1597626),(1574,120409476784306),(1575,7084369463005371957271),(1576,126454440779806),(1577,86869069389854),(1579,113643491624268673533354039),(1581,74960116241692341310070841),(1583,111829881506892948957519927),(1585,126456722620463),(1586,1117016417008943256),(1590,1139535513248047272),(1594,131956428505135),(1600,284753715345052498618726211606),(1606,16980386008),(1607,12282224775),(1609,981890834323800154),(1610,1966263),(1612,15436824666),(1614,1187979),(1617,1008911879848984609),(1618,27808651527885493341773846),(1622,1080951332146298992),(1624,4543737650481146651058823999266847),(1625,8265123235304366096417),(1626,16711688373),(1627,2398324453952576544793),(1633,96723215973969593341706272),(1635,15101255833),(1636,132506252230832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c64e89890d5d 0x3d600a80050ac2 0x316c48c861d0299 0x16dc5c18b471216) (w 0x7143c381c10372 0x23945f784dd0ef6 0x27641c583990056 0x3d464e84c1119e)) (q (w 0x540468639093e 0x3d626d80b304d2 0x1d52032c0650ec9 0x201207ec7d9033e) (w 0x6d2085c76b033e 0x170c34041159332 0x46e264889e8233 0x47e25485ff0aed))) (q (q (w 0x29320b4c5090b05 0x7420ccc9f911c6 0x1f620d1c345039e 0xa9a0e0c7f7027e) (w 0x41a0e7c1030086 0x962083c19115be 0x136c0598bc3196a 0x74626d8bc30efa)) (q (w 0x4fc13884af1399 0xcb41a187330e96 0xa045e142518632 0x13401d872b04a2) (w 0x1cf40e8874901ee 0x3e605984db01f2 0x16655d809100b1 0x41a0e8c1dd1199)))) (q (q (q (w 0x3e453b81f300b2 0x29dc24040598166 0x11bc14b877e81f3 0x7ce4cc808e820f) (w 0x83c13088b912c1 0x332423a847705e2 0x2132128c4e909ce 0x213c2af82598b86)) (q (w 0x1642b1825884d3 0x331c02cc1f3000a 0x12bc479835c84b3 0x2f22139c3490fc2) (w 0x26a43be89871582 0x16213bc0590b86 0x32c45b542819352 0x11a144c33f05de))) (q (q (w 0xd72023c47d0206 0x2d45dd42898512 0xa241af40b584b6 0xa0413b825900b2) (w 0x2d613080b48513 0x96413b82810512 0x1ca40ce876a8513 0xa24134429590aa)) (q (w 0x96613b803904b2 0x9a600285c30bb9 0x444ba82ef1665 0x3fc4e94277817a) (w 0x8ac13b82688513 0x18407f835b06be 0x1a2a115c8fd11f6 0x96c43f416b82d6))))) (q (q (q (q (w 0x15e443f426986ba 0x4413483550466 0x23ec03085c302d6 0xa0411582ef11fa) (w 0x7d2008c05904b2 0xa240084061844e 0x2132008c05904b2 0x1663fe8721034e)) (q (w 0x41400383951205 0x1ce004807500e6 0x16e40fc85c705ed 0x10c0e78131014e) (w 0x440c481030022 0x2e400881c30172 0x2e400881c2814f 0xa940b7804682d7))) (q (q (w 0x1ca023c00909d6 0x73c098812b01b6 0x40c0238b070086 0x2e400880a702d6) (w 0x1ce3c8884c808f 0x282053c0fd0fc5 0x43c03a80430116 0x11e40088b070012)) (q (w 0x1ca023c0b9008e 0x23c29940758ac6 0x2e40048011008e 0x36e37485ce808f) (w 0x260a07ec10b10a9 0x2ffc00880ff084e 0x3e6046819101f2 0x28405181fb009d)))) (q (q (q (w 0x11c53b8116809f 0x328c07f8a330022 0x41a050c0f90022 0x1c623c814300e2) (w 0x16c0388b090ef5 0x134453b84eb08f2 0x16e14d80470022 0x3c1b681151221)) (q (w 0x2840238a7700b6 0x53c1f1804e801f 0x13a41b6804708ea 0x284663808d07b6) (w 0x194427400f801e 0x13e5608072808f 0x16e008800f09d2 0x16c23c8011009d))) (q (q (w 0xd94047405b801e 0x3c008805b0a66 0x460cd8802801f 0x5c2007c5c3001d) (w 0x13ba02dc0d90662 0xe2c01b40658d92 0x231c5da87fa80e3 0x2861b9884680e7)) (q (w 0xdca051c31d0d19 0x9e43ce40d9872e 0x3fe1fa83e681f3 0x1bcc1b98a231091) (w 0x1ec43f041038d46 0x1e3426f410783fa 0x12bc20285950506 0x1e743588991126a)))))) (q (q (q (q (q (w 0x24bc1ac844a8217 0x1fba087c897121a 0x20ea095c7e1174e 0x43c0504131913a) (w 0x24bc2a180a1925e 0x218c0de826a8287 0x11840788405027e 0xde44a1842308c6)) (q (w 0x20241e48848829f 0x50c42387f70cf2 0x5ae1bc80f11902 0x271a0b7cab7163d) (w 0xc743bc417181e2 0x118c2ca810b15ca 0x1da407885e08313 0x6464a1846300ba))) (q (q (w 0x37e23180df13e5 0x3202041c3ff0105 0x231c3f7419b81e2 0x272a0d3c8490fae) (w 0x263a0dec31d0332 0x118c08541c38b2a 0x3c41678366839f 0x7ae0f588c683eb)) (q (w 0xaf41d18027016d 0x4ec491844d15ee 0xa3433a81df096e 0xb3c18e880915d2) (w 0xb841a28b48816f 0x77e56e8b668277 0x103205bc463016d 0x30ac43141f99272)))) (q (q (q (w 0x7f62a7821c83f7 0xd1c1a885271705 0x208c0fe8319068a 0x2e444fb8868843b) (w 0x8ae07b8680844f 0x1f5443e831d13f1 0x209c11742339006 0x9a6117873c84b3)) (q (w 0x9de3fb880d032e 0x8aa0ccc31d0331 0x9dc659427981e2 0x91c090427782fa) (w 0x164c18c8c130b02 0x12a44f185ff044e 0x1f643f183810506 0x13b42a785050eea))) (q (q (w 0x309a090c681080a 0x4fc46a82ab145e 0xa2618c81fc8503 0xa0411e82411392) (w 0x4fc002854f116a 0x24bc5fb83ec8503 0x235435386310782 0x8bc5ae4297880a)) (q (w 0x3c433c80a10702 0x1f643f687bd0792 0x118c0b540a18d02 0xa043df87f91006) (w 0x138a140c4050b86 0x27fc0bd829b821a 0x1a040508281055a 0x17142a785c3116a))))) (q (q (q (q (w 0x9c416787088143 0xa5a140c94308c6 0x5f414082978f3e 0x66a140c405027e) (w 0x12bc141429d88c6 0x1a043ba87e30702 0x1cec5de87b0854f 0x1a04153822f0e66)) (q (w 0x1f74282817d0b86 0x2843ec87ef0fda 0x231c03d839e854f 0x8cc336861311aa) (w 0x2972119c13f0faa 0x6f43eb8271059e 0x20120dec13f0502 0x1a040de87bf00e6))) (q (q (w 0x171415382330b86 0x7d43eb40738142 0x21f4433805d10aa 0x6f607881f68143) (w 0x2204455822f0e95 0x5320d3c87d034e 0x22642e7407380e6 0x15d4123852115f6)) (q (w 0x173a0fac5950af2 0x19f444b8afb1492 0x15242f787030dfe 0x7d62ca831d03ea) (w 0x1a04211846704d1 0x1f8440685c302d6 0x1cc2e287c7108e 0x89c1fd4073829a)))) (q (q (q (w 0x2adc5dd416b8a9e 0x21424e8b03001a 0x67c0be87171332 0xc740e1408580e6) (w 0x29c3d480fd0262 0x67c007802b02fa 0x89e254876c8387 0x8bc27380110e66)) (q (w 0xac0cb80850386 0x5f44cc8277001e 0x4603985c50076 0x1f64401806d03fd) (w 0x9dc20280110382 0xac2e2803b01e2 0x460a68073001e 0x462036c5c30701))) (q (q (w 0xedc002407388c6 0x53a042c5c50022 0x10140cd821b0cd6 0x1f5413888530d02) (w 0x2163ef8084829f 0x2140cf801100dd 0x70640d83ee80df 0x7020e1c22f0e65)) (q (w 0x2140cb80110fbe 0x1f7c3ff406f80de 0x46008806f010b 0x2ba037c3f90c91) (w 0x26ec41181ff830e 0x2ad210dc0110796 0x3c408786450c62 0x1b43de8a8d0d02))))))) (q (q (q (q (q (q (w 0x48c05742338796 0xb3c09a8a5c84d3 0xc743eb826304e2 0x23e457487d68503) (w 0x2ba140c28108c6 0x1a0414082a78952 0x8cc4cc8a8d04d2 0x441e589bb0b8a)) (q (w 0x3c42d8421b8436 0x2a34134868110aa 0x1f8c40887c90d36 0x441e589bb0436) (w 0x24ca10dc14d0b8a 0x3c43228135116e 0x1efc546868108c6 0x86c3fc88030b8a))) (q (q (w 0xa2a10dc0110796 0xf2c05782339376 0x4410d828182ca 0xf2c4dd81fe8437) (w 0xc021807683ff 0x61c4598275071e 0x3c00883cb1376 0x86c583809d0a66)) (q (w 0x445bb814d02fa 0xeac20c80648007 0x4623186f30b9e 0xc032c37507f5) (w 0x1dc001887e80ef 0x251431e82ae80ef 0x19d433b86651226 0xc3dc409d863a)))) (q (q (q (w 0xa2e56087e68437 0x2b0443842ab8006 0x1de03b8003055f 0x171c34081891931) (w 0x1ecc16c81ac85c3 0x26743e580530432 0x15040cc8307013a 0x165409f84af0ca6)) (q (w 0x14340b04053863a 0xb3c40480890cea 0xc742ca88410f8e 0x2243dd80528113) (w 0x86c001807705c2 0xc1ba85f70556 0x1de560884c80a7 0x3232029c00300a6))) (q (q (w 0x276156808982f6 0x2220b0c22f0e85 0x14c2a782ad116a 0x66603d83688113) (w 0x2260018089055d 0x32320d6c81702c1 0x22443f42af8586 0x12fc05640898006)) (q (w 0x12a413f8680815b 0x251444b85ed1432 0x41a161c6770cf2 0x9fc0578681177a) (w 0x18dc4a285ed0952 0x14842e886f30dd6 0xb0c1a982470af6 0x1cec399805f0a92))))) (q (q (q (q (w 0x1f7411785950bce 0x22410d805302fa 0xb6c5608742820f 0x9fc2b680a284ff) (w 0x7d213fc31d0b2a 0x8ba161c4a9087e 0xb0c4ce42db9332 0x41c16d827e8587)) (q (w 0x22402980030436 0x1e8a029c00310fe 0x107a029c0530006 0x2132044c4e10752) (w 0x259c082410782c2 0x23ac1da86cc82c3 0xa9c5b3421b8a9e 0x1c603883f284ff))) (q (q (w 0x2d9a0f1c1e304d1 0x309c358831916b2 0x14c07b42a79102 0x232409f82a685c3) (w 0x1f3c420884d1346 0xb7400285630a9e 0xa9e00180530556 0x323447583b904cd)) (q (w 0xa9c2a788b506fa 0x3fa133c0530006 0x3dc34080df02c6 0x14c3dc817d05ca) (w 0xaac09f80030092 0xc6444b839081bf 0x3c4350828d0c62 0x37c26980f70d02)))) (q (q (q (w 0xb04024813f059e 0xaac3dc82dd04ce 0x1a0206fc00300a6 0x212458b80f70142) (w 0x69c11540a185ba 0x157c43b82dd0142 0x14c06f8871104e 0x153c0f140a18006)) (q (w 0x28408d80df8796 0x32a07fc00310fe 0xbfc35040cb904e 0xb743eb82cf149a) (w 0x1aec33e86370a46 0x2ddc42a411b84fe 0x3fc06586810236 0x14c00187b90142))) (q (q (w 0x13e42f940a18556 0xb1c017821907a6 0xd8c51f89450596 0x231c078862f03ee) (w 0xb8434082dd0faa 0x211c0948563027e 0x14c001879710de 0xaac050831d0bce)) (q (w 0xf446f402f8ace 0x1dc425786e703be 0xb6416782d50f8e 0x2da01ec463063a) (w 0x1e1441e87c7185a 0xf6231803d01f2 0x20ec3e4869b0379 0x14c01782dd007a)))))) (q (q (q (q (q (w 0x1a042b382ab0142 0xb6c3a4402f85c2 0x211c3ea813f17a2 0xb6c3d5403d863a) (w 0x7dc16d8208816f 0x1c205bc17d016e 0x19d403d873d126a 0x1f1c404821f05b6)) (q (w 0xf407b8681016e 0x28418e805305ba 0x7da017c02f0556 0xb7402482cf04f2) (w 0xc01782c103a6 0xbe05082ab00a6 0xf60bf81350c89 0x12a42bd80630ae9))) (q (q (w 0xfb405780f71182 0xaac00183cb1712 0x18e029802f0142 0x3dc3408bf5043d) (w 0x18c0e982dd0092 0xaac050831d005e 0x72017c0530006 0x13a00ec02f00a6)) (q (w 0xbe00e800302fa 0xbc56081970359 0x1d2a00ec01d0006 0x743d1402f84b2) (w 0x105c207401d8006 0x14409b8082809f 0xf6454803c80a3 0x1a441d084010049)))) (q (q (q (w 0x4d420b82630786 0x24d40c1818101de 0x9fc35d86b10c6e 0x1dc434085050796) (w 0x136c02689430faa 0xff40d5402597ea 0x100c1d1802707b2 0x29940fd844d09c2)) (q (w 0x4d420083c2804f 0x8fc27683090b0e 0x24340b880050bee 0x18bc31886670dba) (w 0x9c43408053881a 0x27aa012cbf5004a 0xb5c2534063809a 0x16142c1840109da))) (q (q (w 0x9c402940718796 0x1a04012806317ea 0x118c01e4025829a 0x139201ec3cb04fe) (w 0x1f8c1c9823306de 0x3c43ee83cb007a 0x534340804d0f7a 0x9654680250fda)) (q (w 0xe8c1ec804f0611 0x11345b3823f03b2 0x243449786b102e2 0x18c444084030cce) (w 0x3c42068a650c5e 0x9a027c46304e2 0x24bc358817103d2 0x18c44408897121a))))) (q (q (q (q (w 0x9c4078840d11ce 0x8451682be804f 0x225c50c401f803e 0x299447386310afe) (w 0x8616980f1081a 0x25141908b9d0bdd 0x239c31782c90cce 0x1b7456940538306)) (q (w 0x60c029862f0d86 0x8c41ad405384e2 0x8243eb83410686 0x250c3e38c810216) (w 0x5f402687710faa 0xa7443a408389b6 0x14435040a19086 0x1ec00f87850156))) (q (q (w 0x9c407880270336 0x108c231814e803f 0x20c0508561003e 0x7e26d804d0d02) (w 0x160c4248595108d 0x14142e1801e804f 0x1f7c3f4401f804a 0x7e0a6801f00a3)) (q (w 0x1f1c4808405052d 0x136c02687bd1286 0xe2c18f40838d02 0xafc3308a8107e6) (w 0x211c027807b0486 0x5f40cd8785107a 0x21a2027c27101e2 0x21c1fd856b0706)))) (q (q (q (w 0x118c2028191194a 0x134002804f0846 0x20c07884db02fa 0x13e3408025003e) (w 0x12a45d28ab70c09 0x1b409588a3010e 0x20c078804f0fc2 0x7c26d80250d02)) (q (w 0x21242ca8300803f 0x7a027c8470e7a 0xc2200fc14d0b86 0x89c27340838482) (w 0x1fa443a85c30d02 0x13442787d11086 0x142b0801f004a 0x16540cc80528143))) (q (q (w 0x20f442388491076 0x17ac42a40538f0a 0x1b7427189f91552 0x117431784a90cce) (w 0x10140cd88c7194a 0x14e0788053027e 0x9942c18bb51681 0x31b42fd86470b26)) (q (w 0x153c2b583fb09da 0x1428280f100a6 0x7c050806304e2 0x70a029c119004a) (w 0x1f8420287ef00f2 0x27fc0868ab68157 0x2ac043854f0c0a 0x1f8c2e18ba50d02)))))))) (q (q (q (q (q (q (q (w 0x266403180530fda 0x53400f80250142 0x2eb42918102803f 0x8bc39e846705a6) (w 0x9624e880d01e2 0x13a200fc5b7003d 0x3c1c9805386de 0xe4045840680c7)) (q (w 0x15841a7884f0d5e 0xbac2fb837100c6 0x21da050c005003e 0xdcc257869d115a) (w 0x2ae25489f3109e 0x210c3b684a909ce 0x15843f4887507d2 0x13401d80f10142))) (q (q (w 0x1400f800f0056 0x59403140a18b6e 0x2de11781b280c7 0x1f7438981950385) (w 0x4fc406822c8197 0x2b5c28b8a3481df 0x1f411f842a81ff 0x1c742ca84a1026a)) (q (w 0x97c14a818704c6 0x9a42db80ff002a 0x5f41e585f71376 0x9c4007802b01e2) (w 0x311c002804d0076 0x61207fc0a1003e 0x197430986670106 0x95c1ab40838cc2)))) (q (q (q (w 0x5c4162823f0486 0x44a081c083175a 0x4c441f8c931136 0x40a086c17d027e) (w 0x9c4007802b01e2 0x434081c04d0076 0x2c0c13285790aa6 0x3fc00f80a1000a)) (q (w 0x40c4d480b4821b 0x5f45e180150262 0x3fc002801f0142 0x16dc1c040ff821a) (w 0x8a42ca80da8207 0x14843f087ed0fde 0x7fc522864704e6 0x1c4c132810315ae))) (q (q (w 0x3fc3ee87e3033a 0x28400f800f0056 0x2dc09f804a81b7 0x139c22e82650952) (w 0x3c40be84e91992 0x13401d800f0056 0x28400f899900c6 0x994664406381b6)) (q (w 0x32e3ee80cb016f 0x7c05080db00c6 0x18e43f801f829a 0x142b185f7114d) (w 0x15945e440a186ea 0x158c3a189a90186 0x7c031800501c6 0xafc3338c2481b7))))) (q (q (q (q (w 0x36c0bf80830c5e 0x7c00282710142 0x21ba050c0f70107 0x30a207fc03d0442) (w 0x12a425788710686 0x2104110886f03d6 0x158c050868101fe 0x18c00f808304f2)) (q (w 0x1340028299000a 0x20e00f8077003e 0x229c51a83b51755 0x3c01c856315ae) (w 0x7c0318083000a 0xed402189708143 0x99456b83f3014a 0x296007852d0e42))) (q (q (w 0xfb44af80d31081 0x614460862f146a 0x191c03d808b10e2 0x158c1328ad7014a) (w 0x67400280a10072 0x3c4031801f02fa 0x20c01d800f0056 0xe600f8077009a)) (q (w 0xe4041c01f0515 0x13406d87bc8073 0x4fc406808e8143 0xf1402940a58072) (w 0x36e29c82e281a7 0x14e05784bb00a5 0xe207fcb770071 0x4cc58b410383e6)))) (q (q (q (w 0x2664116849d0fda 0x1f8402687bd0072 0x24bc06484e2821b 0x9ac31887ed0952) (w 0x1014086817f091e 0x88c39981030d02 0xe44cc804d151e 0x28400f837500c6)) (q (w 0x822050c0ff0fc2 0x88c026817d011e 0x1a02064c0391332 0x3bc0528847004a) (w 0x2664026813f1202 0x8fc00240258072 0x2961388309057e 0x1a0427184a912d1))) (q (q (w 0x2943e381f30162 0x18c4333895f121a 0xe4064817f0c5e 0x3fc0508025009a) (w 0x7c1ba8a8f00c6 0x12a41c3402580c6 0x13a4273884114ce 0x20c07b80231582)) (q (w 0x7c01282150446 0x18c07f80391332 0x8e00f804d12a6 0xa441e081010365) (w 0x299c11182650952 0x13a466480cb09ce 0x5f40698063042a 0xac0788039003e)))))) (q (q (q (q (q (w 0x134011803b001e 0x1b1c62f401f9332 0x5dc0c6402381e6 0x275a01cc155004b) (w 0x234c4e9809108b2 0x1342fb80390372 0x190c3c4403985d6 0x31b2031c8d31576)) (q (w 0x3945a480970cc6 0x7c3a84083844a 0x28601c80df012f 0x1c2052c3750bed) (w 0x1aec35886151322 0x1a043b489b304fe 0x9c40528a8d0b6e 0x7c1c4801f0eaa))) (q (q (w 0xe4050801f0ebe 0x2862d383fa80e3 0x31b4340811f0849 0xdd4282856b0b86) (w 0x1d743af874d0142 0x7c2d387690a9e 0x25e00f80970712 0x1d342e181cf0d01)) (q (w 0x1da2052c01f0eba 0x2cec05280c98b6e 0x25c1c4801f0ed6 0x25e00f875f00e2) (w 0xd0c0ee83cf085d 0x210c14184a914da 0x158442789f30f1e 0x16dc3408341000a)))) (q (q (q (w 0x29643f85050b86 0xdd2065c07107ca 0x20c066c0a1019a 0x1aba041c0cb010e) (w 0x1a61cc80b900d2 0x1afc4698abb0d5d 0x12bc03486810506 0x213c43b878f1086)) (q (w 0x141400285610026 0x1a643f814d10fe 0x2e455d8a770d15 0x234c321868a8197) (w 0x1a0414183bd01a7 0x12bc3c58abb0196 0x1c82065c841109a 0x190c58a874302a6))) (q (q (w 0x196c55d868b0282 0x32c11089a310de 0x158c438884d1082 0x32e0348567000a) (w 0x63405d80c702e5 0x2aec48c8141162a 0x1e6c02e82830952 0x170c28285b71092)) (q (w 0x1e1c0d481ce81cb 0x49c02740ef8d72 0x2ec063812b02e6 0x2c540c68b6301c2) (w 0x2aec07781410c86 0x1a0403880e50d02 0x1cfa027c0970b86 0x214c202807900c6))))) (q (q (q (q (w 0x13c031c83b10aa 0x5342e186810b6e 0x1c404180690196 0x13e04b865b012e) (w 0x13c00f80390ea5 0x1340244071809a 0x53405280688093 0x124026801f0ea6)) (q (w 0x13c02689528093 0x12bc4f8828280d3 0x1f243b880cd0fae 0x141403880490f8e) (w 0x13402785c30d02 0x126034814d00d2 0x13e03081cd13d1 0x31b443484851691))) (q (q (w 0x186043856b0142 0x2c0ac83d102f1 0x1a623480888017 0x9e1388c5f004d) (w 0x48a038c9990091 0x2222041c2751376 0x49442440898b86 0x2245b140978e96)) (q (w 0x2abc0b485d08113 0x742050c2710b2a 0x1b32052ca6d09a6 0x1a2a05dc54f15e2) (w 0x2b040488bc901ae 0x2aec273825504c2 0x2dc2748cc90aca 0x2efc238814a8197)))) (q (q (q (w 0x82416980d8819b 0x170c395845d0d02 0x1d54026810909d2 0x23b43ae801f16e2) (w 0xdba06bc01f0ed2 0x39627485c30726 0x1a02077c01f16e2 0x8bc047872b111a)) (q (w 0x35c4d980ef0eba 0x23e00f8b710ed2 0xfba052c1090149 0x21d41eb8843111a) (w 0x1a0405280050ac2 0x2960a680390b86 0x2cea015c00f0055 0x34c00d40d7803e))) (q (q (w 0x2aec0678ac1109a 0x6e43f80d700e2 0x545678b0316d5 0x1403885610eca) (w 0x34e00f801b0ebe 0x2ac02540398072 0x2c5425e813501c2 0x1fa442789f3002a)) (q (w 0x1c4015800f1086 0x34c00d814d0072 0x52055c0050ac2 0x1840158063019e) (w 0xe4055801b00e2 0x16dc069801b029a 0x317c173401b8036 0x1f0c024403989da))))))) (q (q (q (q (q (q (w 0x6e00d804d0076 0x23c00d40498502 0x1d942af87630b6e 0x29400d4061803e) (w 0x18653f806110fe 0xab419e817b017d 0x21c05d856b163e 0x18e030801b003e)) (q (w 0x22343b088f70e55 0x1d74000807189ce 0x7c02680490b86 0x18c4d980d70036) (w 0x7c1c4801f0ed2 0x184065801a803f 0x15441ea4049803e 0x56c178820f0222))) (q (q (w 0x2a0c27384e911ee 0x18c1f08c6480c7 0x13045d2804f03c2 0x12400d804d0b86) (w 0x184066801f00c2 0x6a00fc9990036 0x6e00f804d1396 0x7e00d801d1675)) (q (w 0x14fc10285490851 0xaa024c3cb0a8e 0x1d742bb899d0182 0x21fa027c76b063a) (w 0x6c631406180ca 0x306c5e94063800a 0x18415880f70002 0x18c16780050a9e)))) (q (q (q (w 0x1860028bb910fe 0x196046821b07e5 0x6c032856300b1 0x21fc0308005003e) (w 0x1242b4884080b3 0xdd413885950142 0x9fc07c88408093 0x158c02489a308c6)) (q (w 0x26444a28897120e 0x19dc33c867b1246 0x29a4404831d0cea 0xb3c02c800515b2) (w 0x62a024c07700c6 0x2341f884dd11a6 0x140d2811d002a 0x1dc00f804900c6))) (q (q (w 0x16660c80498f72 0x1174254866f0f29 0x19dc4a284e909ce 0x21c4167831d1012) (w 0x142b187e70ffa 0x12400d805910fe 0x41c0d0872080b3 0x205c1b4808d00c3)) (q (w 0x7c26d80631582 0x1263dc804900b2 0xf2c5c484c704e9 0x196078889480b3) (w 0x158c2fb82010ff9 0x14bc00d828b000a 0x1de024887f06ea 0x152430a88650931))))) (q (q (q (q (w 0xf0424986170d5a 0x26f455d897b0dee 0xc7442083750b96 0x12bc3f3801b0ffa) (w 0x2134438884104e2 0x142b185f70fce 0x21fc1ba852f00ee 0x1de02482210092)) (q (w 0x10ca047c01b00e9 0x13745e4868b0086 0x205c08e837b11ca 0x2cc4e0808d0ffa) (w 0x23c55d80150ac6 0x6c43f8049000a 0x145e98077001e 0x10c4cc822c8087))) (q (q (w 0x39c2d840438092 0x170c0214049859a 0x23e1cb8b9e80ef 0x13e3b489b3009d) (w 0x153c2e18c1b0001 0xfdc03980a30ed6 0x1d5c3aa82b10ed2 0x28600d80430006)) (q (w 0x36043800d02dd 0x12a425780af0fc1 0x2ae11a80a2814b 0x23a057c0f50ff1) (w 0xbe017884901ce 0x119c55b80d911d1 0xac439a8c4f1642 0x212047c0870bce)))) (q (q (q (w 0x75450740bb8036 0x2364223803918ae 0x248c49a8991112e 0x27a060c6750cf2) (w 0x1ed4320838d0476 0x30452683530636 0xb3c1388505080a 0x2c4a086ae8183)) (q (w 0x44f980c11086 0x216c009884f00ee 0x2d4c15885610f1e 0x6c0218003000a) (w 0x1460280bb00a2 0x2a945cf88428017 0x11745bb874504fa 0xac42698c8d055e))) (q (q (w 0xe9a03bc561059e 0x403b88770156 0xac416785610b86 0x9c400d8043000a) (w 0x301405d800b00a2 0x3d463a400b800a 0x10c001800516a6 0x139a03bc00b0036)) (q (w 0x236a055c1090066 0x19f42918615046e 0x13b42fb40cb863a 0x2a9c2c18843019b) (w 0x21dc1eb80cb0dc6 0x14413885610156 0xac00282cf00ee 0x1460280bb0016)))))) (q (q (q (q (q (w 0x10e455b8b208017 0x1fdc14184a9010e 0x6c3bc850501be 0xd82028c04300e6) (w 0x1fdc03bc3cb028e 0x402888050312 0x2c15887f90b86 0xc3ab88030fb2)) (q (w 0x23a028c01b0086 0xac408484390f56 0x1cd2047c4db1006 0x3943fb888d045e) (w 0x23c055c8050b2a 0x200c02885c30002 0x6c02182b10fb2 0x4843f040518016))) (q (q (w 0x6c11285c301be 0x16540528b22811f 0x1f8c036808f0fde 0x1b600d87ed0646) (w 0x8fc2c98b4b0605 0x19944c888d90b06 0x9c41e486751246 0x1b8c33e821c811f)) (q (w 0x37c000884718be 0x894276808f0b86 0x14005806d00a2 0x1d7a052c2b10086) (w 0x6c02180030142 0x30403b88488143 0x21543cd886700ba 0x271205dc2b10002)))) (q (q (q (w 0x16c406584450dc6 0x170c00080bb0146 0x9c402182b1059e 0x101a051c0050142) (w 0xc1401140bb8122 0x19d407586e30cca 0x9c457c85b10196 0x152c3d74023863a)) (q (w 0x19041fe860d0f6a 0x2bea060c6c10d86 0x264433e86f90696 0x3041c680270dc6) (w 0x118401182cb058e 0x211c094828308be 0x21f42e1800100ee 0x28c3cb886310a6))) (q (q (w 0xac403680a50142 0x14400580430a0a 0x15441114023800a 0x165403c805f0e66) (w 0x1f84202849d0fde 0xac42e180e50002 0xb3c00580230086 0x13b4047402780a2)) (q (w 0xb3c017406d844a 0x165418e82c280ef 0x170c072800100ee 0xac4167802700da) (w 0x14400580050086 0x8bc3a440278046 0x1274000887d0092 0x8c01387ed0b86))))) (q (q (q (q (w 0x2c02182b100a2 0x29c07a87e28047 0x2bc3ab40278036 0x2c1c581800c8093) (w 0x8ec144834c801b 0x1a6c06f883b013e 0x20ec01c86e30cfa 0x12400680f501be)) (q (w 0xac002822509da 0xc0058023004e 0x3615880430036 0x20ea01cc1ff009d) (w 0x1b8c3fd8583019a 0x3d442a85950196 0x9c401582cf0072 0x14013800d0092))) (q (q (w 0x6c02180030046 0x1da407a8852801b 0x6c0218003001a 0x10442e940038046) (w 0x11742548595001b 0x13a427387e10fde 0x1fb419180e5093a 0xac00d80430562)) (q (w 0x9e00580030046 0xbe167802f0055 0x165406586f30569 0x2ac16780e5005e) (w 0x236a017c09d0056 0x8a433a822f0f56 0x211c123845d0952 0x39466484e909ce)))) (q (q (q (w 0x274017880310fa 0x8c0158003004e 0x6c02182b10016 0x10c0a68999000a) (w 0xc2db80428007 0x2e2b080468007 0x5d421a80d10655 0x2c82011c4c90ae2)) (q (w 0x1d6411640278346 0xe63868334805f 0x10e00185c50ea5 0xa62023c5c50075) (w 0x7d2024c0050006 0xb7424e8871050e 0x205c437806b109a 0x21fc00285630fce))) (q (q (w 0xc32027c0630092 0x1b9a004cb7f0012 0x21044388ae10362 0x118c1f98b890436) (w 0xa2c2b1886f109a 0x25543408091000a 0x13c02480090172 0x1ae2004c87f003e)) (q (w 0x1e22024c06b1176 0x62a027cc8f1176 0x13c2748a671176 0x7c55d8c8f0092) (w 0x2401d800f000a 0x7402180098006 0xc470401d8036 0x10e2e28008803f))))))))) (q (q (q (q (q (q (q (q (w 0x12a4251401f803e 0xf2c06f82750fae 0x1ef400d87bf0176 0x24039801d0f86) (w 0x304200ec0030faa 0x2c0c18c85811326 0x5ac0fe84ed0b26 0x1f5c254822513c6)) (q (w 0x1f1c0858283080a 0x142e18681003a 0x1dc400d87bf0a0a 0x1f5400480730f86) (w 0x35435d401d8006 0x1b9c3ce82490472 0x8943e387d7063a 0x1400e82e7065e))) (q (q (w 0x1f2c3de801b0f7e 0xc3ea800900e6 0x10c00f80030f92 0x6e02180031396) (w 0x2400d8003008d 0x142db82988013 0x20a001c0090006 0xa00dc9990796)) (q (w 0x1ffa001c0090b76 0xbec001400995ce 0x7e2598002803b 0xa021c27b0005) (w 0xccc00140478652 0x13e19880028093 0xa028c2850005 0x574001406382be)))) (q (q (q (w 0x1ce0a8800280db 0xa03bc1450005 0x5240014083865a 0x2461878002811f) (w 0xa04ec3150005 0xce4001409f8622 0x28e18b80028143 0xa052c01d0419)) (q (w 0xa8c00140a78616 0x2be35b80028157 0xa05ccb430005 0x104c00140bb934e) (w 0x32e5d480028183 0xa066c01d064d 0x29cc00140cf971e 0x34e5f3800281a3))) (q (q (w 0xa06ac3130005 0x298400140d7840e 0x3ae0ab800281b3 0xa077c40b0005) (w 0x2fa400140f3961e 0x3e620d800281eb 0xa07fcc4d0005 0x5c00141018396)) (q (w 0x40e14f8002802f 0xa086c20b0005 0x2fb400141119616 0x4661dd80028227) (w 0xa3a08dc2df0005 0x844001411d803a 0xe02d8002823f 0x71200cc01d0031))))) (q (q (q (q (w 0x1a2a00eca4f011e 0xfca02dc06d00c6 0xb3c0fc40638a32 0x246101809080db) (w 0x1efc23180f10285 0xae2090c0011006 0x8a091c26f058e 0x10e412e40238142)) (q (w 0x21fc1ba80f313ba 0x1f407a8720824b 0x9b406c4127800a 0xbf40618bc111ce) (w 0x24b40c140d984c2 0xbf4061874301c6 0x2f24093826101b2 0xdd407980050ac6))) (q (q (w 0x314443f80050532 0xebc01c40c3800a 0x1b0409c88408073 0x160c200838d0786) (w 0x19d415b8991138a 0x8ec1a9897f008a 0x16542b1878b03b2 0xe42e940d9859e)) (q (w 0x19d43748a4d0ba2 0xc944ce4039859e 0x41c1ee84af0c0e 0x60c091813d01c6) (w 0x422988410302 0x220416780d900da 0x21c42ca80391246 0x142b1878b10ae)))) (q (q (q (w 0xbd434541238ace 0x1d0c64e839b02c2 0x1c84136800101c2 0x23645e682bd196e) (w 0x90c11e812780fa 0xe4491812300f6 0x2f242ca82cf03ca 0x215c43788710ffa)) (q (w 0x142b18a8f0f16 0xdd407981250ace 0x1462880c310fe 0x1c82061c0050532) (w 0x1792095c07d1382 0x1b0c0e3838d13be 0x176428a870d0e86 0xaec1628ba10ffa))) (q (q (w 0x14c40f288570f16 0x18c4486862f0dba 0x4c6002812b0306 0xacc4bf8ba10ff9) (w 0x14c411d80650262 0x4c6002812b1382 0xc6412282050139 0x2e843fe85d9049a)) (q (w 0x243430882bf04da 0x1940c186310c66 0x4ac4e087210262 0x2b044388bc90a62) (w 0x3140798125000a 0x31441ba887f0186 0x1960028299000a 0x1ff43c88197020d)))))) (q (q (q (q (q (w 0x30c5d883368187 0xdd40798ac11792 0x3144032800f10fe 0x8140814065800a) (w 0x11c05d835a818b 0x30ba092c0650177 0x1c341b984870d22 0x1764420897b125e)) (q (w 0x10340788a350c62 0x3742dc89bd025e 0x72458282d106fe 0x1ff43b188570f16) (w 0x2a3c0e382ed0b96 0xfca06ec375000a 0x16e4342808b025e 0xbb402182a1036e))) (q (q (w 0x1d0c0e380dd013e 0x7640eb82430916 0x2a3c43887fd0ec6 0x27e4438375000a) (w 0x2d6a06ec6d90489 0x21341c583c1095e 0x210411783f307e2 0x3c406e807b13b2)) (q (w 0x1465b8743137e 0x27c08140dd90e2 0x26fc07888f0813f 0x374121809f0632) (w 0x1ff43b18065000a 0xfb204fc12510fe 0x40a06ec1c9141a 0x15ec2bc80dd0a7a)))) (q (q (q (w 0x21fc032809f048e 0x2e204fc065018a 0x21fc032809f0a9e 0x193406c8244813f) (w 0x2e616783530cea 0x1d8c03d8243024d 0xd4c33a8923000a 0x1bc05240c5859e)) (q (w 0x6ec07480ed00ae 0x48c0c180450172 0x19d45478881018a 0x21fc1ba800506a6) (w 0x21bc16787630f16 0x21c409287fd013e 0x92c11e8122808b 0x1d8c43f8005008a))) (q (q (w 0x27c43781250ffa 0x2d242c9805e808b 0xb3c02280490a9e 0x1943fe809f10de) (w 0x142b1812510fe 0x30a022c0050532 0x314400280578ac6 0x19402280bb000a)) (q (w 0x16e5c4805a808b 0x25a4257822d1099 0x18bc4af805b1082 0x4d422186a1066e) (w 0x12bc034879c80bf 0x2204358862f128a 0x12bc4448b2280cb 0xd6c42682c505d2))))) (q (q (q (q (w 0x165402d884104a2 0x17c00089bd0b72 0x11c022876310e2 0x1414c80050ac6) (w 0x3cc3528bc8808f 0x142b18375008e 0x10844b4404790fe 0x41c420879d08c2)) (q (w 0x93c129838500e6 0x215c3c58135000a 0x18bc4af87fd10e2 0x16e44086b10cea) (w 0xb34245823b0579 0x24f405e812c80bf 0x2102034c08b0d16 0x1a44ec83f11196))) (q (q (w 0x17c3a181c705da 0x442c805b0e42 0xdd454787fd13aa 0x18c4486862f12be) (w 0x1402281350302 0x75c01c405f808e 0x17c437859500da 0x1e2c2b380050002)) (q (w 0x11c3fe887110ae 0x11409a81811102 0xe40f6835280bf 0x21bc2ca82cf0ba2) (w 0x225c33a805f0b72 0x159c0c086311102 0x1ff443888570f16 0x17e0228135008e)))) (q (q (q (w 0x72034c97b0861 0xe2c03480010736 0x1f439089d907e6 0x4d4002805f00f6) (w 0x165401c401d808a 0x402d87208073 0xe443785b91382 0x1e2c2b381811102)) (q (w 0x4d43fe887110ae 0x38c083405b83ca 0x21041e0817f1442 0x27641f888811226) (w 0x1ec095886f0072 0x745e481e500b6 0x1e2c42b88710ffa 0xdd40798567008e))) (q (q (w 0x158c0228135000a 0xa640028c51000a 0x62a00ec87f000a 0x2b541df80c1006a) (w 0x14bc0bd8105066e 0x17fc2fd83df0876 0x27742a788ef014e 0x11443f8375000a)) (q (w 0x8bc482401d803a 0x1d6c60d875f0f2a 0x153c08c87570b86 0x21c5a28c3d0f8a) (w 0x6a01cc01d0232 0xe45a9401b969a 0x2840fe4039800a 0x16e08c8084808f))))))) (q (q (q (q (q (q (w 0x7202fc5b70039 0x15841db40698b86 0x1cd408487f880db 0x1be401846708c6) (w 0x1c5458189ff004d 0x10140378a6500fa 0x21c2a780df0fee 0x7408c800500b6)) (q (w 0x1a400080f100be 0x1b400240278072 0x16e013803900be 0x220433a83c90439) (w 0x16a45a4406f881a 0x27fc5c181050092 0x153c39388bf1606 0xb3c49483c88093))) (q (q (w 0x1ec03e82430092 0x9c02d808700de 0x17c034800101e2 0x9e00e80050072) (w 0x299418c80bf1285 0x408c87bf11e2 0x2bc2ff40398b86 0x1f244a182830952)) (q (w 0x424024c0010ee2 0x10141238039007e 0x153c06f87c70c8e 0x1d4c28287df0fa2) (w 0x742e1800100be 0x12201cc0270162 0x1f442a789ff0536 0x1ec00d87c70fbe)))) (q (q (q (w 0x2c402f85c30072 0x6e00e8505004e 0x12010c4670041 0x1a4c135402792a2) (w 0x7201cc4af08be 0x6e201fc07b12ca 0x1641a789d7073a 0x394427404985d6)) (q (w 0x16e2db8875007a 0x210c032822f109d 0x1034010874500b6 0xf5c2e1800101e2) (w 0x16dc2b0885b10ea 0x42a02dc027000a 0x213c4b2800113e6 0x21d4024884306d2))) (q (q (w 0x142db85610f1e 0x6c02d807b004e 0x43c43e4027803a 0x243a024c80500ba) (w 0xe9401c87f90d36 0x1242118405090e 0x18bc36e841d12be 0x103431880f10286)) (q (w 0x50c22e84e90002 0x103431885b703fe 0x14034800101e2 0x21f2024c01d0036) (w 0x16e402885500aa 0x1fdc3fc81cf1005 0x154423405f8ef2 0xe2c28540559076))))) (q (q (q (q (w 0x1ec1f883f30782 0x4a4167892680cb 0x17c02a840500ca 0x2fd41b480f100b6) (w 0x8f401f80010b6e 0x14024807b0486 0x1ae201fc01d0036 0x126175803d1712)) (q (w 0xdca02ac1ff0039 0xe202dc84900ba 0x257c2308423080a 0x7c42e740398c5e) (w 0x211c2ca85d30022 0x18dc01c837309c2 0x1ac4318892f112e 0x47c48540119102))) (q (q (w 0x2e1404480d71352 0x15420e805b0022 0x3c42db8505000a 0x24bc31786dd0036) (w 0x170c000840d0c62 0x1cf2008c03f003a 0xdca010c8470042 0x14c1118021050e)) (q (w 0x1034318892f0022 0x407880c70b6e 0x4600e80270b86 0x2b5a010c0f50e51) (w 0x73c38e403980c6 0x1c9c38d870b0042 0x1bbc11187068043 0x1c9c1e384050042)))) (q (q (q (w 0x1f44ec80390e36 0x31c000801100f6 0x1401f85b70b86 0x46013801b003a) (w 0x1d343af81cf0191 0x1d6c00e801b0ed6 0x4402a875d00d2 0x26cc03887688043)) (q (w 0x1a43ad80210b6e 0x7400d80550eba 0x16dc3ea40118022 0x1f240ff87c7039e) (w 0x170c00087d70ee2 0x7400d80111396 0x4200dc5c50023 0x3254008401d8b76))) (q (q (w 0x9e2e380108043 0x2a8a01cc05f1009 0x25ec08388ab126a 0x20c4035884d015a) (w 0x13400d886f0ffa 0x840028563003a 0x4600880270202 0x44002801b18a1)) (q (w 0x6e03980228023 0x3fc00f80830675 0x23b400d8532803b 0x2d200dc011001e) (w 0x7e07a81130136 0x861e5807306c1 0x6c010837500b1 0x2c002401b803a)))))) (q (q (q (q (q (w 0xf3c068400b8022 0x213c08f80b30e8a 0x14005804d0ac2 0x65c0e0400b8022) (w 0x4400285610ffe 0x1e41f7401d8016 0x210c2db840510ea 0x13401d856110ee)) (q (w 0x140058c19003a 0x21fc00d80110056 0x7bc1d680408017 0xfe40ec8029179a) (w 0x16041c686c10c36 0x1a7429186dd035e 0x3c4202844f0d46 0x2640f3401b8b2a))) (q (q (w 0x13c0018043013a 0x23c0678b031776 0x124a001c3ed07e6 0x67c25781210d52) (w 0x3c1f683c10006 0xe0158277080a 0x1fc0c2813d0035 0x6bc2c0838d0d82)) (q (w 0x1a8c34e86370dba 0x1654001838b089e 0x5b4054804701fa 0x1401d80f1193a) (w 0x262428283eb012a 0x1c5c29985b70f52 0x2c0108277080a 0x15c2e280110056)))) (q (q (q (w 0x30a001c011000a 0x2bdc2b180b10b8a 0xf0424986a9125e 0xecc13b83ed080a) (w 0x319422e84a9097e 0x8bc274822d09ce 0xac00780050006 0x14e40b340038022)) (q (w 0x332402689bb13fe 0x139c15283b90766 0x4d4022401b89d2 0x8bc0d9804b0036) (w 0x3c422e84a9097e 0xec27480b709ce 0x2c001804d003e 0x1d44001c0110056))) (q (q (w 0x26cc2bb800c8017 0x1f14010875d008e 0x2c2db876908c6 0xc3af80110056) (w 0xc0028c510b8a 0x1cac4428a228017 0xcc3b584110ed2 0x1d7448284e70952)) (q (w 0x2c5bb822d045e 0xc008802b0eae 0x540658ace8017 0x363af85610eca) (w 0x14001800b005e 0x84c00640158022 0x1400880030016 0x1d7407287628037))))) (q (q (q (q (w 0x6c395888d0ac6 0x3400a87691366 0x2c02680170076 0x44007802b0006) (w 0x6d40774003800a 0x362608cac8017 0x3bc07584c10369 0x21fc00685c50006)) (q (w 0xc00285610026 0xc075800a801b 0x4601a81928017 0x4e0018a770015) (w 0x1f5a00ac0470019 0x19d42ca8935012e 0x308c126898d1162 0xb438340178252))) (q (q (w 0x263411d87110e4e 0x1aec33e85231986 0x2d8c3d5801709c2 0x401c8b150c86) (w 0x1e4321873e802f 0x20ec4298855080a 0x16dc00a80170f92 0x5600080050006)) (q (w 0xa4a00bc52f066d 0x21c425782830c86 0x21043c5884d002e 0xc0058025002a) (w 0x40028563001a 0x1b3c426400d8026 0x142b185bb0b8a 0x1dc0018011001a)))) (q (q (q (w 0x190c08b400d8006 0x63c018808d1946 0x4e03b8abb031a 0xc06a8003001a) (w 0x46c0da80a2801b 0x1fdc3d88802802b 0x1eac39a8805189e 0x13a422e8142802f)) (q (w 0x400b8c110cf2 0x272c53b831901c2 0x434088822d015a 0x2c54002800b01a6) (w 0x5200bc003001a 0xc00b8abb1176 0x540088002802b 0x63407d800a8023))) (q (q (w 0xc0088643163a 0x4606a80028017 0x3200acb150005 0x15840044017845a) (w 0xfb429e85748013 0x13a463283b30772 0x45432180170012 0x1455d8a710146)) (q (w 0x63c018800f001a 0xc008800b031a 0xe0018077002a 0xc0a6400981ee) (w 0x3600182dc8017 0x1da2007c0030441 0x462a7875f1836 0x1e8a00ac00b10fd)))))))) (q (q (q (q (q (w 0x90c52940178016 0x1d0c071890f047a 0x1eac00285630f9e 0xb74007800b002e) (w 0xc1c4401b8006 0x2f5a00dc01b003b 0x6c002800b0ac6 0x164c06d401b802e)) (q (w 0xe2c20088b107da 0xdc225823b04da 0x248c49a802d0576 0x39c2338795037e) (w 0x240008015000a 0x3c3d580170f72 0x183c00182dd0016 0x1414c800b000a))) (q (q (w 0x7e00182dd0016 0xda4046856300c1 0x4c26d8017000a 0x4e005801b003e) (w 0x6e0ed803d15b5 0xc1e580ab0091 0x276403d81f8803f 0x7c39f885305a6)) (q (w 0x400580050036 0x3c009804d0412 0x210416980188037 0x215c3c5886f109a) (w 0x2400d85630e86 0x66005800f000a 0x96c29e80f9000d 0x15ec2ba809304c2)))) (q (q (q (w 0xfb424483f315ae 0x11342ea838b0a42 0x3dc00086a30de6 0xb2003c04d0006) (w 0x18dc29181830486 0x176c169887f000e 0x3c002874310de 0x3dc00080670016)) (q (w 0x4c02680030032 0xc0028c531582 0x134002800b0532 0x1e00980d50026) (w 0x65439080f507c9 0x53456087630e86 0x35400980070006 0x11043b940078026))) (q (q (w 0x66078801e8027 0xbac00c84410f11 0x400183cb0156 0x4c007801d0012) (w 0xc1e582eb0156 0x212009c00305ba 0x2dc4007800500da 0xc16e887f0006)) (q (w 0x2f3460d8ada8033 0xb3c1e486751246 0x85c066401b8a9e 0x255c16c82d518b6) (w 0x17fc25487950872 0x179c001813b0142 0x1f2c3b8800f0a9e 0x3c00489430f92))))) (q (q (q (w 0x45dc801b136a 0x153c00280170012 0x5e00c800f0016 0x1f1400880090001) (w 0x6400780170eae 0x204121811c8023 0x118c3ce890f0d76 0x21344208871059e)) (q (w 0x140788ac110de 0x43d182990006 0x4c002800b0012 0x3400e800f0022) (w 0x2611780068003 0x2c03a40018002 0x60048001000a 0x1440da80770145))) (q (w 0x190c00188d31576 0x242000c0070002 0x15944d482a901ae 0x5400080070106) (w 0x2001c36b0003 0x183ed06da 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h78 h80 h87 h95 h103 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4076,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),Z2064,Z3317⟩,⟨Z317,Z1273,Z2262,Z3632⟩,⟨Z546,Z1455,(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4099,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u34 Z2122 34),Z3417⟩,⟨(R (R Z401 u80 80) u104 104),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z594,Z1509,Z2647,Z3912⟩,⟨Z794,Z1799,Z2997,(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4127,(R Z167 u2 2),(R Z167 u2 2)⟩,(R u55 Z1145 55),Z2166,Z3495⟩,⟨(R u65 Z443 65),Z1370,Z2361,Z3773⟩,⟨(R u78 Z645 78),Z1541,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3933⟩,⟨(R u82 Z901 82),Z1852,(R u127 (R u123 Z3057 123) 127),Z4036⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4148,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1226,Z2228,Z3578⟩,⟨Z512,Z1423,(R (R Z2458 u47 47) u64 64),Z3840⟩,⟨Z670,Z1659,(R u63 (R u55 Z2815 55) 63),Z3974⟩,⟨(R Z964 u87 87),(R u98 Z1937 98),Z3111,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,Z2088,Z3325⟩,⟨Z331,Z1285,Z2268,Z3641⟩,⟨Z555,(R (R Z1473 u31 31) u61 61),Z2598,Z3897⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 (R Z1745 u66 66) 98),(R u123 Z2940 123),Z4000⟩⟩,⟨⟨⟨Z113,Z4114,Z113,Z113⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3437⟩,⟨Z406,(R u82 Z1329 82),Z2329,Z3737⟩,⟨(R Z612 u80 80),Z1527,Z2679,Z3917⟩,⟨Z830,(R u40 (R u34 Z1810 34) 40),Z3010,(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,Z1184,(R Z2192 u47 47),Z3524⟩,⟨(R u65 Z450 65),Z1398,(R u78 Z2365 78),Z3799⟩,⟨(R u78 Z650 78),Z1606,Z2753,Z3938⟩,⟨(R u82 Z907 82),(R u117 Z1886 117),(R u123 Z3068 123),Z4041⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4152,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1231 u87 87),Z2235,Z3593⟩,⟨Z524,Z1432,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3858⟩,⟨(R u78 Z705 78),(R u34 (R u1 Z1669 1) 34),(R u55 Z2860 55),Z3979⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z3195,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1058 117),Z2096,Z3335⟩,⟨(R u103 Z344 103),(R u18 Z1293 18),Z2276,Z3651⟩,⟨Z562,(R (R Z1496 u95 95) u125 125),(R u55 Z2606 55),Z3901⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u103 Z1778 103),(R Z2963 u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3463⟩,⟨(R u1 Z417 1),Z1341,Z2335,Z3758⟩,⟨(R Z616 u80 80),(R u78 Z1532 78),Z2691,Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),Z3016,(R Z4027 u87 87)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4138,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1192,Z2200,Z3540⟩,⟨(R u78 Z486 78),Z1403,(R u78 Z2370 78),Z3817⟩,⟨(R u78 Z654 78),(R (R Z1630 u31 31) u64 64),(R u117 Z2782 117),(R Z3963 u87 87)⟩,⟨(R u82 Z914 82),(R u117 Z1898 117),(R (R Z3093 u59 59) u64 64),Z4046⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4157,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1248,Z2252,Z3602⟩,⟨Z531,Z1438,(R u117 Z2525 117),Z3863⟩,⟨(R (R u78 Z718 78) u80 80),(R u98 (R u65 Z1695 65) 98),(R u55 (R u40 Z2869 40) 55),Z3983⟩,⟨(R u18 Z985 18),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4095,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1077 18),Z2112,Z3349⟩,⟨Z382,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨Z588,Z1500,(R u123 Z2628 123),Z3907⟩,⟨Z784,(R u103 Z1789 103),Z2977,Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 Z1133 55),(R u98 Z2157 98),Z3488⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2356,Z3763⟩,⟨Z631,(R u78 Z1536 78),(R u117 Z2732 117),Z3927⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R u127 (R u123 Z3050 123) 127),(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4142,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1222,(R u123 Z2216 123),Z3560⟩,⟨(R u78 Z497 78),Z1412,Z2376,Z3830⟩,⟨Z659,(R (R Z1654 u95 95) u128 128),Z2793,Z3968⟩,⟨Z934,(R u40 (R u34 Z1916 34) 40),(R u123 Z3101 123),Z4050⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4165,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,Z2256,Z3616⟩,⟨Z542,Z1444,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R u78 Z722 78),(R u98 Z1730 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3987⟩,⟨(R u82 Z1007 82),(R u40 Z2026 40),(R (R Z3224 u125 125) u128 128),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z2067,Z3318⟩,⟨(R Z323 u39 39),Z1274,Z2265,Z3633⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3420⟩,⟨(R (R Z403 u80 80) u104 104),(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3724⟩,⟨Z595,Z1513,Z2652,Z3914⟩,⟨Z795,(R u40 (R u34 Z1800 34) 40),Z2998,(R Z4019 u87 87)⟩⟩,⟨⟨⟨Z172,Z4129,Z172,Z172⟩,(R u55 Z1148 55),Z2170,Z3496⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),(R u78 Z2362 78),Z3774⟩,⟨(R u78 Z646 78),(R u78 Z1542 78),(R (R u117 Z2749 117) u119 119),Z3934⟩,⟨(R u82 Z902 82),(R (R Z1875 u39 39) u53 53),(R u127 (R u123 Z3061 123) 127),Z4037⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,Z2229,Z3579⟩,⟨Z518,Z1425,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3841⟩,⟨(R u78 Z702 78),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2824 55) 63),Z3975⟩,⟨(R Z966 u87 87),(R u98 Z1938 98),Z3113,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4083,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u53 53),Z2089,Z3327⟩,⟨(R u103 Z333 103),Z1287,Z2269,Z3642⟩,⟨Z556,Z1481,(R u55 Z2600 55),Z3898⟩,⟨(R (R Z772 u80 80) u111 111),Z1746,(R u123 Z2942 123),Z4005⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),(R u34 Z2135 34),Z3439⟩,⟨(R u1 Z408 1),(R u82 Z1331 82),Z2330,Z3739⟩,⟨(R Z613 u80 80),Z1528,Z2680,Z3919⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1811 34) 40),Z3012,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z185,Z4134,Z185,Z185⟩,Z1187,(R (R Z2193 u47 47) u59 59),Z3525⟩,⟨(R u65 Z452 65),Z1399,Z2367,Z3800⟩,⟨(R u78 Z651 78),Z1617,Z2773,Z3939⟩,⟨(R u82 Z909 82),(R u117 (R u103 Z1892 103) 117),Z3071,Z4042⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1234,Z2240,Z3594⟩,⟨Z528,Z1433,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3859⟩,⟨(R u78 Z706 78),(R u98 (R u65 Z1689 65) 98),(R u55 (R u40 Z2862 40) 55),Z3980⟩,⟨(R u18 Z981 18),(R Z1955 u104 104),Z3196,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1069 117),Z2100,Z3337⟩,⟨(R Z347 u87 87),(R u18 Z1296 18),(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨Z564,(R (R Z1497 u95 95) u125 125),(R u55 Z2607 55),Z3902⟩,⟨(R (R Z776 u95 95) u111 111),(R u103 Z1779 103),Z2965,Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3464⟩,⟨(R u1 Z421 1),Z1343,Z2337,Z3759⟩,⟨(R Z617 u80 80),Z1533,Z2692,Z3924⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),Z3017,(R Z4028 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4139,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,(R u123 Z2210 123),Z3547⟩,⟨Z488,Z1404,(R u78 Z2371 78),Z3820⟩,⟨Z656,(R (R Z1631 u31 31) u64 64),(R u117 Z2783 117),Z3964⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3094 u59 59) u64 64),Z4047⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4162,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1251,Z2253,Z3613⟩,⟨Z532,Z1439,Z2538,Z3864⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 Z1719 34),Z2898,Z3984⟩,⟨(R u82 Z997 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4096,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),Z2114,Z3357⟩,⟨Z385,(R u18 Z1306 18),Z2307,Z3716⟩,⟨Z590,Z1501,(R u123 Z2634 123),Z3908⟩,⟨Z785,(R u103 Z1790 103),Z2978,Z4015⟩⟩,⟨⟨⟨Z139,Z4124,Z139,Z139⟩,(R u55 Z1136 55),(R u98 Z2160 98),Z3489⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2357,Z3764⟩,⟨Z632,(R u78 Z1538 78),(R u117 Z2733 117),Z3929⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),(R u127 (R u123 Z3051 123) 127),(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1223,(R Z2218 u111 111),Z3572⟩,⟨(R u78 Z498 78),Z1413,Z2435,Z3833⟩,⟨Z660,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2794,Z3970⟩,⟨Z935,(R u40 (R u34 Z1917 34) 40),(R u123 Z3105 123),Z4051⟩⟩,⟨⟨⟨Z300,Z4166,Z300,Z300⟩,Z1267,Z2257,Z3618⟩,⟨Z543,Z1447,(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R (R u78 Z723 78) u80 80),(R u98 Z1731 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3988⟩,⟨(R u82 Z1008 82),(R u40 Z2028 40),(R (R Z3225 u125 125) u128 128),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2076,Z3321⟩,⟨Z328,Z1280,Z2266,Z3637⟩,⟨Z550,(R (R Z1470 u31 31) u61 61),Z2594,Z3881⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u34 Z2126 34),Z3432⟩,⟨(R (R Z404 u80 80) u104 104),(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z599,Z1515,Z2670,Z3915⟩,⟨Z796,(R u34 Z1801 34),Z3001,(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z175,Z4130,Z175,Z175⟩,(R Z1150 u31 31),Z2174,Z3505⟩,⟨(R u65 Z447 65),Z1394,Z2363,Z3793⟩,⟨(R u78 Z647 78),(R u78 Z1545 78),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3936⟩,⟨(R u82 Z903 82),(R u103 Z1880 103),(R u127 (R u123 Z3062 123) 127),Z4039⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4150,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1228,Z2230,Z3589⟩,⟨Z519,Z1426,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3848⟩,⟨(R u78 Z703 78),(R u34 (R u1 Z1666 1) 34),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3977⟩,⟨Z970,(R u98 Z1948 98),(R Z3123 u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1048 u53 53),Z2091,Z3328⟩,⟨(R u103 Z335 103),Z1288,Z2270,Z3644⟩,⟨Z557,(R Z1494 u95 95),(R u55 Z2601 55),Z3899⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1769 u39 39),(R u123 Z2952 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),(R u34 Z2137 34),Z3460⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),Z2331,Z3741⟩,⟨(R Z614 u80 80),(R u78 Z1529 78),Z2683,Z3921⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1812 34) 40),Z3013,(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4135,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1190,(R (R Z2195 u47 47) u59 59),Z3536⟩,⟨Z455,Z1400,(R u78 Z2368 78),Z3813⟩,⟨(R u78 Z652 78),(R (R Z1628 u31 31) u64 64),(R Z2776 u53 53),Z3961⟩,⟨(R u82 Z910 82),(R u103 Z1893 103),Z3087,Z4043⟩⟩,⟨⟨⟨Z244,Z4155,Z244,Z244⟩,Z1235,Z2242,Z3595⟩,⟨Z529,Z1436,Z2488,Z3860⟩,⟨(R u78 Z714 78),(R u98 (R u65 Z1692 65) 98),(R u55 Z2863 55),(R Z3981 u87 87)⟩,⟨(R u18 Z983 18),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4091,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1070 u87 87),Z2102,Z3339⟩,⟨Z353,(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨Z565,(R Z1498 u125 125),(R u123 Z2622 123),Z3903⟩,⟨Z782,Z1781,Z2966,Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R u98 Z2152 98),Z3465⟩,⟨(R u1 Z423 1),Z1349,Z2341,Z3760⟩,⟨Z618,(R u78 Z1534 78),Z2695,Z3925⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R u127 (R u123 Z3045 123) 127),(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4140,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1202,Z2211,Z3553⟩,⟨Z489,Z1407,(R u78 Z2374 78),Z3823⟩,⟨Z657,Z1643,(R u117 Z2787 117),Z3965⟩,⟨Z917,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4048⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4163,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1259,Z2254,Z3614⟩,⟨Z539,Z1440,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R (R u78 Z720 78) u80 80),(R u34 Z1720 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3985⟩,⟨(R u82 Z998 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3220,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4097,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),Z2115,Z3385⟩,⟨Z391,(R u82 Z1316 82),Z2309,Z3718⟩,⟨Z591,Z1504,Z2636,Z3909⟩,⟨Z786,(R u103 Z1791 103),Z2990,Z4016⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u55 Z1139 55),(R u98 Z2161 98),Z3491⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2358,Z3765⟩,⟨Z633,Z1539,(R u117 Z2736 117),Z3930⟩,⟨(R u18 Z891 18),(R u98 Z1841 98),(R u127 (R u123 Z3055 123) 127),Z4034⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1224,Z2223,Z3574⟩,⟨Z501,Z1414,(R u40 Z2446 40),Z3835⟩,⟨Z663,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2805,Z3971⟩,⟨Z940,(R u34 Z1922 34),(R u123 Z3106 123),Z4052⟩⟩,⟨⟨⟨Z308,Z4167,Z308,Z308⟩,Z1268,Z2258,Z3619⟩,⟨Z544,Z1452,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z724,(R u98 Z1735 98),Z2912,Z3990⟩,⟨(R u82 Z1009 82),(R u40 Z2029 40),(R (R Z3226 u125 125) u128 128),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2086,Z3323⟩,⟨(R u103 Z330 103),Z1282,Z2267,Z3639⟩,⟨Z551,(R (R Z1471 u31 31) u61 61),(R u55 Z2595 55),Z3895⟩,⟨Z761,(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),(R u34 Z2128 34),Z3434⟩,⟨(R (R Z405 u80 80) u104 104),(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z605,(R Z1525 u14 14),Z2678,Z3916⟩,⟨Z797,(R u34 Z1802 34),Z3004,(R Z4021 u87 87)⟩⟩,⟨⟨⟨Z176,Z4131,Z176,Z176⟩,Z1182,(R (R Z2191 u47 47) u59 59),Z3521⟩,⟨(R u65 Z449 65),Z1395,(R u78 Z2364 78),Z3794⟩,⟨(R u78 Z648 78),(R u78 Z1546 78),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3937⟩,⟨(R u82 Z906 82),(R u117 (R u103 Z1881 103) 117),(R u127 (R u123 Z3063 123) 127),Z4040⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4151,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1229 u87 87),Z2233,Z3591⟩,⟨Z522,Z1428,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3854⟩,⟨(R u78 Z704 78),(R u34 (R u1 Z1668 1) 34),Z2859,Z3978⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z3177,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4085,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1057,Z2094,Z3333⟩,⟨(R u103 Z341 103),(R u18 Z1290 18),Z2273,Z3647⟩,⟨Z560,(R (R Z1495 u95 95) u125 125),Z2604,(R Z3900 u87 87)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u103 Z1777 103),(R u123 Z2953 123),Z4009⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3462⟩,⟨(R u1 Z414 1),Z1337,Z2332,Z3756⟩,⟨Z615,Z1530,Z2690,(R Z3922 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z3015,(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4137,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1191,(R (R Z2196 u47 47) u59 59),Z3539⟩,⟨(R (R Z484 u2 2) u14 14),Z1401,Z2369,Z3816⟩,⟨(R u78 Z653 78),(R (R Z1629 u31 31) u64 64),(R u117 Z2781 117),Z3962⟩,⟨(R u82 Z912 82),(R u117 (R u103 Z1894 103) 117),(R (R Z3092 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4156,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1239,Z2250,Z3596⟩,⟨Z530,Z1437,(R Z2511 u53 53),Z3861⟩,⟨(R u78 Z715 78),(R u98 (R u65 Z1694 65) 98),(R u55 (R u40 Z2865 40) 55),(R Z3982 u87 87)⟩,⟨(R u18 Z984 18),(R (R (R u103 Z2007 103) u104 104) u119 119),(R (R Z3199 u61 61) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1076,Z2109,Z3341⟩,⟨Z380,(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z584,(R (R Z1499 u95 95) u125 125),Z2623,Z3905⟩,⟨Z783,Z1782,Z2968,Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,(R u98 Z2154 98),Z3467⟩,⟨(R u1 Z424 1),Z1355,Z2343,Z3762⟩,⟨Z630,Z1535,Z2697,Z3926⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R u127 (R u123 Z3049 123) 127),(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4141,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1205,(R u123 Z2212 123),Z3559⟩,⟨(R u78 Z491 78),Z1411,(R u78 Z2375 78),Z3825⟩,⟨Z658,(R (R Z1653 u80 80) u95 95),(R u117 Z2788 117),Z3966⟩,⟨Z922,(R u34 Z1911 34),(R u123 Z3099 123),Z4049⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4164,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1260,Z2255,Z3615⟩,⟨Z541,Z1442,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R (R u78 Z721 78) u80 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),Z3986⟩,⟨(R u82 Z1000 82),(R u40 Z2025 40),Z3223,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4098,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2116,Z3412⟩,⟨(R Z400 u80 80),(R u82 Z1319 82),Z2320,Z3719⟩,⟨Z593,Z1507,(R Z2643 u119 119),Z3911⟩,⟨Z787,Z1796,Z2991,(R Z4017 u87 87)⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,(R u55 Z1142 55),(R u98 Z2163 98),Z3493⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),(R u78 Z2359 78),Z3767⟩,⟨Z634,(R u78 Z1540 78),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3931⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1850 u104 104),(R u127 (R u123 Z3056 123) 127),Z4035⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4147,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1225,Z2224,Z3575⟩,⟨(R Z509 u66 66),Z1421,(R u40 Z2450 40),Z3837⟩,⟨Z664,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 (R u55 Z2811 55) 63),Z3972⟩,⟨Z951,(R u98 Z1936 98),(R u123 Z3107 123),Z4054⟩⟩,⟨⟨Z314,Z1271,Z2261,Z3620⟩,⟨Z545,Z1453,(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1736 98),Z2922,Z3992⟩,⟨(R u82 Z1011 82),(R u40 Z2031 40),(R (R Z3227 u125 125) u128 128),Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
