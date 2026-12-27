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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953610063926) (lf 90119) (lf 90119)) (lf 3825541159) (lf 630859) (lf 1990887)) (node (node (lf 17043571204103) (lf 15369764960) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766673) (lf 14430134471) (lf 3195173)) (node (lf 30238650327047) (lf 66524279136281) (lf 139103053766861) (lf 3408225)) (node (lf 14832607387) (lf 1441187618913452064) (lf 15906463915) (lf 102264782405656))) (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 1342096881098178570) (lf 1622158) (lf 16712016057)) (node (node (lf 1171591) (lf 131956831289446) (lf 1171591) (lf 1171591)) (lf 102816485367955) (lf 66526426767385) (lf 3359031)) (node (lf 118209782210711) (lf 136901614280857) (lf 15101296856) (lf 3244399)) (node (lf 87421510402190) (lf 1728707) (lf 9298240007367613317292) (lf 102265185058846))) (node (node (node (lf 40133852274697) (lf 14631329882) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 133605361377491) (lf 139104060407996)) (node (lf 3422740499) (lf 7852204085) (lf 136904298930329) (lf 3506497)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 1892455) (lf 3424633)) (node (lf 352291) (lf 14430052551) (lf 1990771) (lf 12482723875))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 14564368595) (lf 3244303)) (node (lf 1243039680132456466) (lf 31339772796951) (lf 1810525) (lf 3162451)) (node (lf 12550627475) (lf 12685107381) (lf 127008828350631) (lf 102264245534736)) (node (lf 1876149) (lf 14564270279) (lf 112434676543674628493180980) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 893005) (lf 1892535)) (node (node (lf 9731956875) (lf 136354475212896) (lf 9731956875) (lf 9731956875)) (lf 132504104607913) (lf 972895731106496662) (lf 3326245)) (node (lf 87421443301523) (lf 66524816023577) (lf 15101305045) (lf 3539297)) (node (lf 103364428988556) (lf 106115490054320) (lf 15839346858) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 119859653066816) (lf 4765048839) (lf 4765048839)) (lf 12550758539) (lf 7584096329) (lf 2072701)) (node (node (lf 97316511015053) (lf 133057014022256) (lf 97316511015053) (lf 97316511015053)) (lf 133603213631667) (lf 119311441764505) (lf 3522871)) (node (lf 7896026205551422750854) (lf 9150449853405433594024) (lf 1859683) (lf 3482023)) (node (lf 87421510402190) (lf 1679555) (lf 7584194665) (lf 117658348077086))) (node (node (node (lf 110511187370119) (lf 15435874371) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 8043744303020015894674) (lf 3227907)) (node (lf 10134659219) (lf 12416622771) (lf 1794139) (lf 3195205)) (node (lf 32437673615379) (lf 1548349) (lf 7047274567) (lf 3187075)) (node (lf 1400995) (lf 15503909063) (lf 1666395641519816754) (lf 1335363))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 14832836821) (lf 3375385)) (node (lf 14295441557) (lf 1396146674501730326) (lf 68725718605909) (lf 3490135)) (node (lf 14698373275) (lf 16980091067) (lf 66527500755017) (lf 117657408552976)) (node (lf 56628540137479) (lf 14564270217) (lf 139104664576181) (lf 16912449571)))) (node (node (node (node (lf 1597579) (lf 119859250413626) (lf 1597579) (lf 1597579)) (lf 15637749927) (lf 13758980237) (lf 66528305946681)) (node (node (lf 10671497359) (lf 16107044965) (lf 10671497359) (lf 10671497359)) (lf 1466419) (lf 66526963769431) (lf 3244331)) (node (lf 100615985504407) (lf 106115288719541) (lf 16980353237) (lf 3309923)) (node (lf 990895282450497676) (lf 12953518256) (lf 13429734148748914294828) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 1728595) (lf 1711436585662906428)) (node (node (lf 79724123619464) (lf 138554706460786) (lf 79724123619464) (lf 79724123619464)) (lf 8929043885775664726162) (lf 136903762043081) (lf 3391803)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 827491) (lf 3506547)) (node (lf 35736342749201) (lf 1876169) (lf 7584161841) (lf 15369224222))) (node (node (node (lf 900812294652502150) (lf 16241279043) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879669903) (lf 5973385299) (lf 3326211)) (node (lf 10403111059) (lf 12685090997) (lf 1558296054712582170) (lf 3342661)) (node (lf 50031738740763) (lf 68723570860085) (lf 6913024039) (lf 3416479)) (node (lf 10773348927599370633250) (lf 1646665) (lf 16309313747) (lf 14630469667))) (node (node (node (lf 9731940491) (lf 14630559834) (lf 9731940491) (lf 9731940491)) (lf 11879686289) (lf 1761367) (lf 3244315)) (node (lf 17044108140563) (lf 828762948696850582) (lf 12839366271999406669900) (lf 3391835)) (node (lf 120407194820747) (lf 139101174472877) (lf 136905372803303) (lf 126453501706256)) (node (lf 15503532199) (lf 1486229663507824650) (lf 9298276040563618513108) (lf 12214362166)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 13624729743) (lf 1693419987324829752)) (node (node (lf 10671480971) (lf 16643981413) (lf 10671480971) (lf 10671480971)) (lf 92487031301390908245950482) (lf 66526963769429) (lf 3162419)) (node (lf 100615985488019) (lf 106115288719513) (lf 6510321753) (lf 3244397)) (node (lf 1288047087694594062) (lf 680003) (lf 16980484301) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 63228026216531) (lf 139104127525053)) (node (lf 1204243) (lf 4094074931) (lf 123709622493337) (lf 3350935)) (node (lf 101715094446217) (lf 1414163272302936090) (lf 1876195) (lf 3342709)) (node (lf 53328528744465) (lf 1026937276964864194) (lf 132506990739632) (lf 136350046027806))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 96768433111182) (lf 6241853525) (lf 3514795)) (node (lf 14161240211) (lf 16443220149) (lf 120960977617050) (lf 3162443)) (node (lf 10671579283) (lf 106115557187765) (lf 15638257831) (lf 83572547584016)) (node (lf 1482921) (lf 860233) (lf 68727597867123) (lf 15435874339))) (node (node (node (lf 13758734477) (lf 133055537627226) (lf 13758734477) (lf 13758734477)) (lf 16174686377) (lf 1540279456911376406) (lf 3473695)) (node (lf 47832447000599) (lf 35737953558569) (lf 139103322218715) (lf 3244381)) (node (lf 10403094669) (lf 9298023808194401697964) (lf 136905372803241) (lf 138548129792016)) (node (lf 15503515783) (lf 1794251) (lf 2040051) (lf 123157516910646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053121708086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 6241755211) (lf 1990871)) (node (node (lf 1215980696489771014) (lf 126458870415456) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 132504104607917) (lf 118211661586583) (lf 3227941)) (node (lf 47830836371463) (lf 35737953542169) (lf 14832853197) (lf 3440993)) (node (lf 12684796045) (lf 1441187618913386528) (lf 15235375275) (lf 105563317338136))) (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (lf 12550774955) (lf 13557612686) (lf 136905641238745)) (node (node (lf 1302671) (lf 133056342933606) (lf 1302671) (lf 1302671)) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3408183)) (node (lf 6715326495144419672198) (lf 106115288604825) (lf 1843420) (lf 3285391)) (node (lf 10671571094) (lf 1859779) (lf 925799) (lf 105563719991326))) (node (node (node (lf 9740205152083657170950) (lf 15033172035) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686285) (lf 120410953375891) (lf 3162371)) (node (lf 3422773267) (lf 4094074901) (lf 136903761928345) (lf 3522881)) (node (lf 972878684850667656) (lf 103366643826842) (lf 7047274595) (lf 3449251)) (node (lf 417827) (lf 15503794375) (lf 64329148555315) (lf 12483584058))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 35737416605713) (lf 14832804051) (lf 3457297)) (node (lf 10268876947) (lf 11437233557518980268054) (lf 53332555817045) (lf 3359063)) (node (lf 14698111123) (lf 139100906021045) (lf 15503777959) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 15638012103) (lf 112434676557187076642734132) (lf 16241680498)))) (node (node (node (node (lf 1597575) (lf 12482797626) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 7315628109) (lf 1761463)) (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 132503030800529) (lf 1777753) (lf 3162407)) (node (lf 100615582834835) (lf 66524279021593) (lf 139103322218701) (lf 3162467)) (node (lf 120956615032972) (lf 106115490054320) (lf 15168258218) (lf 119856968712216))) (node (node (node (lf 9597689991) (lf 123158187999296) (lf 9597689991) (lf 9597689991)) (lf 1532075) (lf 6510157841) (lf 68727329235005)) (node (node (lf 97316511015049) (lf 136355548954736) (lf 97316511015049) (lf 97316511015049)) (lf 133603213598867) (lf 123709622509769) (lf 3211577)) (node (lf 1253401) (lf 9150449853405433594008) (lf 13060754226330580041762) (lf 3359091)) (node (lf 18144022437905) (lf 1745091) (lf 925805) (lf 119857371365406))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 8929188018558074372242) (lf 3260675)) (node (lf 10403094675) (lf 12685058227) (lf 51133398212635) (lf 3227973)) (node (lf 50029859659795) (lf 35738222026805) (lf 7047274535) (lf 3219847)) (node (lf 1466531) (lf 14430036103) (lf 1666395641519685682) (lf 1597603))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 62126769446929) (lf 16443449557) (lf 3424537)) (node (lf 117110136316053) (lf 1396146124410372118) (lf 68725718605901) (lf 3539287)) (node (lf 102815008776339) (lf 12953559221) (lf 66527500754985) (lf 119856431841296)) (node (lf 10847144904496058220550) (lf 15638012041) (lf 134706483601589) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 15906611405) (lf 1693419988130267224)) (node (node (lf 10671497359) (lf 16108003440) (lf 10671497359) (lf 10671497359)) (lf 32439284424723) (lf 53332287348761) (lf 3309867)) (node (lf 118208171548823) (lf 101717107974297) (lf 16980353229) (lf 3342691)) (node (lf 120958896734348) (lf 1597507) (lf 16980517101) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 50033618231379) (lf 1711436585126035516)) (node (node (lf 96766755192972) (lf 138555109113976) (lf 96766755192972) (lf 96766755192972)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3440955)) (node (lf 84122774184073) (lf 33539064487963) (lf 860261) (lf 3539315)) (node (lf 53328528793617) (lf 1745101) (lf 925745) (lf 126454441230366))) (node (node (node (lf 1138699) (lf 16241942642) (lf 1138699) (lf 1138699)) (lf 11879637135) (lf 6241820755) (lf 3350935)) (node (lf 12013723795) (lf 12416622741) (lf 1558295504352788506) (lf 3162439)) (node (lf 50031738707987) (lf 68723570860077) (lf 6912794663) (lf 3441021)) (node (lf 1417379) (lf 598087) (lf 16309313715) (lf 14631067738))) (node (node (node (lf 13758472331) (lf 15369715802) (lf 13758472331) (lf 13758472331)) (lf 16174686381) (lf 48934106587159) (lf 3359007)) (node (lf 30238247673875) (lf 1515577) (lf 12839492374438441812044) (lf 3440987)) (node (lf 120409073868947) (lf 16980123837) (lf 132506789404873) (lf 131951059927056)) (node (lf 100616656707719) (lf 14698520779) (lf 9298276040563618513076) (lf 13087719478)))) (node (node (node (node (lf 1006706695) (lf 131953878499386) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 1654982) (lf 16712114409)) (node (node (lf 1171595) (lf 16644874360) (lf 1171595) (lf 1171595)) (lf 92487031319405306755432466) (lf 66526426865689) (lf 3277107)) (node (lf 118208171532435) (lf 101717107875993) (lf 53332555800609) (lf 3309933)) (node (lf 1288047087694561294) (lf 811075) (lf 16980484269) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 63228026183699) (lf 139104597410012)) (node (lf 1812111379) (lf 3557187605) (lf 136903762026649) (lf 3375425)) (node (lf 828746454143238280) (lf 1414162721943142426) (lf 1908965) (lf 3252619)) (node (lf 53330676293657) (lf 1630279) (lf 132506990739632) (lf 138549069316126))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 11812552846) (lf 7852466261) (lf 3547567)) (node (lf 14161436819) (lf 16443154581) (lf 120960977551514) (lf 3260747)) (node (lf 10671579275) (lf 106115557187757) (lf 128108608413863) (lf 86871082516496)) (node (lf 1876137) (lf 598025) (lf 66528306159701) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 136354072559706) (lf 918828891648401546) (lf 918828891648401546)) (lf 12953460881) (lf 1540278906820018198) (lf 3490079)) (node (lf 30238650327059) (lf 35737953558553) (lf 15101305051) (lf 3277149)) (node (lf 12684845205) (lf 1581121) (lf 132506789159081) (lf 86871619387416)) (node (lf 8486322021408760414342) (lf 14698504331) (lf 2040039) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 7315497035) (lf 1990839)) (node (node (lf 87420906365067) (lf 131956428636256) (lf 87420906365067) (lf 87420906365067)) (lf 132503030833297) (lf 14430134423) (lf 3260709)) (node (lf 47832447049751) (lf 66524816023605) (lf 16980353243) (lf 3490145)) (node (lf 14832279693) (lf 1441187618644951072) (lf 15839543498) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (lf 1417387) (lf 7584096333) (lf 136904835801273)) (node (node (lf 82208726765350394861289480) (lf 136354877866086) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 133602810945683) (lf 123709622509781) (lf 3424567)) (node (lf 7895918115861830975622) (lf 136902151184553) (lf 1843416) (lf 3309935)) (node (lf 10671571086) (lf 630857) (lf 24562761830) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 133605361344659) (lf 3187075)) (node (lf 5570256915) (lf 7852236853) (lf 9150593986187843240136) (lf 3547567)) (node (lf 972878684850651272) (lf 103366643761306) (lf 57731273482311) (lf 3506553)) (node (lf 811043) (lf 13490512007) (lf 64329148424243) (lf 12885426211))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 16443416787) (lf 3178773)) (node (lf 12147925139) (lf 1396146674501828646) (lf 53332555817037) (lf 3408215)) (node (lf 12550627467) (lf 12685107373) (lf 1044962122311188646) (lf 9664225296)) (node (lf 1368103) (lf 13490512009) (lf 139104933028083) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 13087752250) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 14832738507) (lf 1117025763931635894)) (node (node (lf 9731956871) (lf 15435874405) (lf 9731956871) (lf 9731956871)) (lf 132504104607889) (lf 53332287348821) (lf 3309863)) (node (lf 118207768879251) (lf 94300641405253634983526424) (lf 15101305037) (lf 3195235)) (node (lf 120958896783508) (lf 12953551032) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 12885729344) (lf 10134560903) (lf 10134560903)) (lf 1400971) (lf 7584096273) (lf 1711436585663037532)) (node (node (lf 97316510998665) (lf 138554572243056) (lf 97316510998665) (lf 97316510998665)) (lf 6863008549520194945170) (lf 136904298930391) (lf 3277113)) (node (lf 48932092846103) (lf 9150418326558640242840) (lf 16309346531) (lf 3391859)) (node (lf 35736342749209) (lf 1679561) (lf 7584194609) (lf 123155906297886))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 8929206034056095482002) (lf 3285391)) (node (lf 12013707411) (lf 12148170901) (lf 1558296054712647754) (lf 3260741)) (node (lf 32437673615371) (lf 35738222026797) (lf 57731273252903) (lf 3375485)) (node (lf 1859747) (lf 15503777927) (lf 1666395090623021106) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 11216124826914660876304) (lf 14564368533) (lf 3490073)) (node (lf 954862087250813074) (lf 12416639155) (lf 68725987057749) (lf 3293529)) (node (lf 120407194820755) (lf 139101174472885) (lf 66528037642281) (lf 123154966773776)) (node (lf 12282306727) (lf 1044953874296258696) (lf 139104933028021) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 12483076154) (lf 1597587) (lf 1597587)) (lf 11879653513) (lf 14832738445) (lf 1693419988130267192)) (node (node (lf 1187983) (lf 16241279077) (lf 1187983) (lf 1187983)) (lf 63225878470707) (lf 66526426882121) (lf 3326251)) (node (lf 100615582834823) (lf 136901614297269) (lf 9298167940976811344076) (lf 3211625)) (node (lf 1302559) (lf 581699) (lf 16175177933) (lf 133051108442136))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 63227757764691) (lf 139104664527069)) (node (lf 96766755192968) (lf 8929061901273685835922) (lf 136903762043033) (lf 3506491)) (node (lf 101715094462613) (lf 1414163272303001642) (lf 893029) (lf 3178869)) (node (lf 53330676293663) (lf 1876173) (lf 132507057856689) (lf 131951999451166))) (node (node (node (lf 2885787659) (lf 16643981379) (lf 2885787659) (lf 2885787659)) (lf 11476983951) (lf 7852433491) (lf 3416479)) (node (lf 14161207443) (lf 16443187381) (lf 121510733439179) (lf 3211591)) (node (lf 50031738707979) (lf 68723839311925) (lf 128108608643239) (lf 3539325)) (node (lf 1482915) (lf 5973286983) (lf 1099011914909499570) (lf 15033172003))) (node (node (node (lf 11611021453) (lf 126458467762266) (lf 11611021453) (lf 11611021453)) (lf 12953460905) (lf 1540279456911474758) (lf 3408159)) (node (lf 30238650343447) (lf 35737953558581) (lf 123709890978005) (lf 3490139)) (node (lf 120409073868939) (lf 16980091061) (lf 132506789404841) (lf 133050571571216)) (node (lf 12282290311) (lf 1679563) (lf 9150688575524852891828) (lf 117659958689846)))) (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 13557612686) (lf 16712114361)) (node (node (lf 10671480967) (lf 16912449637) (lf 10671480967) (lf 10671480967)) (lf 102816619602099) (lf 66526963769417) (lf 3309875)) (node (lf 100615985488007) (lf 106115288703129) (lf 1585320401323098144) (lf 3342701)) (node (lf 1288046537603203086) (lf 1630403) (lf 139104396091597) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 102157552558725185994768402) (lf 139104597409980)) (node (lf 3422724115) (lf 7852171315) (lf 136904298930377) (lf 3408193)) (node (lf 972861642219094152) (lf 103916399583387) (lf 1941733) (lf 3375481)) (node (lf 53330676293649) (lf 56630687883271) (lf 16175169712) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 11812520078) (lf 6241820693) (lf 3383707)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3342667)) (node (lf 12550660251) (lf 12953559227) (lf 15504007367) (lf 10939924496)) (node (lf 1482925) (lf 7047159881) (lf 68727597867061) (lf 16107044899))) (node (node (node (lf 1171471) (lf 138553095848026) (lf 1171471) (lf 1171471)) (lf 16174817457) (lf 14564384979) (lf 3522847)) (node (lf 47830836371475) (lf 66524816023607) (lf 139103053766869) (lf 3318163)) (node (lf 12684845197) (lf 35738222010417) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 1384489) (lf 1663115) (lf 2040023) (lf 15369420854))))) (node (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 761933) (lf 1892567)) (node (node (lf 9731956875) (lf 133055940280416) (lf 9731956875) (lf 9731956875)) (lf 106114751733905) (lf 14430036119) (lf 3309861)) (node (lf 47832446984199) (lf 66524816023593) (lf 139103322218709) (lf 3514795)) (node (lf 14832607373) (lf 106115557171377) (lf 15839543466) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 12550774955) (lf 6510190609) (lf 1121530463204868280)) (node (node (lf 79724190736521) (lf 138553901154406) (lf 79724190736521) (lf 79724190736521)) (lf 102816619585683) (lf 136903762043093) (lf 3506487)) (node (lf 7896026202252887867526) (lf 136902151184537) (lf 15101296856) (lf 3342703)) (node (lf 10671538318) (lf 11953940565911115726914) (lf 1974385) (lf 13087522846))) (node (node (node (lf 92919001325703) (lf 1876163) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 8929206034056162730178) (lf 3195139)) (node (lf 5570453523) (lf 7852171285) (lf 9150562459341049888920) (lf 3178821)) (node (lf 1269787) (lf 102816283967642) (lf 57731273482279) (lf 3539321)) (node (lf 1368227) (lf 118210990497927) (lf 1666395641519816786) (lf 12886237248))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 35737416572945) (lf 14295916693) (lf 3277077)) (node (lf 12147957909) (lf 1396146674501828630) (lf 68725987057755) (lf 3424599)) (node (lf 14698111115) (lf 139100906021037) (lf 1908841) (lf 13087408144)) (node (lf 56628540153895) (lf 15638143177) (lf 139104664576213) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 15906480331) (lf 2039929)) (node (node (lf 9731956871) (lf 15436914790) (lf 9731956871) (lf 9731956871)) (lf 8855301943827363070096) (lf 53332287348809) (lf 3326247)) (node (lf 87421443301511) (lf 94300641436780481642561560) (lf 16980386013) (lf 3228003)) (node (lf 120958896783500) (lf 12953551024) (lf 68726792233005) (lf 15369175064))) (node (node (node (lf 11208302727) (lf 15369502784) (lf 11208302727) (lf 11208302727)) (lf 12550758539) (lf 1513271052548505616) (lf 1711436585663037500)) (node (node (lf 792713258540826760) (lf 136355683172466) (lf 792713258540826760) (lf 792713258540826760)) (lf 8929061901273753084066) (lf 123709622509721) (lf 3359035)) (node (lf 84628054252200188107210772) (lf 9150449853405433495704) (lf 8929260084949279064226) (lf 3424627)) (node (lf 53328528793625) (lf 1745097) (lf 925801) (lf 10604027934))) (node (node (node (lf 900812294115631238) (lf 16107724912) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879669927) (lf 1744981) (lf 3293443)) (node (lf 14161191059) (lf 16443154611) (lf 1558296054712647706) (lf 3293509)) (node (lf 50029859659787) (lf 68723839311931) (lf 6913024071) (lf 3391869)) (node (lf 368681) (lf 8486466154191170060422) (lf 16443662515) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 123159932829786) (lf 13624369291) (lf 13624369291)) (lf 12953460909) (lf 16443482325) (lf 3522841)) (node (lf 1237015) (lf 100617327796375) (lf 68725987057741) (lf 3359067)) (node (lf 102815008776331) (lf 12953559213) (lf 108807456308923179341512744) (lf 15369109520)) (node (lf 11342766215) (lf 1663051) (lf 139104664330421) (lf 105565330604086)))) (node (node (node (node (lf 873787397950750854) (lf 15369453626) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637815465) (lf 15906480269) (lf 1693419988130136120)) (node (node (lf 10671480971) (lf 16242221170) (lf 10671480971) (lf 10671480971)) (lf 63225610002451) (lf 66526426882073) (lf 3211569)) (node (lf 118207768879239) (lf 106115288719529) (lf 1843297) (lf 3309929)) (node (lf 1288047087694594070) (lf 614467) (lf 16175177901) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 63228026200147) (lf 139104664527037)) (node (lf 96766755176584) (lf 1482805) (lf 136904298930389) (lf 3522875)) (node (lf 101715094462601) (lf 1414163272303001626) (lf 958565) (lf 3309941)) (node (lf 35736342700049) (lf 1876181) (lf 16175169768) (lf 133051511095326))) (node (node (node (lf 1812062219) (lf 16644595832) (lf 1812062219) (lf 1812062219)) (lf 11812552870) (lf 5704933397) (lf 3449251)) (node (lf 12013756563) (lf 12685058197) (lf 120960977617098) (lf 3342663)) (node (lf 10404369013426299748362) (lf 68723839311917) (lf 15638257863) (lf 3383707)) (node (lf 1417385) (lf 729161) (lf 2007157) (lf 15033720928))) (node (node (node (lf 13758505101) (lf 131956025983066) (lf 13758505101) (lf 13758505101)) (lf 11879653521) (lf 1540279456911474710) (lf 3440927)) (node (lf 47830836387863) (lf 66524279136309) (lf 123709890977997) (lf 3539291)) (node (lf 8043618172539877081226) (lf 16980091053) (lf 136905372803273) (lf 136349106503696)) (node (lf 15503646887) (lf 14698520779) (lf 9298276040562678857908) (lf 119858981978166)))) (node (node (node (node (lf 4764803079) (lf 136351925076026) (lf 4764803079) (lf 4764803079)) (lf 1400875) (lf 1654926) (lf 16712016089)) (node (node (lf 10671480967) (lf 16913309820) (lf 10671480967) (lf 10671480967)) (lf 100617462112403) (lf 66526963769369) (lf 3326259)) (node (lf 118208171532423) (lf 136902151184565) (lf 15101296856) (lf 3162479)) (node (lf 87421510402190) (lf 1663171) (lf 139104396091565) (lf 100066161770526))) (node (node (node (lf 7305658333200028598407) (lf 14630469699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 102158438002440724053245970) (lf 139104597278908)) (node (lf 1812127763) (lf 4094107701) (lf 123709622395033) (lf 3440961)) (node (lf 972878684850667668) (lf 846779546229620890) (lf 2007269) (lf 3408249)) (node (lf 319523) (lf 12027736542807803314182) (lf 16175136944) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 11409866894) (lf 7852433429) (lf 3211529)) (node (lf 1220629) (lf 1499191) (lf 120410617757850) (lf 3211601)) (node (lf 14698143899) (lf 139101174472891) (lf 15504007335) (lf 100065222246416)) (node (lf 1876141) (lf 7047028745) (lf 112434528969722038816768052) (lf 16107462768))) (node (node (node (lf 17043571204107) (lf 15033213024) (lf 17043571204107) (lf 17043571204107)) (lf 16174686353) (lf 14564384967) (lf 3178789)) (node (lf 47832446984211) (lf 66524279136297) (lf 14832853205) (lf 3375457)) (node (lf 14832328845) (lf 1441187618913452080) (lf 15906660555) (lf 100065759117336)) (node (lf 3288670247) (lf 14698504331) (lf 2039991) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d62d180950ee1 0x1aec339c7570ce5 0x107a45cc197116f 0x127c3c848bb80d2) (w 0x22fe3ab86ba917b 0x107a460c151032d 0x196c36148c3812a 0x229445e88828d87)) (q (w 0xe1432c86c0917b 0x1d0c3a048c58cf6 0x1854464c6bf118f 0x54440948cb870a) (w 0x233e25983b8919b 0x1d04468c7430e05 0x21d40a8881891a7 0x235e33986fe91ab))) (q (q (w 0x1aba46cc7570e79 0x10b43b846af8eae 0x10b43ad48db9142 0x1bf434348dd8f6a) (w 0x237e1d381d10d9e 0x135a46cc8d90d41 0xe8c2c248e187f2 0xeec20d48e3873e)) (q (w 0x239e1e4841a91cb 0x19f2474c067083d 0x23c210467d8cb6 0x23b6115825e91d7) (w 0xe12477c1590349 0x41446048f18b66 0x23d61dd842091e7 0x108247bc22b0f41)))) (q (q (q (w 0x43c0d348f98126 0x23f60a8819891f7 0x23fe0da81b10ed9 0x24060e582ab002d) (w 0x19fc34cc7490d31 0xb92481c1d10532 0x156c2be490585fa 0xd3c1bf490787c6)) (q (w 0x6bc07a819a86ff 0x242e16482ac9213 0xcd4486c6af0d75 0x243e0da834f0702) (w 0x16da488c6770335 0x13e429149138b26 0x245e2c98584922b 0x24661c188b70335))) (q (q (w 0x246e41c835d1041 0x149248ec31d03c5 0xda4404491f897e 0x1c0248dc91b06e6) (w 0x1492490c74f0ea2 0x44c0d349238982 0x249e08981a2924b 0x5a494c0a30349)) (q (w 0x1d32495c83d0f9e 0xc6c09d492d8cba 0x1c163838704925f 0xa241c849318d82) (w 0x24d632b86a49267 0x24de3a787510d79 0x24e60b18167002d 0x1bfc49dc7570ddd))))) (q (q (q (q (w 0x24fe32c86b4927b 0x19d44a0c7510d61 0x24fe49f86f49287 0x20343e189391021) (w 0x21043e98016928b 0x5a40b081650fa7 0x216c00b4945928a 0x1f1c00b49478fd6)) (q (w 0x211400b47c7904a 0x1f0c00b47d78fae 0x5640ad87c3901a 0xee428585229293) (w 0x252e29284bf0972 0x253628585070771 0x233a48ec3231239 0x21cc4a548cf8952))) (q (q (w 0xe8426b494f9082 0x1d5c3504951873e 0x254e46486168d43 0xba44aac6a10d75) (w 0x256632c86a692af 0x256e29e853f0c75 0x19dc4aec7430dcd 0x1b8a4b0c47912bf)) (q (w 0x258e39e86e38eae 0x4a24b2c9350ced 0x1efc00b496781a2 0x44409d47bf8fe6) (w 0x9bc1c749698632 0x21aa4b6c37112d7 0x25be41387f505fa 0x2012280c5010771)))) (q (q (q (w 0x25c63fc87f50922 0x19ea3a7c7510e9d 0xbf444446598cb2 0x1a0233dc7f91056) (w 0x1aae0e886ab0e96 0x1f3c1ac827503c5 0x25ce120880f10c6 0x24724bac0990349)) (q (w 0xd6c1af889f0fd6 0x25e6051825a92ef 0x1a1414d864d0d35 0x218c3e781e28c9b) (w 0x25ee36383a68f9f 0x25f60e481cb0681 0x25fe29e853f0c79 0x78a48ec97d123a))) (q (q (w 0x24743f5c89f0fd6 0x1a2244fc31d0646 0x97a329c1d10ca6 0x68a344c2290136) (w 0x25f60b5891d8212 0xe0a4c0c06d0681 0x8ac12b49839262 0x5bc04b81a8930b)) (q (w 0x262605181a8930f 0x1a8a4c5c27d0715 0x5b40d1498d9282 0x26463a886f0931f) (w 0x265626789938dca 0x133a4cbc3c90841 0x253429149998872 0x1a943a189109337)))))) (q (q (q (q (q (w 0x107c20685228d4b 0xe741e749118146 0x267e4b0819a933b 0x268642585a3109d) (w 0x21d24d1c1f704bd 0x269e45189a58872 0x9cc2de823f04ad 0x26ae462819a9353)) (q (w 0xe3a4d6c3e70b7d 0x1874195832d0426 0xf3421049af85aa 0x26ce2b385be9363) (w 0xcae19781d90655 0xcbe0eb81dd0659 0x1cba358c6b10669 0x26d6359872f8e86))) (q (q (w 0x1aec3abc7570e55 0x26e610c85be936f 0xca24ddc3cb0841 0x106a4dec1d703ba) (w 0xe024dfc39d073e 0x270e31889c1926e 0xfcc20c88cf0911 0x2716221810d09be)) (q (w 0x1cb44e3c7510d45 0x106c24084de9393 0x24b6496872a8903 0x219a4e5c21907d9) (w 0x195c3a949cd885a 0x228a32bc7410c62 0x21a23a0c6070c06 0x1d063a088650c02)))) (q (q (q (w 0x1cfa4e7c03b0841 0x1d2432149d18e9e 0x744001867f13a7 0x275e2ed861693ab) (w 0x1ee24ecc49f0c2d 0x1d4439649db8bb2 0x277613085bc8e5b 0x21942ec85fb10d5)) (q (w 0x17224efc74110da 0xa44395c65d0e56 0x16342db49e18d76 0x27961f4804e93c7) (w 0x22944f3c60710d5 0x17ec2fe886493d3 0x276c3dd49e993d2 0x27ae2bc85be93b7))) (q (q (w 0x27b62fc85fd10d1 0x27b4457860310d5 0x1fd4302886893db 0x182c301880293df) (w 0xa4417849ef93de 0x1914321800293e3 0x19161fd841e8c87 0xbac180829513d9)) (q (w 0xf421049f385d2 0x27de2ec85ca93eb 0x27e617488d90c31 0x97a4fdc9f504bd) (w 0x1e5a4fec1c70392 0xce24ffc2fb05fa 0x28449c4a01921a 0x196e32d86b69273))))) (q (q (q (q (w 0x276235bc5d90c61 0x28c20f49d98602 0x73429c852e9407 0x281e357874c940b) (w 0x162a504c09f034d 0x108a505c06d00de 0xfe420f4a0d87f2 0x12061fc8480941f)) (q (w 0x2846034806b0b15 0x97a509c5930b0d 0x97250ac1e5043e 0x8ac12d4a17807a) (w 0x175c1a4863e9433 0x28762c9863a9437 0x1e8a50fc42d0f69 0x17f43fa4a2185fa))) (q (q (w 0x27343b44a238bfe 0x289e14a85cc944b 0x14ba514c42d0ed1 0x14ba515c5fb0bf2) (w 0x1402516c6050c12 0xf0420d450189fa 0x25564aa82e6945f 0x4342444a318702)) (q (w 0xcd2519c015119e 0x96a51ac9f3131a 0x96a51bc23d0482 0xe40fd4a398416) (w 0x28ee12d825f0416 0x2ba51ec295066d 0x15cc2db4a3f850e 0x290e21688a89483)))) (q (q (q (w 0x1902522c2610b7d 0xe8426f4a4788de 0x1d243704a49873e 0x175c30b46e18d8e) (w 0x29363a486d89497 0x69a527c4f90a3d 0x27c47d4a518146 0xf941f1821c91f7)) (q (w 0x294e1808836843b 0x108a52ac44109bd 0x13dc1dc4a578792 0x296e23483b894b3) (w 0x1a8c10f86550d61 0x16f410b857c8cab 0x11ac1dc46b18b6e 0x11ac1f483b894bb))) (q (q (w 0x129425583b894bf 0x12f625e83b894c3 0x1bc2531c3e10771 0x16344ee49c7938e) (w 0x13d627a8a5893bb 0x176452cc4970c2d 0x299e116825e94cb 0x5a534c0a30845)) (q (w 0xe3a3bec7870efa 0x18ca535c39105a2 0x1b1a32ec65d0e9a 0x274e1d3800313a6) (w 0x242c15682cb0719 0xe34109832c9217 0x2140d24a6d871e 0xecc263852494df))))))) (q (q (q (q (q (q (w 0xaa41a34a71875a 0xe44120838c94e7 0x29de235863a94eb 0x69a4c1c9830a39) (w 0xfe420d4a798132 0x29f627c863e94f7 0x65a326c64d03a1 0x15845024a7f81ee)) (q (w 0x1d463a886749503 0x14be30186070a5d 0xa5426789c705cd 0x250c19c49c78872) (w 0x1a9635282e69507 0x1bba4a9c9530701 0x16e232ec4cd0cba 0xf940284a858512))) (q (q (w 0x15c42df4a878062 0x1bc63a886f09513 0x1d460a884d11182 0x1b1c3a486d907e1) (w 0x12e41dc46c7874e 0x9844d946d9897e 0xc241c286191367 0x12f625b84bc9517)) (q (w 0x2a3616782d90681 0x29fc07b849312c1 0x2a4627384d0951f 0x23a251cca3904bd) (w 0x24f428e4a9380de 0x1cc254bc4cf152b 0x2a6637a85c70e0e 0xfc432886b90db9)))) (q (q (q (w 0x16642c24a9b8006 0x69254fc3f5153b 0xff42c54aa182be 0x67e042819e9547) (w 0xb9a4acc9590dd1 0x2a960cb896592ca 0x1b9e37388d10a39 0x11dc468c95f0335)) (q (w 0x25864b08196954f 0x8bc5394aa9820a 0x2aae1b9838c94e7 0x502556c35d0719) (w 0x1b441d340eb81d6 0x2abe49b86328da3 0x1ba2558c9210c59 0x1b1435446e98e0e))) (q (q (w 0x2ace23485228d53 0x2ad620f80370835 0xa242df82190721 0x2ae601d81a6956f) (w 0x122c28f4abb8842 0x2afe144838a957b 0xf3a560c6a905d5 0x6621e7c41b156a)) (q (w 0x4140cb4ac391ae 0x2b1e209851e958b 0x178436786fd0e6d 0x257423b4ac9874e) (w 0xe9a566c7031597 0x22ec2c446cb8d96 0x2b461fa83ce959f 0x13dc26b4ad38772))))) (q (q (q (q (w 0x5442684ad587ee 0x1b3e36783a695af 0x1bd2370c6e1074d 0x5d426f46f58e0e) (w 0x1bbe45f86ee95b3 0x64245fc10505cd 0xff45674adb80f6 0x2b764648380959f)) (q (w 0x141c31d4adf8c32 0xd241c545078bce 0x2b8623485248bcf 0x11bc28f4ae38a46) (w 0x159c3094ae588d6 0x2ba6503863095cf 0x2a02502c3a31409 0x72c1594a81873a))) (q (q (w 0x17c629f85f08567 0x17d2224c3a10891 0x72c15845f58a7e 0x111e1d084468563) (w 0x1132225c3a10895 0x71c0fd444d8742 0xad60e582b483f7 0x17ca483c53b120d)) (q (w 0x72c15745f38a7e 0xab60e582ac855f 0x16822fbc53f0bed 0x14ec2be45a18a7a) (w 0x297e29f8a5e8afb 0x28b2515c1cd1455 0x7342974a2d839a 0x8860e082208a5f)))) (q (q (q (w 0x17822b7c5330add 0xe5c1f845e18a6e 0x178e29b85e287e3 0xa6a2efc5370bbd) (w 0x70c14c429b8386 0x164629a85908533 0x10fa21ec3990879 0x6fc0f5443f8732)) (q (w 0xefe1ca83be83d7 0x299a295c1c50a55 0x25dc44f4aeb812e 0x25de4fe8a3a913f) (w 0x242a322c0990c89 0x70c481490b8396 0x24e60e489389207 0x27124fec3971535))) (q (q (w 0x193c00149c59492 0x194632880028c9f 0xa323c6470005 0x192c00146498c92) (w 0x192e33f81d08007 0x74233fc68103a1 0x1a140e846818d06 0x74634381d08d07)) (q (w 0xe9a342c6c9074d 0x1c842d243a78d9a 0x1b2639285a48d0f 0x1692366c7270b49) (w 0x1d0c33545a58e3e 0x198e39486628cd7 0x19ba336c7070cd9 0x1d24385466f8d8a)))))) (q (q (q (q (q (w 0x1b4e3a486d28d8b 0x1692345c7490d15 0x1d2c38645a58e92 0x191e3a586468e0f) (w 0x1a1233fc74b0cfd 0x1cec38746858e96 0x192639d86488e17 0x1b2a340c73b0d01)) (q (w 0x1c8c36d46cb8e76 0xe39180028db7 0xe9a341c7230d05 0x1bf437643a78e46) (w 0x193e37e864e8ddb 0x1a3a367c6fd0d9d 0x1ae434a468f8d72 0x1a7e35c869e8d2b))) (q (q (w 0x5a328c6b90ca1 0x75400b41c7838e 0x7360e6801683ab 0x5a0e4c1c9002d) (w 0x74c00b41cb8396 0x1ae63e4801683a7 0x5a37ec79d002d 0x1f8c00b470d8fb6)) (q (w 0x1c7e3ef80168e1f 0x5a390c7e7002d 0x240f140178eba 0x3e00781e28013) (w 0x78a009c01303c5 0xe6c29541e38f96 0x844483452b8a62 0x1c961d18a2a8e47)))) (q (q (q (w 0x14ba393c3a31459 0xe8c0e6452f8746 0x1ae61c986b8839b 0x1bf20f1c84703c5) (w 0x212c38646fd8f4e 0x1c3e429870e8e1b 0x1c8238fc84f0e3d 0x1d9c00b472190ae)) (q (w 0x1ca60d78a8e802f 0x72a39dc941066d 0x148a3a1c00f0012 0x15ac46f47498a1a) (w 0x193c34e474b8ad2 0x185c4b184768d3b 0xfce1f983ce8ebb 0x186239dc73b0ce9))) (q (q (w 0x1674358479d918e 0x1f2e1ab86528f93 0x56c0d280630315 0x1f6e1b7838e80c7) (w 0x63c06482d701d9 0x1862064c1a30316 0x159c076c3851192 0x1f7e2de85b704c2)) (q (w 0x1f8e33b84971595 0x18b22f3c2f30bcd 0x2b841dc47e78b1a 0x1d7607c875c920f) (w 0x16f2515c6f1099d 0x227c1c64a2d8b2e 0x1196232863e913f 0x18fa51dc2951549))))) (q (q (q (q (w 0x8fc2d04a8f86d2 0x2b2e2c2858b1537 0x11da3f1c0f70fc5 0xd40e34ae181f2) (w 0x1d76180875c95db 0x2a9a32bc6570c2d 0x2bbe24b80f70356 0x1cf41c08a1b0c2d)) (q (w 0x2bc637586e30d86 0x2bce2c886cf0e35 0x11d457ac54f0b8d 0x2be61fc84da95ef) (w 0x185a57dc08b034d 0x29fa57ec2e70b8a 0x11844704aff8356 0x2c0e20289fc9603))) (q (q (w 0x18bc582c3490719 0x184c30b85a905e6 0xe3a583c73d0e9a 0x136a584c28306b6) (w 0xfe45654b0b828e 0x2c360a38ac49597 0x1902587c5970b71 0xb642fa4b1185b2)) (q (w 0x185409686129627 0x2c5e39786f2962b 0xe3258cca990999 0x2c4c3204b1b8632) (w 0x10342c24b138c76 0x10fe370843e963b 0x2c7e28885130771 0x2c4c53bc46914ed)))) (q (q (q (w 0x18c411c85909643 0x1c642c84b238c5a 0x2c9630386b08e33 0x184c316856713c5) (w 0x2c9e146838e93c7 0xf8c2db4b2986e6 0x2cb614685be9657 0x184c30c82c10bc1)) (q (w 0x171c063843c965f 0xfdc2c2443d8b92 0xa341c84b318b2a 0x2cd6490851c9667) (w 0x24c428e4b378c62 0x1c6c5914b398702 0x1b8421e471b8d9e 0x1b8634681ea887b))) (q (q (w 0x1472591c35f0689 0xb2c1584acd959a 0x2cf61a383451677 0x16da59fc3e71225) (w 0x5941a24b4187ce 0x364225422f845e 0xfdc56a8b4389b6 0x16da5a2c3b309ee)) (q (w 0x89c2d047e78fce 0xd125a3c58b0b0a 0x172a5a4c35b044e 0x231c4f14b4b8862) (w 0x2cfc29249e38e9e 0x140c27f83b8969b 0x162c2098a9a89ff 0x1a4411045038b0a)))))))) (q (q (q (q (q (q (q (w 0x24843194a9b8d02 0x2d462ca85b6969f 0xee25a9c5950b09 0xee2253c4b1094e) (w 0x135a258c4c30976 0xd3c1c044c39686 0x2d561a783829687 0x18fa1fbc3f71539)) (q (w 0xac254ec5ed06c6 0x2d5e1a0834501ae 0x2d662cd83770c81 0x244a5adc04b0285) (w 0xd3c4c14b5d8ace 0x2d7e2708b589307 0x2c2a5b0c34d0c95 0x1d343f34b6389c2))) (q (q (w 0x167c31e47e789ce 0x2d9e1fa841a96cb 0x11d45b4c3ef11c9 0x2db604981a496d7) (w 0x13325b7c3ef0835 0x1b8c49d847516d2 0x140c1d984c296d3 0xf841e74b719596)) (q (w 0xe941df4b738836 0x2fc32889fd0dae 0x1334267802700be 0x237a02fc47708ea) (w 0x18419d43a583fe 0x9b433f869691bf 0x1a5e52683f084db 0x2b82526c59b0c79)))) (q (q (q (w 0xfe45b84ae18926 0x2dd62eb862696e3 0x267401d80310281 0x2de627f84da96ef) (w 0x11dc23a8027077d 0xee42cc8b12804f 0x17e21c805e96f7 0x1c0a3f3cae70fcd)) (q (w 0x278e28e870113c6 0x1c6e31684090e35 0x22ee1fe88bb0b15 0x164c59f8a770989) (w 0x1f9e39e87e695cf 0x1f9c371875715ed 0x2c0257bc4390bb2 0xf0c20d4b0188d2))) (q (q (w 0xfe458084c516fb 0x2e061fc88e696ff 0x14725a9c3f516a5 0x1a1436a48d391a6) (w 0x99413486529707 0x184a134c38504cb 0x16ac2d7862d13a2 0x4140cd49d18bb2)) (q (w 0x2da621c8b68970b 0x2e1e36787370bbd 0x2e1a5c4c40d14b5 0x107a22dc2c508b6) (w 0x116c3164b8787fa 0x5cc26f445b8c66 0xeb45684b8b888a 0x2cfc53b83b895a3))))) (q (q (q (q (w 0xecc2624b8d8b26 0x9241c74b8f875a 0x2a125c8c2830b7a 0xaac1a34b938aea) (w 0x1344378819c8557 0x164c2de4b9582a2 0x1b8c49d805e972f 0x1cda5ccc51d0dfe)) (q (w 0xf3421147378d9e 0xd3c14a8a309737 0x25ec36980269463 0x2e7e3748730973b) (w 0x2e861d9859d1625 0x11da5d1c3c50841 0x5640d04ba58872 0x2ea621c8474974f))) (q (q (w 0x2a9a5d5c5d912a5 0x68a5d6c0f70872 0xdac0c44baf8232 0x13344c9847a9763) (w 0x2ed649f83389767 0x29ea5dbc3e114f5 0x13dc2614bb98786 0x2dea5ddc4bd095a)) (q (w 0x15dc4894b7b929a 0x2eb60d58bac977b 0x16da5dfc0f50d49 0x112a5e0c3b90826) (w 0xb541c64bc381b6 0x2f1e59a862c978b 0x1fe25e4c093034d 0x10b43af4bcb885a)))) (q (q (q (w 0x260e2738982979b 0x1efa5e7c2290689 0xc244024bd182b2 0x2f56115834697a7) (w 0x2f425ebc21f04b5 0x2abc5aa4bd182b6 0x2f6604d841e955f 0x2f6e24f83091671)) (q (w 0x2f760a4814d0ca1 0x2f7e18283550701 0xe04160c2c10c61 0x28045aa4be186aa) (w 0x14344834be3869e 0xe025f2c51f120f 0x230a181c34b0606 0xb2c1a34be787ea))) (q (q (w 0x7ea5f5c34517d3 0x96c12f820b13ea 0x4c00787be97db 0x28c2104bef8ffa) (w 0x13ac2748b8297e3 0x24ec371805f004e 0x17642e3405f8872 0x2fce53d87f69707)) (q (w 0x2f325fac3e109ce 0x2cfc4008421012a 0x2f361f08bf5100e 0x2e7448984251001) (w 0x2c642ec85db100e 0x9c36a87070a56 0x10e426686f312ba 0x1fd41f78b7f0fee)))))) (q (q (q (q (q (w 0x181c20d8803100a 0x1fc43ff86010bf6 0xf9c1e8848b0ff6 0x2c665e6851707c2) (w 0x51c3f68beb17dd 0x23f4122825104f2 0x19f42df85b70332 0x1fdc0d9851d0e12)) (q (w 0x2541fc879f0ebe 0x106c03e80a30142 0xf841f3848b0842 0x2c642d18801179a) (w 0x6c418489aa9633 0x1e7c3af87ef01ee 0x984051809504fa 0x1d7a5bfc07d0b7e))) (q (q (w 0x180404a8803175a 0x168c05187ff0f3e 0xfe43fb8b7f1002 0x1fd4210807d0836) (w 0x12fc25588050efe 0xf8458c87f9097a 0x1ff43f983ad07ce 0x9f412b4b198916)) (q (w 0x176427389e296ff 0x2e760048bee93c7 0x16f41c882490646 0x1fbc146838f06d6) (w 0x6cc0da877f0ebe 0x28725d6c7fd035e 0x15c43118a05163a 0x188e4898593171a)))) (q (q (q (w 0x1d7a58ec61f0b6d 0x6bc0dc879f0126 0x10845b486ff0a3a 0x1fe43bf87f509ce) (w 0x165425e84b1094e 0x1fcc3118807163a 0x129e401848b0ffa 0x17643f38af700bd)) (q (w 0x1d7c59687ee80bf 0x233c3bf81b90376 0x159c1ec805f0fea 0x18b43a988c70c26) (w 0x1ff43f984e713c6 0x122c3fd87bd0fe2 0x148c3fc405f8bb2 0x17e234805f0fcf))) (q (q (w 0x16542c983b9100e 0x2c643fe87f30b1a 0x139c3f349e39006 0x16141f784cd09c2) (w 0x2bde21c85c70a52 0x1d5c57b8b250fe9 0x1764309873d1276 0x16dc2b388030916)) (q (w 0x1ff4253880513c6 0x2c945734af79632 0x201c5c68ba1129a 0x129c40289e315ee) (w 0x129e58c87fd0fe6 0x15c65a8857115a1 0x95a4f1c1470671 0x129c5f945598ab2))))) (q (q (q (q (w 0x2b9e1088256894f 0xa945f782790b7e 0x165c2bf85810baa 0x11ac23085f90d62) (w 0xff405083b90f7e 0x1fcc20d842107ea 0x2bde2538b190ffa 0x2bda592c2510b11)) (q (w 0x2f2a253c4a70c02 0x10e4577877f0db2 0x17ec30388050fea 0x1f404a879f0ebe) (w 0x2c043fb842117e2 0x18044018b670772 0x129c40085a30ffe 0x129e3f987fd1632))) (q (q (w 0x97257bc4e71731 0x8ac1a24bcd811a 0x2fce04d842297df 0x2fd651c81fb04bd) (w 0x18fa5fbc5610b15 0xff45ec4bf98596 0x2e343118ba097b3 0x2e6427084e7100e)) (q (w 0x1fc43fe87f31006 0x1d7a311c48b0f7a 0x1b1c3cf842b16da 0x51c0a881550802) (w 0x1fe427384cf099a 0x1fec3f8844f1566 0x2ea437289910872 0x2ace25383bb0916)))) (q (q (q (w 0x2d4c2ca87250d61 0x1ff43ff85a31002 0x2ff62ae858497f7 0x2ffe5d484391329) (w 0x104c2fd85230989 0xf241fa83b317fa 0xece2538b1917f6 0x139c26683ef17f9)) (q (w 0x1fbc583868697f7 0x185c29583090e16 0x20143bf85d90b8e 0x2fec3fc84bd0db2) (w 0x1b9439689910872 0x1fdc5d486e30e7a 0x129c1dd848b1602 0xecc1dc8a77100e))) (q (q (w 0x15043f987fd1632 0x200458e86b0960f 0x2c6458387ff0b46 0x97a583c8030ffa) (w 0xf455a8b1d8b02 0x2c64253899d006e 0x188a5fdc7f5160e 0x12ec3fc877f035e)) (q (w 0x17c40244bb896e 0x16345fd85410976 0x1fdc40187f5160e 0x2c641d983b91602) (w 0x27f202fc7f30ffa 0x9240c944bb80b6 0x18a402f85a10496 0xecc1dc846d08d2))))))) (q (q (q (q (q (q (w 0x2c1c3f987fd1632 0x6d4279405f8fea 0x1b6c08186fb1182 0x100c03083f113fa) (w 0x5445ff84d30672 0xda41b987ed0fde 0x196c33e84390f7a 0x2ea437289910dd6)) (q (w 0x1efc05c8349100e 0x20042d187ff079a 0x17c4038b8d0c7e 0x129c1dd848b0fea) (w 0x11ac234844f17b2 0xecc1dc8b010fee 0x200c3f987fd1632 0x129a02fc4a708fe))) (q (q (w 0x11fe5fd824b88fe 0x201c53b8b1d083d 0x97c11587ed1566 0x92c3fa80a30ac6) (w 0x2c043fb805f0f3e 0x1ff458c83b30772 0x11fc25388030fe6 0x139c5d6851c80bf)) (q (w 0x8dc063890288ff 0x2a5c3198381040a 0x5441a78b55066e 0xe0a279c4e717c2) (w 0x2012311c63313ba 0xe2c17986250c32 0x159c2c686330692 0x122c13e85bf0b7a)))) (q (q (q (w 0x1b6e01e825e8c4b 0x8ac1a08901006e 0x13cc31187ed0692 0x1fcc5d686250fde) (w 0x139c2e084a70ff6 0x1d3c384865b0d86 0x11fc38188c70e02 0x2e344038bd90916)) (q (w 0x18043ff85a31002 0xee458087f700be 0xecc3f987fd1632 0x106401e8b1c806f) (w 0x29841e786b1133a 0x168c40084a7097a 0xecc02f86010ffe 0xece3f987fd1632))) (q (q (w 0x92c0518ab91339 0xecc3fc80370f3e 0x129c58c805f0c02 0x136c06c84d6806f) (w 0x92e07b899e80bf 0x6921d9cb510979 0x24f4266447f82ba 0x264c23a44a78a3a)) (q (w 0xa8c1a044f389a6 0x189639b8b2e8c47 0xe4237dc7fd1739 0x24f614387378646) (w 0xdac4cfc31d0719 0x1f6e14087da93bb 0x1fe44fec0370a49 0x10842068a6294ef))))) (q (q (q (q (w 0x1d2436c440d883e 0x2ace1b5838c94c7 0x2c40598215150d 0x124c5118804950f) (w 0x25412e4ab9893e 0xdbc1b586fa960f 0xf3c2fe857c9633 0x7ea2abc55707c6)) (q (w 0x32c0c94b1d8ac6 0x121c09340cb831e 0x8440fd44878076 0x2d460f88256965f) (w 0x2e761a280d70681 0x2eb618e83230df5 0x13625fdc3cb11d5 0xa542e44bfd8a02))) (q (q (w 0x1d6c50f87ac97ff 0x300616782b0943f 0xe0a601c2730b79 0xbec3c64a019402) (w 0x255e4ab8384980b 0x72a603c11f0fad 0x46c4c74c0981a6 0x7240e3825e931f)) (q (w 0xe741cf8a689817 0x303e05189ba981b 0x2aea4abc2fb12ad 0x46c0d14c11813e) (w 0x1e2408d877c9827 0x305e1fc858a982b 0x172a60cc9b50b95 0x16342c44c1b852a)))) (q (q (q (w 0x307e14a82e4983b 0x2752610c2cf0c79 0x224a4eac39b0a62 0x9242d04c238b6e) (w 0x307610f8c1c984b 0x2b64225846309b5 0x14006812695b3 0x112e231844a984f)) (q (w 0x2ff2614c3e30841 0x29241d784fd08ca 0x176424f865688cb 0x195e04f89b089fb) (w 0x26725fec3e31339 0x56c0d24c2b87c2 0x30be2bb85b6985b 0x103e2c3840f0b15))) (q (q (w 0x2da618c10508ed 0x6cc3b14c3380ee 0x26aa61ac82b0f46 0x165c2c34c3781ea) (w 0x2dc47f8c349873 0x30f608286a49877 0xd1261fc8db1105 0x30962078587184a)) (q (w 0x20d2620c64f0d25 0x1c3a621c77504f6 0x311644b800f0012 0x311e13a826f0011) (w 0x312613a826f0e85 0x205c00780090f85 0x7240e382569897 0x31360f1800f0012)))))) (q (q (q (q (q (w 0x96c12b806715d9 0x312e0098c4a95db 0x3132627cb9d15d9 0x313c1a24c4d8026) (w 0x1ec46268223189f 0x3c37e4c518f4e 0x1ec400987b10012 0x18f423785f498a7)) (q (w 0x4c3e3446f8c82 0x31564178009001e 0x315e04b809d0f8d 0x209a62cc8d30c2d) (w 0xb441a04c5b8922 0x84c106825698bb 0x31861b38b5698bf 0x4f22faca470be9))) (q (q (w 0x89412f40498092 0x318e2cf8c02948f 0x894632c59b0b0d 0x88c51b834498cf) (w 0x31761648c5c98d3 0x1d822f9c5f50be5 0x127c3c545f5885a 0x164c2dc4c6b90f6)) (q (w 0x304e0ac8c1298db 0x2740488097002d 0x31c604e81a898df 0x2e92639c4e7152d) (w 0xd641c646e78dce 0x31de1158c5c98eb 0xcfa63cc04b0169 0x9d400983590542)))) (q (q (q (w 0x1ea19fc25104de 0x10560c4818d082a 0x23b263dc22b0b15 0x313263ec1a70072) (w 0x31fe1ad835918be 0x2af2640c3250721 0x321630b8c8389c2 0x31de1ac8c770719)) (q (w 0x972643c1f904b9 0x314a644c0330072 0x30e2645c27904e6 0x23c37e4c8d844a) (w 0x2c4450e4c8f8112 0x9e42df4b118b26 0x324e2c9863c9923 0x1eaa64ac16909b1))) (q (q (w 0x125c3ae4c9789ce 0x326621c8bb28ebb 0x326e40f84970f01 0x327624884970f19) (w 0x32743cb84931111 0x217c24f8788993f 0x328e64f886b1943 0x221a652c92d0c5d)) (q (w 0x20da653c7950926 0x316e2ff860b18b6 0x32a61b7836b18a5 0x1904032841700f5) (w 0x149220bc18d0326 0xa0c6294cab8db2 0xc7c6294cad8512 0x18043db4caf864a))))) (q (q (q (q (w 0x2e945cf85cc9963 0x84412e4b9f8872 0x8a46044cb3842e 0x1b7265ac343068a) (w 0x6f43d646dd8d2a 0x1bea47fc8ff0eb6 0x148a65bc281050e 0x14346554cb989f6)) (q (w 0x32f607381449977 0x37c14885d705b9 0x17be2f783b8997f 0x330625883211979) (w 0x330e084810f0f7d 0x15f41f383eb0289 0x1c9629c8724998b 0x14ba393c5390e4d))) (q (q (w 0xc645d6452f8a72 0x2eb647f8c348633 0x328258ec03d1639 0xe7c5c44c35993a) (w 0x323e0498c8e9713 0x1d0a64ec1111985 0x43c57d47438026 0x27560e289d49943)) (q (w 0x10fa2abc39d0aad 0xe5c363443f8732 0x30ee0ca8c3a8d8f 0x1192206c4690819) (w 0x7846604465876e 0xfce1d683f29983 0x2eea3a5c5330e95 0x78c3a144b7896e)))) (q (q (q (w 0x2eee0dd8bda8e87 0x20e32486610105 0x230a330c8171895 0x13e402f4bdb87f2) (w 0x312e01c81a689f3 0xdac07281590829 0x156c59740e5801a 0x160412d4415807a)) (q (w 0x14ec29e85b88ab7 0x331e1248c029987 0x134a664c159175d 0x10b44414b6f96de) (w 0x4440d14ccb8ee2 0x333e1c3863c999b 0x302a668c09f1745 0x69c669c119023a))) (q (q (w 0x28404d86fc99ab 0x273e05089ce99af 0x3356128822d19a9 0x16862c3840f0b41) (w 0x3c66cc0131815 0x9bc13a81e3188e 0x3c009870c99b7 0x337613a826f188e)) (q (w 0x337e44788310622 0x2400780130e41 0x2e9442f4ce19136 0x33964438ce390de) (w 0x339e43485d910d9 0x1862674c3f91569 0x26e419648d391a6 0x33b62cf85bc99d7))))))))) (q (q (q (q (q (q (q (q (w 0x1082677c3491315 0x1902678c25d0e46 0x10e42e34cf38b3e 0x33de2bd85be99eb) (w 0x167e2cf85f316c9 0x7325b2c50d14c1 0x14e4004800f0026 0x33ee14e874299f3)) (q (w 0x22a20e3c013038d 0x108a67ec8ad0bb2 0x201250bc0a1142e 0x9d41c54cff8bb2) (w 0xe7420d4d01864a 0x94420f4b7396e6 0x2e6e0508b9a9a07 0x2d1a682c22b189d))) (q (q (w 0x2d1e1d1839f0752 0x27ea683c5610839 0x28142c349fb8142 0x342e13f825a9a13) (w 0xd02686c08d04bd 0x125c5d242a98552 0x34460fa825e9a1f 0xd02689cc8b04ad)) (q (w 0x28444764d15854e 0x168412285869a2f 0x24b649686b69a33 0x248628e89210d6d) (w 0xa2468dc5750b7d 0x347e13a8b509a3b 0x168c3d948f791ee 0x23de3da88f71a43)))) (q (q (q (w 0x16fc108822b1a25 0x314c19888f70512 0xf3a47bc35b06b2 0x344e1fc8a7b073a) (w 0x27e2691c22b1a3d 0x27e6180849701f2 0x1722692c29505cd 0x317c67c4ca5994a)) (q (w 0x24dc35b4d2798ba 0x47c60a4d298706 0x4c3be4c1588e2 0x1e3c004878f001e) (w 0x10c460c833a9a57 0x306626d84d7028e 0x722696c2231739 0x284a697c0130012))) (q (q (w 0x3c0048d318392 0x17b467c81e30026 0xa0c55f8c930a7e 0x33e46984d338716) (w 0x34c61b6837103c6 0x34d629d853d0b6d 0x34cc1b8836d0012 0x34c469a800e9a6f)) (q (w 0x34dc699837106da 0x34c469a80129a63 0x34c6699836d06e2 0x34c4699c28913d5) (w 0x34de39786769a63 0x18742c98ccf0b71 0xd0230ecd310c42 0x330c626462186be))))) (q (q (q (q (w 0x79410f8256999f 0x1e245df87f49a63 0x41407a87889a73 0x4c00487d69a77) (w 0x19403d4d3d801e 0x203a032c193031a 0x34fe3c087a101ee 0x34ec3bf80f70fe9)) (q (w 0x6ac0d7876c9a83 0x351600780169a87 0x1c3269ec8811a79 0x223c00780130012) (w 0x31160098c449a8f 0x31926a4c10505d1 0x22dc5624c65844e 0x353601981a29a97))) (q (q (w 0x353e17d81ad0701 0xcd419b805d0441 0x43408b81c89aa3 0x62403b85149aa7) (w 0x10e460d4d55831a 0x177c34f87389837 0x18fa2efc2bd0532 0x1a7e436885d0a0a)) (q (w 0x218c286883d0db1 0x9ec1c74d57895e 0x356e0488d0a9ab3 0x14926aec281071d) (w 0x2ed42684d5f87c2 0x1fd46a08a3a976b 0x7be0f7825c9ac3 0x20f420d8d5f0771)))) (q (q (q (w 0x13b43674d5f90c6 0x1f2e1aa87ca9ac7 0x6946b2c15b1255 0x13bc27686d09acf) (w 0x35ae1ff858a9ad3 0xd0a6b1c4ef1ac5 0x73c0f542a18542 0xa5460f80251aa2)) (q (w 0x73e35786a11a4a 0x354617f82f70ca5 0x24aa6b6c4d710b9 0x1c40c44d6f82c2) (w 0x35ce03e8a0e9ae3 0xcea6bac1591239 0x339c5ff4d77843e 0x23c4d84bff90d2))) (q (q (w 0x1a2e34581ea9af3 0x35f60128d7b8c96 0x17a6bfc09b04b5 0x7d412e4d8187f2) (w 0x56c5374d838142 0x10be133842e9b0b 0x139c27787570879 0x270c35d8499093a)) (q (w 0x137a21ec3811756 0x361e22285d50b06 0x10041eb823715e5 0x133c28e863308a2) (w 0x1abc37a87050e9a 0x2f8c19c8bb50d6a 0x6d41a784e702a2 0x362e0b18d869b13)))))) (q (q (q (q (q (w 0x168c1bf8a4510cd 0x1d042fc896f198a 0x1aec6a787890c02 0x21740a883390d5e) (w 0x209c1a787f51b16 0x29162e0821f0f52 0x20ec6c48ce910b9 0x362e413821f10c2)) (q (w 0x21926c6c14d0c85 0x14b62968d8f8b46 0x17046c8c5a30e81 0x33142df4d8b9b16) (w 0x353c1bf878904c2 0x364e1a786af0d76 0x217427d814715f1 0x364c19c8af982a2))) (q (q (w 0x25bc6c9c21f069e 0x209c3fa86010bf2 0x36444334d958f52 0x362c42f8d951b2f) (w 0x1ea41168a451256 0xb440ec880f0b82 0x18a41bc82d905ae 0x321435b4a45847a)) (q (w 0x18a4435896f19ce 0x15dc6894c8590d2 0x2d4c42e84b10c4e 0x27a42d188671b12) (w 0x25bc17e87250bf6 0x218c430883b121e 0x1aec6a78789107a 0x209c1a783350d5e)))) (q (q (q (w 0x248c6424d958fea 0x1acc4638d9510be 0x1aec6a787890e9a 0x21a414a83350d5e) (w 0x36663fa8827069e 0xde416c82d1148a 0x1ea44078629047a 0x840cd4a45843e)) (q (w 0xce45ee810105d2 0x35a433986a10d5e 0xe044e1849d0d76 0x20ec435896f12a6) (w 0xd3c3fa87cd10c2 0x1c626cdc827036a 0x364c43347198d02 0x18a457285f69b27))) (q (q (w 0x2b962c0841e8bef 0x24ac19c81471b0d 0x1aec6c5885d0d5e 0x6d42d183811b12) (w 0x209c1a788611076 0x361e4b7822d043e 0x362641e88631955 0x122c42e84fb0a3d)) (q (w 0x19cc335812f1182 0xb7435d86bf01be 0xcac6a081ad1a9e 0x20f45688d890f12) (w 0xd3c4b788270fea 0x16041e740df904e 0x20f42df85bd0af6 0x219c06f87cf04f2))))) (q (q (q (q (w 0x361c42f82250b46 0x17043a086010f52 0xb6c6c940df8bf2 0x17dc2d181d905aa) (w 0x217c4b788270fea 0x37c10f85d71b36 0x170430085f90e82 0xbcc6ca40df8f52)) (q (w 0x183216dc827121e 0x1ea46a787891246 0x32122fbc7f5069e 0x209c1a785f70bf6) (w 0x16342dc88668bef 0x186c4f4862f0b46 0x25bc17e85d704c2 0x6d448782db0706))) (q (q (w 0x1aec3a685f710be 0xcd435986af118e 0x1fd406f8869052a 0x87c3d48827069e) (w 0x9e413987ce81bf 0x203c52280de8b73 0x21740a88a9081bf 0x357a2fbc3ef07f2)) (q (w 0x248e41e83cf075e 0x1654522c3f50b11 0x357e2cb8c02990b 0x18cc27084e71ad9) (w 0x162c2c485d10b1a 0x1af449d874f0bee 0xd3c0da83810d76 0xf442bf86b09adb)))) (q (q (q (w 0x13a4218843f0baa 0x2b5c269829309d6 0x1704357893b066e 0x5441f785f90c02) (w 0x149436c87889b0f 0x218c35d8d4f1b13 0x29726c5c34f107a 0x13a421f851f07a2)) (q (w 0x134c14984e109d6 0x24ec6c3833715ae 0x21740a88d8b0d5e 0x217c49183ef07f2) (w 0x168c4338c851ada 0xd3c41e886310c2 0xa4e2e087410c02 0x10fe01a8b2f0b7d))) (q (q (w 0xa4a491c25704b6 0x209c3fa85f912de 0x362c42f42938f52 0x1ad435786f50bee) (w 0xfe442e8151066e 0xd3c502840f0b16 0x1c4a2fbc869052a 0x2ffc012852b17ba)) (q (w 0x1d5c4828d25066e 0x1f3441d86a10d5e 0x21a414a834f0c52 0x102c2d68af294bb) (w 0x18bc11b845907ba 0xdfc30b86150d6e 0x297435d873d0e9a 0x20ec435896f19ce))))))) (q (q (q (q (q (q (w 0x209c1a7862910c2 0x73a2d6c7f510d2 0x174327868d0d26 0x15042fd85ac839f) (w 0x16b641387f50bee 0x1492149c7a90526 0x355c3c445f794c6 0x320c4e1468d8a4a)) (q (w 0x18a46738bab0d27 0x37c1494a5d90d2 0x17dc42f40df901e 0x1e2441e8863036a) (w 0x51c0d24293835a 0x3444e7892a94c7 0x28c5c381a7034a 0x320e0a3898897ff))) (q (q (w 0x73a6c3c0a3141d 0xcdc19a80bf004a 0x1a843578d25183e 0x9614a83810d76) (w 0x1e2205fc5fb12dd 0x1da449581b71aea 0x73e048809d012e 0x2e9a6c5c06d1255)) (q (w 0x2ffc06f4ba78212 0x96c6448d8a81bf 0x148c42f4d8b81a2 0x7ec62f83909b27) (w 0x250419c821f16fe 0x1f405088fd0cea 0x1f3a5bfc15104fa 0x23046a0873714d6)))) (q (q (q (w 0x89419c86b50cb2 0x5445bf825b043e 0x18ca5bfc27d101e 0x25043a78339183a) (w 0x13840a381990cea 0x24ac222805f09be 0x285c20f807d0136 0x9f45bf885d07f2)) (q (w 0x18043a085a310ce 0x1ea406f85c1101e 0x30760b184de96ff 0x168c433827d071d) (w 0x36561a485c10e82 0x1f3a5bfc0df16fe 0x9ec5124d9b86de 0x1f45eb4d9d84fa))) (q (q (w 0x1f3a5ebc1990672 0xe3c1c8836f0646 0x8343e74d9f93ba 0x368e16980649b43) (w 0x2f5a6d2c27d0721 0x336a6d3c67d0cb6 0x1f46cf886313ba 0x196446088fd1a82)) (q (w 0x1fd414a83370d6a 0x35826d4c80f02a2 0x9bc17987cf13ba 0xd241c7838d04ea) (w 0x36a640781511b52 0x3294211858d1649 0xfe4294855d13be 0x219c2d1886516e2))))) (q (q (q (q (w 0x277e434862904fa 0x24d419a8d3113e5 0x27ce33a86771282 0x97410f81e51469) (w 0x27cc484807d04b6 0x27ce3fa87891a82 0x28d63fa82951b3e 0x277c51a8cb910bd)) (q (w 0x217440787f5052a 0x217a4efc8691b52 0x35cc69c4a359b3a 0xa541c58d9f05e6) (w 0x2c9640787f510d2 0xd245928cb91469 0x21a46d4885d13be 0x9d413787ce93bf))) (q (q (w 0x1ea2592cd9f13ba 0xdac6cd49df93be 0x37c5bf89de994b 0x168c300886496ff) (w 0x366e13e88671a73 0x36760d78b250f11 0x36a619c89430339 0x1da4652820d160d)) (q (w 0xe446cf87890356 0x1e226cdcd9b071e 0x1da43e781ab13ba 0x367e13a827b04de) (w 0x350462f86551a49 0x21a414a8b25194a 0xd2440787f51b36 0x367c1c882f3071e)))) (q (q (q (w 0x195606f8b7f0f52 0x23bc0d38657024d 0x28c2d1886513ba 0x1f3c13e865510ce) (w 0x195e06f827504de 0x28c12e8a371b41 0x37c1c7839114d6 0x35b206fc6570caa)) (q (w 0x195641385f912de 0xcd410f84fb10be 0x1abc19b815110ba 0x195e413834f0d76) (w 0x19542e7821f05b5 0xb6e40780df0522 0x25bc1c086570a45 0x217c413834f0bf2))) (q (q (w 0x203c06f829105b6 0x15ce2b985be85b7 0x350417d89551a9d 0x209a32ac7f50f12) (w 0xb6e3d482db0526 0xb242d6821f1b31 0x37c16d82af059e 0x190a157c7a9101e)) (q (w 0x35c4c442db8202 0x2ffc15745ad81a6 0x145c51a89f2855f 0x1b3c3644657964a) (w 0x1ea46ca86568d93 0xabc40780df0522 0x1ea41578d9d13be 0x2be439d81968caf)))))) (q (q (q (q (q (w 0x9bc16487ce8e77 0xb261c7838d04ea 0x350416483490e75 0x37c148880f164a) (w 0x195c42f87a9055e 0x2c946a082e68e77 0xcdc35989350fea 0xe441a482f315f2)) (q (w 0x217c39d8d9f0592 0xa4440787a90cae 0xab232bc2af01be 0x37c16482cb0b5a) (w 0x365a06fc657055e 0x1f3a156c5c104f2 0x2f5a157c37506ee 0x31b22d6c6730d5e))) (q (q (w 0x2e5c6cb45758aea 0xabc13c89cc8caf 0x17a4649473b90da 0xab415782730f9e) (w 0x195a4aac5c11b2e 0x21b44aa86578b82 0xbc4f2495581be 0xb4416b813f0276)) (q (w 0x18de31b85bc85af 0x1da24e6c035165d 0x21b415782770e76 0x2764435473b90be) (w 0x1cec31f85d70bca 0x230442e85050e77 0x1aec35f8673118e 0xbec436885f070a)))) (q (q (q (w 0xab415749df84c2 0x279655e8616855b 0x21ac1c286bf118e 0xab431f85d70bca) (w 0xbec43689df0a1e 0xab63d482610fea 0x219a2f2c65710d9 0x84443285a318da)) (q (w 0x33dc1dc421183e2 0x1da402680b48caf 0x27ce287852293bf 0x168c01280bf10c9) (w 0x1fd441387cd1076 0x2c443e7402590d2 0x94433827304f2 0x178e22a85e2817f))) (q (q (w 0x2be61a4863f10d9 0x34942a582031af9 0x21ac4b78615120a 0x21a414a87cd10c2) (w 0x209c1a5834d0fea 0x183c2a889e88407 0xcec02c8198964b 0x3ec08089d5029a)) (q (w 0x2c9460f82eb05f2 0x2be42eb85c90406 0x1a843578757118e 0xa5435d86bf0ce6) (w 0xd2c1a687f510d2 0x9dc51249d5904e 0x2d643e7885f04f2 0xe144b7863f0bda))))) (q (q (q (q (w 0xd24130886d13aa 0x218c4a589d5904e 0x2fc3d4886d107a 0x17b43e740bf90da) (w 0x219c4b7869f19da 0x8440128c1f055e 0x54410f825703ca 0x1a8435785ad066a)) (q (w 0x1fd4434829510da 0x16cc5cb8866804b 0x203c01286bb0706 0x9641380df10da) (w 0x219c2d185fb10c9 0x18fc2eb8203172e 0x1aec35f86a1118e 0xd2440780df10da))) (q (q (w 0x1cf4295872a8407 0x16c413286150e26 0x2184435896f070a 0x17ec2d188270f9a) (w 0x164c43385a310ca 0x21a414a80df10da 0x19042eb880f0fea 0x37c43682030c7e)) (q (w 0x209c012834b0692 0x1f412d4025901e 0x2fc012420391fa 0x25543d480df101e) (w 0x2fe6988334804b 0x203c14a895510d1 0x19543d442af8fea 0x13642eb8b4a8b5b)))) (q (q (q (w 0x544396885d14fa 0x34946b086a3028e 0x21b4156886913aa 0x1e2417d87a91a82) (w 0x209c2d683490fea 0xabc01285e5055b 0x137226cc80f01be 0x358403e81470ab6)) (q (w 0x1964460885d0d4a 0x175c2e584310d4e 0x350469286a30e5a 0x18fc320880f0fea) (w 0xd2415684d910d2 0x943c482fb0b5a 0x37c43687f5101e 0x9615787a9104e))) (q (q (w 0xab6228840113a5 0x147407d810100b6 0x230447e8ad7099e 0x1ad432c86f50e0a) (w 0xf4442f8151066e 0x141458f850f10ba 0x1f3443188611076 0x136627087a9107a)) (q (w 0x1fd226ec5770b7d 0x16415644d989b2 0x133c28e80fb0202 0x65c0cc833b15ae) (w 0x19cc357893b0e0a 0xab60a886bb0d82 0x16c19d893f15ad 0x3ec080864300b2)))))))) (q (q (q (q (q (q (q (w 0x156e0a881970332 0x133c28e84370945 0x19d433989910dfe 0x1bb42fc88690ab6) (w 0xbf417c864b03a2 0x1f34430883b12de 0x5441e8812b0fea 0x99c4ef44a3904e)) (q (w 0x6642ad807d0c96 0x5443e688611076 0x1b7c217455b84c2 0x1b4434281d104ca) (w 0x147422884010d9e 0x264437f8ad7099e 0xe142ad86750ce6 0x217c0a882ad0946))) (q (q (w 0x2c7c287885d07a2 0x13641a6834b0a0a 0x1f3443188611076 0x1ea441387f5107a) (w 0x11441d2426589c2 0x133c171851d069a 0x353c18183850802 0xab44c889350dfe)) (q (w 0x1d4433a86770ce6 0xf4442f81511182 0x141458f850f10ba 0x1f3443188611076) (w 0x350417d84e1107a 0xabc01282650f12 0x37c43687f5101e 0x1ea414987a9104e)))) (q (q (q (w 0x1cec42f4025904e 0x1afc463852310da 0x2e9c47d8d6684cb 0x1e240dd8d92855b) (w 0xab605182ac855f 0x9941c242e3804a 0x9963c482fb04c2 0x97c1d2c1471aed)) (q (w 0x3bc0f280a31312 0x21a414a8d25183e 0x1aec35086af04ca 0x1e2417d8261070a) (w 0x69c6c581a484cb 0x994228c0a3085f 0x209c171880f01be 0x64a132c7f5004a))) (q (q (w 0xab415742e388da 0x996012882704ca 0x27a205fc0bf183d 0x5fc54342af8b46) (w 0x1da4051842116da 0x328c5de8867085a 0xe1436087050a3a 0x20f458f84e104c2)) (q (w 0x143c42f81bb10c6 0xbec22882ad0f12 0x21b43fa82ad0f12 0x994012882701be) (w 0x1aec3578a3c804b 0x18fc1b68bc482ff 0x9bc13a87cf06da 0x37c4368a350a1e))))) (q (q (q (q (w 0xb5431f4265804a 0x2872228c36d0716 0x2c1c514446d8c6e 0x1f3c108c85f0422) (w 0x11b4433845106e2 0x37c436802504ca 0x11441c7802488a3 0x219a228c52304ca)) (q (w 0x18e43e785bd0422 0x37c436836d06e2 0xe3c012845104ca 0x21b42878265004a) (w 0x3592012c45101be 0x1da45b68ca102b2 0x37e0dd81bd0f12 0x16f44d684130771))) (q (q (w 0x99633e88fc8423 0xb6a228c1491b19 0x236469240fb81f6 0xe3216dc30113b2) (w 0x139c318446d863e 0x136625e85248947 0x16b6291855b8a1a 0x17322d8c6c50a55)) (q (w 0x1ce429585c90bc6 0x178e32586530d8a 0x8422f2cd410f51 0x2d344cd421188d2) (w 0x18c630280248bdb 0x185438885430a55 0x1afc24e88c71ac6 0xe044e18bab087a)))) (q (q (q (w 0x6ec5d5443d836a 0x21ac42f87891946 0x10f415687a88c6f 0x203c42f834f10d2) (w 0x339c31b883b10c2 0x21b41a7863110d2 0x369a156c86b101e 0x1adc694875504c2)) (q (w 0x6d41a784e702a2 0x2845fe8a7a887b 0x219c2df860919e2 0xd3c69482610b66) (w 0x18de012886b101e 0x2c040748b771419 0x130c26d8939075e 0x20f450283f90b16))) (q (q (w 0x217431b84e10c12 0x21a4435880f087a 0x10f6012885f036a 0x1ea4012811114a1) (w 0xc243c48631087a 0x21b443582ad05e6 0x10f613f85bc855b 0x18c611d82450b11)) (q (w 0x209c01285ff0559 0x1f3c663859e855b 0x1f7a2cfc3130636 0x21ac179859f1946) (w 0xbc22cfc0250c0a 0x2ed407783491842 0x1f3c58884e10ea2 0x164c0128279049e)))))) (q (q (q (q (q (w 0x2e5c4078151043e 0xfbc1fc885d0b3e 0x318c2c98a130b0a 0x167e3d480250e4e) (w 0x18de16a82d10c79 0x33522cfc59f10cd 0x284c5cb8025107a 0x209c2cf80250e4e)) (q (w 0x92156c867055a 0x363a156c2ad0bfe 0xab615680250c12 0x2e5a2cfc2171225) (w 0x37c3d4465584c2 0x209c156885f036a 0x29741848d8881bf 0x20f4431860515a2))) (q (q (w 0x203c1a780df004a 0x1824435886d104e 0xab601285ff004a 0xab615689f301bd) (w 0x37a342c3131979 0x6dc346469f8a46 0x1a36156882701be 0xa4c3d481111791)) (q (w 0x1b1601282ad104e 0x1d3c30286b710d1 0x1e24184837f0d7a 0xd3c34687690d8a) (w 0x13840128827101e 0x20f443185ac86ff 0x9840e7842e8d1b 0x1a7c346886b06fe)))) (q (q (q (w 0x37c41382930f52 0x18c20e7c86d055a 0x143c34f406b80d6 0xe0206fc0df039e) (w 0x10e44fb41cf85fa 0xdfe34e829a855b 0x10be45984e710f5 0x1cf41c0862b0c2d)) (q (w 0x1a761a48bee8d1b 0x97a34fc07d1231 0x79447646c58142 0x1bb604a8a188dbf) (w 0x55e324867102ad 0x10e05283db0085 0x2961ca839908f5 0x98403e81e504b9))) (q (q (w 0x70c061837e8ce3 0xdfe0508c868187 0x1cae3da86011a41 0x1ce608289651589) (w 0x343239dc09b1471 0xb2c5f747cd8456 0x124428e48d997aa 0x255611583409273)) (q (w 0x1b9a1f5c3eb009d 0x9c412d496589ce 0x27fc5e9877e9337 0x27fc5298782935b) (w 0x234e27388d293ab 0x11c46a080f90ef5 0x28961138c3893bf 0x28a60f1800f1a5d))))) (q (q (q (q (w 0xefa2ccc5991489 0xeec5d446d58daa 0x291644b8c44946b 0x294e3bb82fd0ebd) (w 0x1eea3efc4910fbd 0xbf459c4a5d992e 0xddc6794a7d8922 0x14dc2998612950f)) (q (w 0x2c965ae883295f3 0x217642e81050fed 0x2c2560cac10dd5 0x5946b74b2f80ea) (w 0x2d6603a818e9697 0x2d7603880890161 0x35a25bfc04b015d 0x4e405b4bbd8f96))) (q (q (w 0x240098d44978b 0x2f5e167874297a7 0x2ffe002800702ed 0x30861d1839f0b15) (w 0x2d6261cc1510fd9 0x39c09d437786ee 0x39c1ba818c96b3 0x2d6e18d8b5a988b)) (q (w 0x33da636c28b1a35 0x5843eb4c878516 0x42c37e4c9782ca 0xbf42488618994b) (w 0xd941b08c52998f 0x33b61b087ce99ab 0x33c637d82fd19c1 0x67a59cc4911671)))) (q (q (q (w 0x4c38f419f82b6 0x1732679c00f0012 0x62a67bc2950872 0xba20c5c379048e) (w 0x193a123c1e501de 0xc3a0a9c15302aa 0x5943e3464f8d56 0x8ee11d8a288d57)) (q (w 0x343641088fd0f75 0x35724cfc36d133d 0x6ec4194d2986b6 0x6bc3c14d2f8f26) (w 0x6ec3bd4d45836a 0x243e94d61836a 0x2e4a6b1c013001e 0x224c6794b938b26))) (q (q (w 0x21ec0a8881e99e7 0x358e4398d629acb 0x18826b6c49f103d 0x6e43b446219452) (w 0x1dbc5e94d6f8f12 0x1e6424f88b29aef 0x35b66b687809afb 0x3626140828d19e5)) (q (w 0x1dea6c5c2871901 0x1d626c6c1b30372 0x36366c6875b035e 0x1e42499c3171265) (w 0xdac5224d8f8926 0x365647a84789b27 0x365e1b7836b1ac5 0x36665d2895f1181))))))) (q (q (q (q (q (q (w 0x1f644248af71145 0x2f0a57bc875114e 0x141464a834308ca 0x343443e446582d2) (w 0x20840a8887c9787 0x182c2ff886a992b 0x78c00481c69a1b 0xdc452641c7801e)) (q (w 0xdc61b8859b0be6 0x6cc3b789dd17a5 0x17ce0e4858a8b37 0x29363c9849310cd) (w 0x203a5e9c15b12e9 0x335a6cdc7810926 0x44c60a4cd78146 0x277e16f89de982b))) (q (q (w 0x33726c4c2871b11 0x7741b84cdd911e 0xfce1d483f286e3 0x3921d4c3a915a1) (w 0x76416b40e583ba 0x2b4629a8af285af 0x2de238cc5350e31 0xda42324af39492)) (q (w 0x189657c862488cb 0x21da108ccc30421 0x28a25bcc8750b46 0xbb41a0423f847e) (w 0x18863a1862085db 0xcd26cec5a31105 0x15142e34d9f846a 0x1d5c4638ba90c26)))) (q (q (q (w 0x10e43a687530dc6 0x368630488a28a8b 0x131a6d3cd850fad 0x2822263c52515c6) (w 0xb8c2904dab823a 0x6ac3c542e38a12 0x2912284c7ab0ed6 0x32aa6d6c35b06b2)) (q (w 0xe2227bc52309ee 0x29441d4daf86d6 0x22962d188a49b63 0x7b44c24db39156) (w 0x36de15381ca9b6b 0x2bda6cecd9d1109 0x12444094db98b46 0x2d1c627480f901e))) (q (q (w 0x125c3c84b478456 0x16045014dbb90ca 0x2b96572825a9b7b 0x36fe20d8bfd0b7d) (w 0x13842ec805f0e1d 0x33ca6e0c6330c5e 0xdec1888cdf0b46 0x3372188c26f04ea)) (q (w 0xe341b58cf30b46 0x182413782750622 0x168c4478c4c8623 0xdbc18b8cf30c12) (w 0xc44535838f0722 0x9f45358cce8623 0xc461888b911266 0xc5e445849110d9))))) (q (q (q (q (w 0x25aa436c4e70a39 0x340c2c4493386de 0x20642d1881a8b13 0x333e2d188a692d7) (w 0x139c4e84cdd915a 0x33842488d3c99bf 0x168c61f4d038f9e 0x10c427088e0987f)) (q (w 0x332e2d18cca9b87 0x22ac43384911109 0x371e407881e9b8b 0x2e5a6e4c2750721) (w 0xa1c1c44dcb84fa 0x15162a284a29b9b 0x16823cec5490f39 0x1d405b4dcf8392))) (q (q (w 0x35146b087a29ba3 0x37560dc87629ba7 0x375e41885a31065 0x315e62b81bd18dd) (w 0x3092637c1bb0ef9 0x2bb26ecca050456 0x37644d0822b1a32 0x9245ce4dd9940a)) (q (w 0x8ac2c385a11bb7 0x15126ecca051bb2 0x33f44548877069e 0x2dc46dc88ad1142) (w 0x145c651896b1bae 0x376418880df140a 0x36e62d187908a8b 0x15146978dd70376)))) (q (q (q (w 0x151630586050622 0x1c7c6ecc5a30e19 0x44462b81a69bbb 0x30965058c249bbf) (w 0x162c1fc8af710c9 0x182c50285a30456 0x34844be8dde95ef 0x375c2a28af7036a)) (q (w 0x8a461245458622 0x16846ed871e92fb 0x25f64be822b0b0e 0x21922a2ca050a8a) (w 0x25f424885a30c16 0x15163028a050a8a 0x13842738d8110e9 0x229c4518dd913a2))) (q (q (w 0x377a4bec5a317b2 0x2cd42514af79992 0x140c02f4c2589ce 0x33243da4dd987f2) (w 0x376443b8c25036a 0x33f41a78bd90e3e 0x25ac6eb897d115a 0x25f61888545140a)) (q (w 0x376e248860b01bd 0x15162a2831112fa 0x15124bec089170d 0x59c57945458c0a) (w 0x378e6068c0a9bc3 0x722355c1610d55 0xd0e1a28343054e 0x2b32652c1111949)))))) (q (q (q (q (q (w 0x137c26d843109c2 0x37566ea8782959b 0x4ea6f2cccd14de 0xdd40094de781c6) (w 0x13458f8377031a 0x68a1bbc0e30096 0x37a63be86fd194a 0x134426784550d8d)) (q (w 0x1b4418182689bd7 0x65c33984290d76 0xc0e1168d6a84d3 0x37b611582a7068d) (w 0x1d4427284e304d1 0xfbc1fc887502a2 0x1ecc1848095083e 0x42c08c8791187e))) (q (q (w 0x21243ec851701de 0x13ca08cc5a3111a 0x18144d3426991ea 0x107c1f7826889e7) (w 0x1f6621688b484d3 0x21d40a884f304d2 0x254665488d8b46 0x1ecc44683f9083e)) (q (w 0x145c06f81191312 0x37b44b585a31062 0x16cc2d780ec8233 0x376c305811881db) (w 0x2f641888ddd1bda 0x2f640b08ddc8233 0x13cc134488d8232 0x51c43a88db012a)))) (q (q (q (w 0x168c43281191bb6 0x2382279c311111a 0x377406c84f30a0a 0x182c2a28bd90232) (w 0x20c40da87b28233 0x22360dd8de889e7 0x22d65ec87c7036a 0x2ebc4d3c5a309e5)) (q (w 0x22d608c8311116a 0x2a4c2d18cc90e19 0x6d437e48b5916a 0x1aae3558161187f) (w 0x269a61fcc3f0f8d 0x46608c8311116a 0x22d63e38ddf18dd 0x4645ec8baf0e3d))) (q (q (w 0x56c0ac871e934f 0x2c24d3c119134e 0x37b438f4c6f809a 0x18144544cc98232) (w 0x2dac2694ccb8872 0x19d433b899112ba 0x332c134807d11fa 0x21dc305815110ce)) (q (w 0x46440d89a70f6a 0xfe428284da96d7 0x15145ec8cc916d6 0x33263058dc48a8b) (w 0x151608c85170a8a 0x5845b54ccb9526 0x332c38f85171992 0x2b0a5b5c1190a8a))))) (q (q (q (q (w 0x138420f851d00fa 0x33245b583f911c2 0x145c665871f01b2 0x51c08c89a70f6a) (w 0x2bdc3da40d98a8a 0x20cc06c8d2f036a 0x3666d983110232 0x4660e181c50b99)) (q (w 0x29cc0e2ca051175 0x162c1cf81ca8a8b 0x269e6f6822b068e 0x15163028545140a) (w 0xee2539c10b05e1 0x18140e247c98f92 0x17641a78c24838b 0x251a57bc8a71587))) (q (q (w 0x1f1c3e1870f1586 0x2ea42a486129587 0x1bfc38186e3118e 0x20842ec84e70a3a) (w 0x2dae2488819103a 0x5443ab89db0b8d 0x332628e8a970dfe 0x23f433a899116dd)) (q (w 0x29740a8826900fa 0x10e41dd854f1992 0x332603e826896df 0x139c52e8bc302a2) (w 0x1b8c33e86ff0a3a 0x2ebc5b78ba90dd6 0x7145b584911586 0x151418880df0872)))) (q (q (q (w 0x2f0c57b88309787 0xc4406f8b6b0922 0x101425d4af78a8a 0x40c47e8ad70c66) (w 0x19f449d874f1182 0x1c2437f87010f6e 0x139c1a7851d175e 0x2bdc41a87e11162)) (q (w 0x124456180b916d6 0xc442a281c501be 0x1c0613c85bc8977 0x129c2708b110cc2) (w 0x16141f7881d0872 0x4a57bca050b26 0x164c588895b0e02 0x24ec56b87b69787))) (q (q (w 0x129c37f8439175e 0x2bdc5e184e10a3a 0x16141f7839f0392 0x12ec63185931426) (w 0x151418880df0922 0x182c50280d9038a 0x2f643e941c58c0a 0x9e40f682568977)) (q (w 0x2c1c5a9807a95ef 0xde413c81ed0322 0xde6006829f0e86 0x3742238461027d) (w 0x2cdc27080e306f2 0xbcc184878b0216 0x21f42ec834f1756 0x21e440888731052)))))))))) (q (q (q (q (q (w 0x11ba06ec0df0922 0xa4414f83350692 0x1e2c1898a72853f 0x98412783850612) (w 0xa7c38080130b7a 0x147438486c30cb6 0x164c50984e1043e 0x12ec6af80dd1786)) (q (w 0x20a406c80df0922 0x71440888730622 0x18143058a050a8a 0x7165e7834281bb) (w 0x28144d3822b1ad5 0xfe42c2429f81ba 0x13845e343438b26 0xfe42c284db0b1a))) (q (q (w 0x316c41c83798bb2 0x3702223ca05106a 0x136c2c684e1166a 0xd3c1fc8bd90b0a) (w 0x111c5028379103a 0x9442218dbe86f3 0x107c26f858b128e 0x28141bc83f917b2)) (q (w 0xc4406c80dd053e 0xa7e14f83111bb6 0x502167c2cf17f1 0xa7a1bcc3e107ca) (w 0x37406c8a050686 0x2cac20d40dd8c0a 0xd0e56187d2853f 0x24ac223c43918e5)))) (q (q (q (w 0x5843e9870f128e 0x11be5028a0b028e 0x182c23784911695 0x11be06e816901ba) (w 0x20e225dca9301b9 0x240a223c835088e 0xcdc19c83070462 0x1c24361865b0702)) (q (w 0x147449085370bba 0x260c1a784e7184a 0x1f413286ea8a8b 0x10e45b7826908ea) (w 0x151445388b10f76 0x51c5b58159088e 0x16f2132c0df0172 0x111e12a824f15ca))) (q (q (w 0xce430982310e95 0x1b0c32d88c716aa 0x163431787550ea6 0x13b417884470b0e) (w 0x2cdc179830509de 0x20442ec834f12a6 0x1f4443a887910fa 0xb7c1328829107e)) (q (w 0x35c06c8a05028e 0x11bc25d834301a2 0x376c30580dd0622 0x17ca132c46f0622) (w 0x13841fc834392a2 0x1f1c1a785d9166e 0x28143e1870f128e 0x376c5028a0b02c6))))) (q (w 0x374188846f04ca 0x16141cf81c884cb 0x5842c98a131416 0x99406e80d9140a) (w 0x88f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,117660227911766),(19,103375185313602399407587400),(27,14564114486),(33,45199106531676837930013731261190864902),(36,7969898747490334834823),(47,120960977551507),(49,120956950577291),(50,8117486230121823240336),(53,97318390063243),(65,19948530483311984024567814),(82,188022327369750),(95,6369444191567960533318928238567474),(97,282270278373146871828672757766),(100,8117522242974715674764),(101,120958896726156),(108,9150666050926625734753),(110,614087779472378416523222196256),(111,117660630597718),(114,869294244556333200),(117,65289853400927223210492040),(118,4464621020978478514208),(125,117570471175457090184601610),(140,203417369329699),(169,122407096840672632358789126),(171,222849156487367540645478612998),(191,11843327642267988451354),(197,623988277804311470054470533268),(207,87421241925771),(226,7158183480145871061126),(227,1026919682631073959),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(231,11806461178467179749408),(232,14905419600110310195234),(233,873793445264703622),(234,873797843311214726),(241,107214464712872),(245,1324114368224616454),(247,96768365805703),(253,1035927981128999046),(257,86444690122021900145393695),(264,1085489020795371696),(270,7416487435123968778406),(272,163830185680906),(279,12617998475),(285,1026919682966642856),(287,1067478468093370536),(291,1396207703839670327),(293,26599578080260235488075790),(306,5111781311528204908642435961987104),(308,5239285192883954139162),(310,277328793864097631546246447120),(329,963817603619627039),(332,11289920813158069854226),(333,11289920815357093109778),(335,132506990493897),(336,846779546430816403),(340,1094478076094898346),(341,1094477525197996179),(342,111830250545370408986271794),(343,8053989462),(344,1089971177462849682),(345,1089973376486105234),(346,1089973376620322962),(352,14020088496554242416693),(356,963876435747299414),(359,139102986346675),(363,6973684503214254375056),(365,299616552599018869327990562838),(369,123709353853068),(374,846779546699489450),(385,15168397451),(392,1581239),(395,9298167937122211668057),(396,869296444452053046),(405,1116998273120780440),(407,1116994424628682904),(415,68915893003516762278486159),(417,68312426362018359441178758),(440,1139547061408506029),(443,626466575808150792026341908617),(444,7416487435122425118868),(447,15503589511),(466,1414224301640867890),(467,14794739153262386675778),(468,15436792013),(473,75264524646614667106132162),(479,1468229558448218118),(487,1035945575597015234),(501,1049431081818857606),(504,181424519471114),(505,126458535788749),(507,139103389311181),(518,1026942225639555214),(519,15168282794),(522,128106460790951),(523,9335043396580691574928),(535,9298276025712023183453),(542,16175169681),(543,8892366571509669748879),(547,5030636814204762923549121621794848),(548,981902380739747986),(549,1089992620221554834),(550,1089990970954113170),(552,117570471193471488694116358),(557,517249969341432039186687935647780430217282),(562,1139543761330290875),(566,136902151209141),(575,12550660238),(576,14698602650),(579,896316391606640786),(593,14020088509750865256508),(595,29319845736440270149992480),(600,9187505488733100589209),(603,616567287988934789903635005634),(606,9187505493132019597506),(609,8929215044004330766538),(611,1117016417008943256),(620,1121521666641985730),(622,136905372541104),(633,8486367051903113371681),(634,8412728729038447247554),(635,1026944424797028505),(636,1139534415481356435),(638,309521584070576447955929595929),(639,1026942225773822146),(640,9335079443522806939842),(641,1135039062661112010),(643,1139544312227045589),(644,8043492068451037167649),(661,23757373539),(662,1094499518383005782),(663,1859799),(683,128106662256808),(684,128108608225450),(685,1121521666642124994),(695,13282160193960348811304),(696,1121528812729376962),(697,132506654941360),(698,1139543212379472041),(702,1117020816129196200),(708,15839346865),(712,1639371844329504812),(716,16980222122),(717,477896845173195353846318374943),(719,139104395600041),(720,1135039062660710570),(722,26106265702),(726,136904500322498),(728,26106183779),(732,1085485170021507158),(751,36272091640008663909163026),(752,13724936101522781667380),(753,503638508511097501600358499547805483597858),(754,7896026205551489368087),(755,106114683740217),(758,1139543212178546882),(759,76473598022154291630325941),(760,1135043461982863572),(762,837748703112208442),(763,125359426650265),(782,139104932995265),(784,76472970675220451356410024),(785,1094478076094881962),(786,62476231120297846563851675032787419202),(792,13557440685),(795,139104060121269),(801,14351864145614343323654),(802,14698143883),(803,14499438098204019736582),(804,14647012050793696149510),(805,14315123789751604543522),(806,2312442300355490579888528234397714),(807,2434136759790973803798492227059736),(808,15089733908562725388294),(809,15089887040847405711394),(810,16980516913),(811,72846193301954303540723881),(812,3514655),(813,3547451),(814,37782916774058281973399612),(816,837768498281513018),(817,3481873),(821,3449113),(822,3514649),(823,3547417),(824,3288653839),(825,3383583),(829,9150593972441799458873),(830,3547423),(831,14499591230488700059682),(832,14647165183078376472610),(833,14794739135668052885538),(834,972878136973926536),(835,26576027750),(836,12550717579),(837,1751956332824813574),(838,8357145076113027251948350610014240),(839,3350823),(841,557110800890329562071922311200),(842,3350827),(843,213860112490506),(844,3186995),(846,12550619197),(847,43221496398194943306489878),(848,3383607),(850,16926990841650492131688462),(852,3547447),(853,475425498197522270584937652257),(855,3383611),(856,9150670557827942875336),(859,14020088512500852293692),(860,80273610948675),(865,3547457),(866,11409866887),(867,3689727158897085054986),(868,33853686535406800966582338),(869,14647165200672710262850),(870,27381334118),(871,14942313105852063088706),(872,15052993570294320398402),(873,3187015),(874,1765467133854670854),(876,8412728726838417309849),(877,109412816633991),(878,2711851),(879,12550520871),(880,1819510327235371014),(881,3383639),(883,284755528881373903497283764246),(884,3514711),(886,12550799505),(887,2842945),(888,2842911),(890,3514715),(893,819754099772031030),(894,711649014735487006),(896,16175169705),(898,3514721),(899,3219811),(901,3252579),(902,1035908187906162790),(903,1089951383434608754),(908,33853944681719847509622818),(909,7707625169460437396075983185444930),(911,1080944184179867760),(912,1116972981198831736),(913,136355079839911),(914,2040035),(915,1859767),(916,3579060201952221806617),(917,133606770196510),(918,3416435),(919,3449203),(923,106114684625049),(924,26296202859679909463449626),(925,11409891467),(928,7651246166),(929,1026919683100868776),(932,1843405),(933,2454431560583041301546289728946210),(935,3416445),(936,27808651491856696322809878),(939,3383667),(942,4464634531228745654297),(958,684627416971264024),(974,15532703502249109282872),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(996,626472622171585122908642017474),(997,123617277192009961460531234),(998,102815478456455),(999,963869287847886934),(1003,1008886590141939808),(1004,126453434687585),(1005,12953428113),(1007,596758430023459518457370312736),(1009,10588976081698453446681),(1011,120958493655094),(1013,1135006073687965820),(1031,8265105217604838694970),(1070,8043744286519219970071),(1078,12987070831177367224352),(1094,3712062287131239905541005372563486),(1103,7121289991997713752188),(1106,136354877866097),(1114,475424289308555611706535714849),(1115,2629919),(1116,1445673074652561430),(1117,1851531),(1118,9150621011629736509529),(1119,11437373169657520209951),(1120,10551947470165694996502),(1121,1654929),(1122,1292568830941724704),(1123,3449209),(1124,3088705),(1125,36574286156377732283760672),(1126,8264979067335235330075),(1127,8412692696941886718105),(1128,1544752266454679566),(1129,309521583664748077786442694688),(1130,8486484160886587252763),(1131,2892063),(1132,12550840474),(1133,1080990364070625377),(1134,1080950781651984414),(1135,11584893080700599877643),(1136,14765744338),(1137,1933507),(1138,1654855),(1139,15503909066),(1140,13557260427),(1141,13288743047),(1142,12550717582),(1143,10671513742),(1144,1441214007528063008),(1145,86441553801713007995387935),(1146,1163335),(1147,869298644481982494),(1148,13288857745),(1149,10671562887),(1150,10551947470165694996494),(1151,1008893187613794337),(1152,8965991420966902775942),(1154,11437526296992653131814),(1155,1026944424931295426),(1156,10551974489564368805902),(1157,869296994879168658),(1158,2629947),(1159,309514328670813196232205615135),(1160,15101173919),(1161,16980517096),(1162,16980386011),(1163,139104396001482),(1164,19647258394216945615552526),(1165,103912170848314),(1166,87421510426771),(1167,15101141145),(1168,309521584070576447957808676896),(1169,1085493966248738986),(1170,118208171548814),(1171,118208171557017),(1172,1302682),(1173,963850593868234838),(1174,13688047119174080364604),(1175,6752269523437428572296),(1176,2892097),(1177,1581229),(1178,3449143),(1179,3121473),(1180,12987052816778924843040),(1181,3383643),(1182,106114214731921),(1183,2842939),(1184,3416379),(1185,2580767),(1186,85221144477754),(1187,1134987379708313724),(1188,837756952268292154),(1189,1139536065151385753),(1190,9335079445721964413122),(1191,1139534415413846106),(1192,14765744323),(1193,36574286084320138514333728),(1194,12617998514),(1195,19647073926779507122053142),(1196,2810167),(1197,16980418780),(1198,3449175),(1199,2810143),(1200,26599578080260235488083990),(1201,3088727),(1202,309519770017737215563647942678),(1203,7896026205551691227270),(1204,7121267458605139001480),(1205,131956831895610),(1206,16980123821),(1207,9150548936445525671993),(1208,9150593984536427307062),(1209,7896075762191498395706),(1210,10671571083),(1211,1035927981263085710),(1212,11812552863),(1213,14315123807345938333762),(1214,1187979),(1215,16980418748),(1216,846779546229497995),(1217,309514329630174497402702397472),(1218,12550799526),(1219,102815008735371),(1220,10671571094),(1221,132504104698040),(1222,2580791),(1223,120410952949907),(1224,3416411),(1225,2842967),(1226,1544785255830536218),(1227,15503909006),(1228,12765664863547799822362),(1229,95119165497486),(1230,1035945575462789254),(1231,139101174407321),(1232,16108011715),(1233,127005875323022),(1234,8486484121853924925523),(1235,8338770595062685450374),(1236,16174653606),(1237,19647110820264355939139598),(1238,1116992773347090489),(1239,1103485275215413400),(1240,15503310983),(1241,16174096433),(1242,3039547),(1243,3039553),(1244,132503567728809),(1245,14429569159),(1246,1116998273120780461),(1247,195),(1248,1715907196183052320),(1249,37783211921949166198521888),(1250,68916852360296740290715791),(1251,2332704912893443004169322554933270),(1252,3039543),(1253,7969898772231695442056),(1254,1049465169229701263),(1255,1237127),(1256,4612231017211802386520),(1257,2028448957264014187361744988487686),(1258,1116998270905163831),(1259,13872496542212319518776),(1260,13872496542762679066649),(1261,9298275992726473170974),(1262,12953493657),(1263,711652309847171095),(1264,1445753894462185570),(1265,1414215499172503594),(1266,13872964974300141355064),(1267,136354944974934),(1268,8053899350),(1269,136905372336297),(1270,8053997654),(1271,7651115062),(1272,828762947891413043),(1273,2072801),(1274,11208343687),(1275,13651153631026661179442),(1276,4464580488031405129753),(1277,1392775),(1278,15100985398),(1279,1116976274834137143),(1280,19647258443765338347929626),(1281,1654943),(1282,16242229475),(1283,3121467),(1284,10671538311),(1285,15167873163),(1286,14698463374),(1287,1794190),(1288,15167774859),(1289,139104396001450),(1290,9529810983),(1291,13557432455),(1292,12550799502),(1293,139102985822269),(1294,139104597450972),(1295,1080987066475610142),(1296,7084261359569871495198),(1297,16710811702),(1298,132506319282349),(1299,13651108582383788974135),(1300,1026919682631098536),(1301,1292583676697788442),(1302,16174678189),(1303,14430060745),(1304,309519768837001462063827255318),(1305,68916704763853643288092819),(1306,12618469225971206258775),(1307,12684992654),(1308,11409891470),(1309,284744042757759830836367278102),(1310,11585073225236054728730),(1311,7121204400513036157064),(1312,132506990731465),(1313,1090003058870198289),(1314,1089970077414260850),(1315,11611193486),(1316,14698438810),(1317,1693488158186602552),(1318,8855401009271242760281),(1319,139103322202328),(1320,1302678),(1321,9150404794861318774800),(1322,1094495120404332698),(1323,127008023068814),(1324,13872496542762007986201),(1325,8412710712439907877058),(1326,9298140884736309698590),(1327,1103501219409182857),(1328,8412728726839155589314),(1329,10671472667),(1330,113643639274792352479641625),(1331,11141234827),(1332,13557612703),(1333,12953493680),(1334,9150454358654328406168),(1335,87421510361227),(1336,1117016417008984216),(1338,12953518253),(1339,12214599734),(1340,10671538315),(1341,1794246),(1342,299610809352780439751368302624),(1343,10551929440923711389721),(1344,133056142303399),(1345,1292566082363932698),(1346,1085497268139204777),(1347,139104395952301),(1348,136905372786864),(1349,931027632500050764523907579929),(1350,134702725243050),(1351,139104597278907),(1352,12765709902292852490266),(1353,1269899),(1354,1562802403186245664),(1355,29319845736440270149648410),(1356,1562812850090295378),(1357,30225064149931420949954570),(1358,1139547609687875765),(1359,16980394189),(1360,14698143886),(1361,15167996043),(1362,16926990841650492131721238),(1363,26599578134303431016497166),(1364,26599578080272879938953242),(1365,16980123832),(1366,12953542840),(1367,309517654212968340240143351840),(1368,1589839395724034140),(1369,12953518261),(1370,1654919),(1371,16174817449),(1372,819708464468508697),(1373,10671472775),(1374,15101296729),(1375,1085473625686343849),(1376,1544764912113598486),(1378,10551929453568162258970),(1379,130307229155533),(1380,2515308503280075497729613917339700),(1381,1135039062661095628),(1382,542278793642921171429886263318),(1383,1933451),(1384,33853944717761840547381292),(1385,8486529212283407106242),(1386,123709756686541),(1387,12765561280205473407007),(1388,599229175598864247485581377675),(1389,544755279439118142566552436874),(1390,1697892797673570336),(1391,36573843362462369485094944),(1392,12618009843415447429145),(1393,1843413),(1394,15906242702),(1395,128104917188777),(1396,1418702609883824188),(1397,11141374091),(1398,873795096142897298),(1399,36573216146123571549315086),(1400,849303339624973870246088081440),(1401,1026941125121343642),(1402,13651113095330674655303),(1403,132503433461929),(1404,206716307021912),(1405,87421241925767),(1406,7626953570371634206016490371997718),(1407,10551929440373620023313),(1408,14698619093),(1409,4021727996733640753158),(1410,12953518141),(1411,11812520081),(1412,132504104689837),(1413,120960977551387),(1414,10552235715936553009183),(1415,132506721845421),(1416,139104395952309),(1417,9335169527061367455956),(1418,13872496542763148582935),(1419,3039579),(1420,869298644146520118),(1421,106115490046105),(1422,109413622153383),(1423,1139536064882999490),(1424,9335169527061367455961),(1425,1139516821147566234),(1426,1139516266358054976),(1427,132504104698001),(1428,139104395731089),(1429,132506990485703),(1430,132506721984657),(1431,95117487751304),(1432,132506319544525),(1433,132504104665233),(1436,299610809352780439751368310816),(1437,1089975025887764626),(1438,8929066404872709161106),(1439,139104395927753),(1440,132506990616777),(1441,11806479192865622130720),(1442,1089994819580379341),(1443,1135039060110696624),(1444,106115422855322),(1445,963873134997454934),(1446,139104395993289),(1447,1589839395187032124),(1448,127005405561001),(1449,16175087821),(1450,11806479192865622065184),(1451,8929070911221921120426),(1452,828761847507370120),(1453,7969817691493336531089),(1454,9731924104),(1455,16979959901),(1456,960671696029296940649682370594),(1457,120410079993883),(1458,8412728729038313152706),(1459,1679558),(1460,15237528569424879747159),(1462,10671571089),(1464,9298249016216001405142),(1465,126458401571018),(1466,1121523865061097589),(1467,569517707961641409315949715604),(1468,131956832157786),(1469,626472622208469602207538938050),(1470,15503802569),(1471,6494015106405159256204),(1472,15503941847),(1473,13651153631026661310546),(1474,10551929453568162258958),(1475,1163403),(1476,1026942225639629000),(1477,1094495119531794579),(1478,9335137994166119268546),(1479,1117015867454570701),(1480,16174817453),(1481,1139543212379611305),(1482,27808651491856696255627278),(1483,16980517040),(1484,19109721485375914416294164928141738016),(1485,15503802503),(1486,103366643761299),(1487,34760233285634986286137366),(1488,9335169527061703000269),(1489,13490045063),(1490,12618090910408166268950),(1491,87421443268750),(1492,12618090910408166268998),(1493,309521584070535900715876286496),(1494,1008911880251637793),(1495,100615985512595),(1496,869294244220797068),(1497,27808651550416138681237526),(1498,27808651491857247890653210),(1499,14698619081),(1500,15503941833),(1501,4464548965583463874585),(1502,20771215915288153484462613428554760226),(1503,16926990841650492131713038),(1504,72846340947973834312057026),(1505,1139543211641241747),(1506,6826088024929591238796),(1508,10671538321),(1509,1008906379672862737),(1510,96768164503687),(1512,819742553758810166),(1513,1302667),(1514,12550815898),(1515,1103507265045233832),(1516,139),(1517,1794193),(1518,123615100291544634567647238),(1519,11806479223652350337056),(1520,114859759342597481028821024),(1521,37781330205425513064038426),(1522,1026944424595751106),(1523,1679505),(1524,851283146058317978),(1525,102816485294234),(1526,126456052400270),(1527,12617998490),(1528,1622175),(1529,13557612683),(1530,1035927981263011974),(1531,1040442577953046695),(1533,14429593735),(1534,1049465171377447046),(1535,981886983952621703),(1536,1103514961828012178),(1537,16175169709),(1538,8264825944946160115767),(1539,67707778714526292569571424),(1540,873796744135131270),(1541,873778601589293190),(1542,1597599),(1543,14429708423),(1544,1302663),(1545,14429708435),(1546,968361341193633816),(1547,15168397482),(1548,544759813427198308464242081834),(1549,111829918476942290041921591),(1550,120410617757843),(1551,11437499272096421175334),(1552,1597610),(1553,129757943210096),(1554,37783211944481459865616416),(1555,963870386017198219),(1556,15638012046),(1557,1035947225669755014),(1558,10671472779),(1559,136905372827849),(1560,12617969311018801094687),(1561,112711754195080),(1562,1008923974476701785),(1563,160949132097932079029763121166),(1564,6863008500583537827867),(1565,67706930240854047609593887),(1566,26296202859679909463449614),(1567,58034269170230913495998497),(1568,11031450212346624032774),(1569,1089968424253653008),(1570,1139531664151756953),(1571,1026926829993599111),(1572,68915929924028158407221394),(1573,91819892392071),(1574,1026919682899542184),(1575,873801694353686698),(1576,56826413414915839809011742),(1577,810742502202261534),(1578,864790096045736000),(1579,7084265876919165919265),(1580,36574286124867380446691360),(1582,102816753819818),(1583,12416532649),(1584,76473487157030168680571050),(1585,16980517037),(1586,139103389049005),(1587,16980394157),(1588,102815948292238),(1589,9150566928848098377817),(1590,132506654679185),(1591,905307647472943244),(1592,87421510402183),(1594,106115422945461),(1595,12953542837),(1596,792726453418598542),(1597,15168258235),(1598,102815008669831),(1599,68915893012529461171978410),(1600,136902151110825),(1601,10671538203),(1602,16174915754),(1603,132504641413265),(1604,11812397191),(1605,1085466478122352670),(1606,16175087789),(1607,80274080784414),(1608,16175136937),(1609,139104597450940),(1610,9298140900131283918875),(1611,1008909131271159904),(1612,34760011924705551143452694),(1613,9150422813659485626426),(1614,716156463526002742),(1615,1117015863091470423),(1616,87421443252359),(1617,1117015867252736089),(1618,6752197464743073595422),(1619,8929233021562488823895),(1620,869298643206914078),(1621,1026944423790395545),(1622,8892199937224012447774),(1623,9187347845151808798750),(1624,127004197142558),(1625,15637749902),(1626,7158183480143924879494),(1627,7121262966551994310710),(1628,1843419),(1629,1026944424931246233),(1630,972878686729740424),(1631,6936804533559882047509),(1632,9187397389696116138120),(1633,16175112368),(1634,74961998034774438123348116),(1635,113643491624268673533354039),(1636,3357703786016605945871),(1638,100615985512601),(1639,138553901154417),(1640,13490184327),(1641,7158160946752423837834),(1642,851283145185804318),(1643,9799065630),(1644,564559297457987292908827525254),(1645,1026926829993599118),(1646,138554573111420),(1647,37783396492999085485940824),(1648,1116991675178483832),(1649,846818694760842776950768074774),(1650,846824135148410040490903928854),(1651,9298249001915302977622),(1652,1794183),(1653,74962292980016535538368664),(1654,7896057746693142413398),(1655,132504104665149),(1656,74960116241692341310070841),(1657,1080962878159519856),(1658,13651113095330339184727),(1659,111829881506892948957519927),(1660,124806650757288),(1661,8412557571359201657000),(1662,9298249016208954138736),(1663,9150404784419448447030),(1664,136902151209129),(1665,74961665921321318558793817),(1666,106665245892784),(1667,1040456322049695886),(1668,133056746537130),(1669,132502560841870),(1670,12281905238),(1671,103367622207080622914215958),(1672,100616723611783),(1673,126458535788744),(1674,846779546565165203),(1675,124257364656267),(1676,1135039062660751530),(1677,132506654736553),(1678,132506654875817),(1679,127006546411689),(1680,126454441320478),(1681,127006546550953),(1682,11437499272096421175318),(1683,1022419932166848682),(1684,106115422855313),(1685,810742502202212376),(1686,103366643785875),(1688,11811512359),(1689,136905372475561),(1690,1974501),(1691,3039519),(1692,133605024997462),(1693,963853886832238615),(1694,1008905284121591904),(1695,7896044219949998620695),(1696,963870386016215063),(1697,1008885483583037465),(1698,864774697848676383),(1699,1035926881885814886),(1700,11437373169657520111647),(1701,11843201538727830872090),(1702,87421510344839),(1703,11806208974138932191257),(1704,123617129618052973334986786),(1705,7932973744041330139274),(1706,623989487689465360405738193041),(1707,1013431426757107798),(1708,12953550993),(1709,132502560956561),(1710,106115489964177),(1711,1974445),(1712,711652310518341665),(1713,981883686357368922),(1714,9150566947541339070491),(1715,7895922616162319384662),(1716,123315045737123898500644930),(1718,9150422813660022513722),(1719,7895891089862395871265),(1720,846761402274291851),(1721,1794063),(1722,10671562899),(1723,810742502202146832),(1724,15503335559),(1725,252569993078367505851036745734),(1726,9298275989428407902297),(1727,11812552843),(1728,14765744275),(1729,12282364039),(1730,10671497355),(1731,1794207),(1732,869293696008462448),(1733,136902151053457),(1734,711652313672720417),(1735,8486186877131357364311),(1736,7651336278),(1737,8929093430318898413682),(1738,1540309143792574486),(1739,981890834323800154),(1740,284753715345052498618726211606),(1741,7896044216647773003834),(1742,131956832206944),(1743,11585046203638290464813),(1744,133053188816998),(1745,66498447197165125025235088),(1746,16174817464),(1747,8264857497636711743584),(1748,18136064199188363872485390),(1749,12282224775),(1750,8929093430319905046642),(1751,106115221594288),(1752,188030850195478),(1753,136355549855864),(1754,102816619561129),(1755,7158178974346951868550),(1756,126454038667288),(1757,8486466127797655748697),(1758,15906201759),(1761,14697603155),(1762,9150666047630171045977),(1763,9150593984536695742522),(1764,12953518249),(1765,16980517057),(1766,869298094524932241),(1767,623994323687810650511867199622),(1768,96768634265736),(1769,864778000075071521),(1770,7084234350619175419937),(1771,131956831944768),(1772,1135039062661095571),(1774,1080990364205138054),(1776,1026941125121343627),(1777,716152614631325830),(1778,475424289308591641050827194401),(1779,828746454143230088),(1781,7018003431059210846814719629803530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe14237c2f305e1 0x358c31b82f08977 0x24ec2de84d1049e 0x138428e86ff0e02) (w 0x35c0688bc30922 0xe7c30581c901be 0x282c2c28c0307de 0x51c18885931426)) (q (w 0x3641328a0501ba 0xde44ce4447888e 0xe7c0b181c88a8b 0x164c5098a0b0b0a) (w 0x3645028265088e 0x1d6206ec60501ba 0x29bc132c1bd0376 0x1f1a088cde50222))) (q (q (w 0x2ebc0d18111111a 0x6d462a4111832a 0x17ce0b286aa888f 0x182c5728bfd0b75) (w 0x2eb413f80950842 0x37408885bb8a2e 0x22d2088c31101b2 0x2672355c15b02b2)) (q (w 0x2546854701809a 0x44435585ba8fa7 0x36606c80dd0622 0x3763d881b5105d) (w 0x378a088c0950841 0x5d456c45bb8146 0x270431746ab801a 0x22d64da8a3c911b)))) (q (q (q (w 0x2b52481c1471479 0x1aaa23eca6108fa 0xfd453046ab87f6 0x165453049b5873e) (w 0x239c20d86b1073a 0x270628f84ab136a 0x14922f2c9df0bc9 0x47c57d49df94c2)) (q (w 0x7340e98dce94df 0x2b0e0db801694e7 0x69a56ac22917e9 0x2d5a56cc8ef024e) (w 0x213c1dc4ae58bf2 0x29ac1964afb9126 0x27564ea87ee966b 0x1bc459bc151099d))) (q (q (w 0x350c3d64b6b9182 0x34f25b7cd8d0f1a 0x6d44144baf8b36 0xdac2364bc38f56) (w 0x12c14380b688db 0x2f3e0d68824978f 0x2fe66a780f51171 0x14561d683af0a29)) (q (w 0x9943c681b70ed9 0x2f0e5e1886e84cb 0x16f42bc859718a5 0x104c35845978b7e) (w 0x2e442368d3c9807 0x79c1744c5b9a66 0xa4419a4c7385fe 0x320613a8c809997))))) (q (q (q (q (w 0x2b5a685c3231b91 0x2b5a54ac1b5152a 0x9fc12e4d2f9322 0x15ce13f85729a67) (w 0x436071810d0279 0x20aa6a1c087187d 0x2dba6b5c2651baa 0x2c9c5b74d8d9ab2)) (q (w 0x370625785249b7f 0x2bb25e6c1f91799 0x37260b281610392 0x7320f7c27903dd) (w 0x313a6e7c16502c2 0x37561c082610692 0xe126edc1350311 0x6d43dc4dd59baa))) (q (q (w 0x6d43cf4ddf9112 0x281c35b4de38ff2 0xcc12f4de5866e 0x37a615382ef0396) (w 0x1e7a688c0331a21 0x11ea2f2cd410bca 0xd40fd495f92be 0xece1d98626806b)) (q (w 0x3506192831f1899 0x273612b89cd04b5 0x14926f6c4ad0a49 0x3144e94def8422) (w 0x2ec4e940c588a6 0x2ec0cb445d88ba 0x1c3a05dc0f1025e 0x3284078c1a302b2)))) (q (q (q (w 0x214387419f833e 0x67c3ba49d38116 0x1edc0dd8795037a 0x31bc58f419f836a) (w 0x43c6c2870e98df 0x1dd40cf8ca18212 0x6ec0de87b70f2a 0x424387419f836a)) (q (w 0x35e44514df1821e 0x37ce59388a90b46 0xdac0be8a3f1489 0xb46f9817d86de) (w 0x20d44e9870f034a 0x1e540dc8775033e 0x2db251fcbd31be2 0x6e43ba8a3f01a2))) (q (q (w 0x28fe5e98df10f2a 0x310c05781370721 0x29126f9c775106a 0x39c0578a75050e) (w 0x37ca6fac133026a 0x1dd43ca807100ce 0x37de18e8a449be7 0x2ab62648aad02ed)) (q (w 0xb742358aab0be1 0x2ab443c8169056a 0x291418e8cc1028a 0x1d40be8853050e) (w 0x37da0b4c17900ee 0x5a41c482b58646 0xb40be80b100ea 0x37cc3878033022a)))))) (q (q (q (q (q (w 0x1dd43ca883501a2 0xdac63c8a44805b 0x9ec03a82b50712 0x29141438b7e82d3) (w 0x37d40c4836f06d6 0xad41c8416982d2 0x29140738bb082fb 0x2a60be80a9050e)) (q (w 0x1d41b78ddb14e9 0x1dd401681690152 0x1edc0d781b30f2a 0xb60cf8835147e) (w 0xdbc53a8bc50311 0x2912054c28100ea 0x5a605480e7178e 0x4ec0c4804b1b25))) (q (q (w 0x5a605482b502d2 0x60c0becdcd1489 0x2912140c2b501ce 0x4ec02580ad1b5e) (w 0x2a415a81690502 0x68c3db81b30eea 0x2a6016819f106a 0x4ec02589dd1489)) (q (w 0x39c0be4169856a 0x1f6c15a816902f6 0x67c41a81b30eea 0x1c3a0b4c0a9005a) (w 0x5f60338159013e 0x2a40b487b7034e 0x274c0d340a9805a 0x1edc3ba81a302b2)))) (q (q (q (w 0x2a43ca81af0372 0x148c443402d805a 0x2dc0c3838e8153 0x131c29183e904f6) (w 0x1d2429284bd14c2 0x225c429802d110e 0x241c1f08bf082d3 0x221c42988970a46)) (q (w 0x1dd40d587b7005a 0x221c292879502d2 0x241c2914169805a 0x221c48f8853112e) (w 0x5a60b48187805a 0x23e20cfc15110f1 0x225c483852507c2 0x1edc016888710a6))) (q (q (w 0x1e540db8775035a 0x148c0b48835030e 0x2912016c02d110e 0x7d447641698626) (w 0xa065d28828830f 0x11ae362809b0395 0x17c615380d1068d 0x97a4e9c1ab0f05)) (q (w 0xbbc67d825700d6 0x36441b406b8452 0x17644b18a58947f 0x28e40074aad9a1e) (w 0x13325bfc22918d2 0x1f1a5d8c6e51322 0x6725e2c11f0236 0xa5439c4bc792be))))) (q (q (q (q (w 0x343e4ac84789983 0x18fa6d7c43909a5 0x22d460d4dcd85a2 0x376e37884d2916b) (w 0x3366007800919b1 0x189a6f9cc5d16ad 0x3e43f74df58642 0x8d419c4df78f06)) (q (w 0x26b44ea4df98472 0x2e862858ba093ab 0x14826fdc29505d5 0x29044a64dfd8a1e) (w 0x20f231ac51f0c6a 0x376c47e4dff8bfa 0x2c7c31d4e0182a2 0x34d42bb861b0b6a))) (q (q (w 0x238a30dc913172e 0x2fe230dc61b0b26 0x8ac6ea463b835a 0xfc436e822097f3) (w 0x134c11980610806 0x1bd419d8337166e 0x173439987310cb6 0x8944cd43f182a2)) (q (w 0x266e2af8a048dbb 0xe42701c3f909bd 0x8ac13e8c4f18fe 0x8ac1b0834098ff) (w 0x2c3c3e74e058b72 0x16e412b8b510aaa 0x11405a45558456 0x2d2c1504b0f811a)))) (q (q (q (w 0xc4401242a19256 0x148a704c0df1c0f 0xa4c3d44def9bde 0x382e13d8a6a8527) (w 0xa1c706c35d071d 0x381c6948e0b0f9e 0x209c5b682929a53 0x5741494e0b9a52)) (q (w 0x34a441380df1c16 0x1ea45d38d6681bf 0x217c6b787690366 0xd741a2429381be) (w 0x19c0348ccd004a 0x1ea46ba82931256 0x1da40de88270366 0xa4e06f885f1ade))) (q (q (w 0x944b4817b1635 0x68c0d3815d0056 0x209c3d48293021e 0x217c0de8d6f0366) (w 0x148a015c0df0ed2 0xac292802b1aae 0x5746a6847e82f7 0x209c0d587a91c0e)) (q (w 0x1da40bd8789036e 0x2d2c1a2417b81be 0x940bd88630476 0xe3c1c682130622) (w 0x68c07281268527 0x1e240d58b4b0f52 0x1da41c68293063a 0xc44012817b01be))))))) (q (q (q (q (q (q (w 0x5ee188802506ba 0x209c0db85f70f11 0x37c3b4802b02f6 0x24ba015c863107a) (w 0x219a023c047022a 0x23140cc40df8b7e 0xa4e1b28cec82f7 0xfb223fc213016d)) (q (w 0x9bc62743ed8076 0x21b23b4c22306b6 0xd6c3e747899562 0x7c412e435b86b2) (w 0x31941228b4690bf 0xd412b42458492 0x36c158403584b6 0xae615c864c90c7))) (q (q (w 0x209c3fa82fd055d 0x23160fc86c4855f 0xa444328bd51696 0x1aec35082e50b46) (w 0xac41e822b17f2 0x943fa8827055e 0x16846918a04855f 0x1da4115835f06b6)) (q (w 0x6643d447f5907a 0x25a668388ec925f 0x34e43fa82c90681 0x942d382af0456) (w 0x19c362892a855f 0x95c4b98bef173a 0x94198822b11da 0x2d5a164c2af03ca)))) (q (q (q (w 0x8ac54e85f906d2 0x1c9468c47f5804a 0x9411582570b4e 0x24aa4b9c2af03ca) (w 0x345c31c8b9d0142 0x1c94476822b0b0e 0x79401289730fea 0xda401247f5855e)) (q (w 0x7743e6828e92e7 0x2d5c033892b03b2 0xb242d38bef173a 0x94115825711da) (w 0x1ea254ec2af03ca 0x19c0cc892b013a 0x1f459d8bd5028e 0x19cc15781e511da))) (q (q (w 0x1fd44b78bf90d76 0x20f401582c9104e 0x24ba495ca9d004a 0x24be015814702d6) (w 0xa444b98ce70b91 0x2a74495892f17aa 0x794476807d10d2 0x1d5c339886b055e)) (q (w 0x1fd44b78bf90d76 0x20f401582c9104e 0xb26294852d004a 0x219430089731539) (w 0x95c1648d190b46 0x169c15781e50456 0x2a3431e42af804a 0x8ac50942c986c6))))) (q (q (q (q (w 0xabc43380250a5b 0x21962a089e88feb 0xa86149822f0541 0x219c2dc8279118a) (w 0x3752495c025055e 0x209c4b786151192 0x2d442df835b0ace 0xac41e892b189e)) (q (w 0x183c1578867004a 0x15941e682a086b7 0x1afc46386150ace 0x93c413896f070a) (w 0x9842dc827904fa 0xabc433802b004a 0x346c150492b8c1e 0x94157886706fe))) (q (q (w 0xabc4338d1b0f9e 0xd6c49580250446 0xd6e3fa886519ce 0x1f3e1ad860f0c19) (w 0x9e42dc89fb0541 0xd2150c8670456 0x8ac157886713d6 0xd6c15780250542)) (q (w 0x3812150c7cf10d6 0x209c4b7838513c2 0x219c015826104fa 0xd6e0128529055e) (w 0x339c1ad8293189d 0x21ac0ec8869107a 0x219c50285550bf6 0x94150822b055e)))) (q (q (q (w 0xd6c2c982c886b7 0xa8450285550456 0xa861578867004a 0x16dc13085671195) (w 0xc0462c435b8b7a 0x1f3e14980248aab 0x8ac3e7827915cd 0x1f3e1578867004a)) (q (w 0x1f3c012883d1a09 0x16e415189548feb 0x219c15087cf0fea 0x16e23e7c025055e) (w 0xabc433802506c2 0x219c2dc82a312aa 0x9601282a1055e 0x943e782af01bd))) (q (q (w 0xd941b08c4c804b 0x34943088c1a81bf 0x1bdc35481051862 0x10e4379872f12ba) (w 0x1ac42bf83ce8543 0x14bc39285390746 0x123424786d0855f 0x1aec39e8a8a8aff)) (q (w 0x1b4612884208b73 0x97a3e7c3c1172e 0x1fd60518bf50ac6 0x1efa41ecc1117e2) (w 0x20f641e822d11de 0x201a432c0a31822 0x10ac4bd48cb9622 0xf845c4492b884e)))))) (q (q (q (q (q (w 0x2a8a497c41f0842 0x2e74154871f140a 0x255611581f503ee 0x25541b1836719e5) (w 0xcf42d0495583da 0x224c67d872717aa 0x161a19ec95503da 0xcf411e82490e4e)) (q (w 0x7d442781c4867b 0x2a8c38f41c5867a 0x28140fa81c501ae 0xaa619e82a903ee) (w 0x5960b081650e3d 0x88c1a082230551 0x8ac68a42a9867a 0xaa467d89810e3e))) (q (q (w 0x71419e81ed1126 0x90467941c583ea 0xaa6168825718be 0xbc219ec1c50d11) (w 0x28447642ed85da 0xcf4153871f038a 0xbc415482ec854f 0x71611581c5054e)) (q (w 0x1c7a153c8b90701 0x71412f8d1100ce 0xaa40fa81648553 0x5960e285f1068e) (w 0x20cc3da81b11231 0x98462480970ee6 0x95c6f4807d010e 0x59414e82ef04be)))) (q (q (q (w 0x3bc449884f0692 0x37a2043c1c50be2 0xd14177825f00ce 0x71442780870682) (w 0x24bc29240878456 0x2ea421c8bb082cb 0x207c17e8808838b 0x1edc5548802853b)) (q (w 0x1edc0168b848553 0x54440d42ed9006 0x351441542ef90ee 0x17c613c8b50867b) (w 0x11e4344c9591a49 0x125c45cc0f90e4f 0x4144cb886892ab 0x168c50988a892df))) (q (q (w 0x2e5a4b9c8a3140a 0xbec61b459f8b3e 0x278605182ec9303 0x8ac12d820b11d9) (w 0x27ae2cf8a448417 0x1592545c7250b0d 0x2a76115858b0832 0x2a8e17d81ad177d)) (q (w 0x4ec09f83e914b5 0x12e425f8b7a87d3 0x4144af8b848973 0x296e1398742897f) (w 0x1ecc44181af0f21 0x2b9e0d6833c9563 0x2c6e6e9878d0f5a 0x24de1c189370945))))) (q (q (q (q (w 0x2212140c281104d 0x29743d64a4d949a 0x2d2e06e8880968f 0x161a5bdc3fd14ad) (w 0x139c5b54ba78456 0x9ec1c84bb18872 0x30de5268acc9823 0x124c624c0f908f1)) (q (w 0x23be05188ee989f 0xaba20ac4150b7d 0x2d4c1fa841b0aba 0x2e8c56942af875a) (w 0x30345ec8cd295a7 0x24ec2684c0d8146 0x17b669a85ec98cb 0x333659b85c50945))) (q (q (w 0x25044c8874f066e 0x139c47e81510cea 0x15e62bc8c9099a7 0x2fc2673c2791a35) (w 0x7746304ced8786 0x33ee1b38a4498c3 0x4540f9831b05e1 0x8fe29e823e9a0f)) (q (w 0x2b9a652c1151949 0xd7444f4ae78256 0x26060d68980913f 0x2b92122c245174d) (w 0x34d43584ae58bfe 0xf3e4df83ce9a23 0x3362601c3ad1805 0x70454d4cd983c6)))) (q (q (q (w 0x255618089548383 0x31225cc4c10971 0x5bc5bf40c58732 0x130654e88ec82df) (w 0x2b4a31ac53f0c69 0x14dc6f54a9b8016 0x2b4e049841e953b 0x91206cc60f01b1)) (q (w 0xed46014245944a 0x5be04b816e96ff 0x300e191831d0011 0x31c268ac3bb08f5) (w 0x2bc423b4d17821e 0x346e2488c5895e3 0x1eb2510ca210f3d 0xefa59cc7a31672))) (q (q (w 0x34843da454d8a9a 0x9bc51b838e9a53 0x223e2d1888e9a6b 0x18861af897f0c41) (w 0x34e63d582ad0f71 0x1324270894509b5 0x355e68c825a9a8b 0x359e3c580f50fed)) (q (w 0x22cc3cc89d9100d 0x62c0c64d6f9116 0x1e04184881e8317 0x8961128034831b) (w 0x20da6f4c06702ed 0x28843dc4ddf9bbe 0xa7614e87ec9bd7 0x200441982fd1155)))))))) (q (q (q (q (q (q (q (w 0x381e17e8b429c0b 0x972086c8cf0219 0x16e44564e0b83f6 0x9e452d4e0f8f32) (w 0x11ae235825e94b7 0x137a708c0a11375 0x2dba225c4db0896 0xd3c5574e1393ba)) (q (w 0x85c2c08258955f 0x1c8c1f1857d0d62 0x1ac6383871484b3 0x31ea11cc2390e31) (w 0x8fc2c5470787ea 0x1f45e3423f8b0a 0x1c5620d83bb083e 0xcea5e3c3fb1bc1))) (q (q (w 0x10e414a84d3127e 0x2bac5fb8bf49bc3 0xec3e3806f00da 0x6944778c0d17e2) (w 0x22c25fbc0a3034e 0xce419d834f052a 0x2f062348bc09c2b 0x192a70bcd0b1759)) (q (w 0x8143198be1046e 0x70270cc3830702 0xcdc19a805d0462 0x1dec18487b880bb) (w 0x385e70b8b6e9c37 0x3876138827718a5 0x3482376c3610dda 0x1bf43da87cd03f2)))) (q (q (q (w 0x2fbc117827f02c2 0x7e637687a71a0a 0x1d72376c74913bd 0x181c01247cd8872) (w 0x1ec43d389069c3f 0xe445358cea9c43 0x168c3da4ceb84fa 0x389618e83889c47)) (q (w 0x389e0a182d30279 0x16e2515ca2b032d 0x179c51e45b9892e 0x24d433a89411a4a) (w 0x286c60d45e78cee 0x286e3968941147a 0x38a6188837314d9 0x38ae3c582fb1051))) (q (q (w 0x15d261ccc390fed 0x125c3bd457584f2 0x1b4c3324e2d8f72 0xaec02080e1077e) (w 0x19ac097813108ae 0x66c5778677018e 0x19ac0984041892e 0x66c0208677003e)) (q (w 0xc0424b80f5177e 0x31e16a8dcc8083 0xaee5fc822b1841 0xee216ac31f18e9) (w 0x1ce43d643bf89ba 0x30740e644578ff2 0x162c5028ab50ba2 0xee2369c3f917b2))))) (q (q (q (q (w 0x2022580cb01176e 0xba436fc07d0dbe 0x19f435489091182 0x1d1c2d78618976f) (w 0x20dc3f789d5176e 0x2c9441c4c218f06 0x1d1c43686191842 0x20dc24f8bb70e12)) (q (w 0x3d428b8ae713aa 0x55a592c7830fde 0xba4692802100ae 0x1aa448481970176) (w 0x185c3a3867d0cde 0x208c48988390bb2 0x145c573849f0f8a 0x349436f4ae781ea))) (q (q (w 0x19f4354890905d2 0x2543b146df81ea 0x2b9c419842d141e 0x1b7c3a386190ace) (w 0x20dc24f8b251052 0x1b7e3c189d50fde 0x162a573c3db08b9 0x9442de4b258a5e)) (q (w 0x2ba419c4bb78b02 0x19c0b187c695d3 0x1f1a610c0a11c06 0x28461084450136) (w 0x68c0ac87c69843 0xd661ac862298eb 0x274a10dc21b07d5 0x20bc41287630bee)))) (q (q (q (w 0x1d9c3b785f687d7 0xfac0d681b10eb2 0xa8459b43eb975a 0xff45f946238872) (w 0x274e2ec8c1a8edf 0x3736045810f0341 0x57e0af8d4d1541 0x23ae18888eb0f8d)) (q (w 0xf3401e8d331bad 0xc443e3808f11d6 0xc446d58b1a91d7 0x38be0a884d29a9b) (w 0x38ce1f78e318872 0x5443d1811d18e1 0x1f1a71ac311028e 0x8ea71bc3111b56))) (q (q (w 0x45468382f10626 0x2bfc19d87830522 0xc44417867d0cb6 0x181441a482f843e) (w 0x20bc37b84d30872 0x20a471a8e370f46 0x20243b183ef07f2 0x7d436280a104ba)) (q (w 0x1f1a362c3110f8e 0x375a417c311156a 0x1b144174aff8c12 0x61e05081868d8b) (w 0x209c47586c50f8e 0x118409e46c58622 0x15f41f38524904f 0x225467a8860905f)))))) (q (q (q (q (q (w 0x218629b853110e2 0x1de2475c49108e9 0xab63b58777055a 0x33d61888dab1759) (w 0x341e3cb81ad0f71 0x230207bc0f71355 0x29fa4d5cb43116e 0x38d63cc87bb192a)) (q (w 0xaca189c31316b1 0xf1426242b38c0a 0x11c5ad803f01d2 0xc4c597800903e6) (w 0x1143058dab1696 0x17fc1888cf5011e 0x104c0c7403f822a 0x209a023c079049a))) (q (q (w 0xacc178407988ce 0xfe01f8d4c83e7 0x93606a80d11c05 0xace002809b15a9) (w 0xc4e1dd807d097d 0xbc10780d903f5 0x104e2eb8d1a878b 0x1bac37186c30d19)) (q (w 0x11cc3ab89f688cf 0x148a239ca310d76 0x9142d044c589c2 0x46c39042458456) (w 0x564390468d823e 0x24c45a1482782b6 0x5bc1148be89263 0x6e400b416f996a)))) (q (q (q (w 0x2b5608d811f182a 0x4a597c0a3132d 0x220a5acc36b06de 0xd645024b5b9b1e) (w 0x286413e8cdb1aae 0x127c4694be98456 0x2c2410c8c4c91a7 0x2c26661839114d6)) (q (w 0x1bc5338a810839 0xd1446281cd00ce 0x8ac6918dad173a 0x1c3a20ec245140a) (w 0x25c3874c1582d6 0x283c43c4cb5813a 0x5440d287b69987 0x10415441a5828e))) (q (q (w 0x348e2fb879499eb 0x22ba6a6ca6b1489 0x21a26abc7410922 0x127c4f64d8f8c0e) (w 0x27b628b8795194e 0x5126d5c8531bdd 0x18244014e37830a 0x181c4348e39820a)) (q (w 0x37c40784e3b9146 0x221c25c852481e3 0x1dd44298897085a 0x32845e44df19152) (w 0xec5f84bc99be2 0x69c0688d850e1e 0x35ea650c09116da 0x255c14781fd0b46))))) (q (q (q (q (w 0x47401c8803148e 0x1f8400c809d1912 0x22a4135837b112a 0x1c3a4abc0ef0eea) (w 0x68a4abc95711de 0xd2c4ab81a702fa 0x68e016881d069a 0x5ac65a8c7d0e1d)) (q (w 0x36f412f495797de 0x23bc65a870f0072 0xe344d7863d14a2 0x255c0d188350622) (w 0x2f243ca8ca10692 0x25d44cd8a0a8347 0x30a0d1c1a315d6 0x36824abc01b0666))) (q (q (w 0x26c24cdc8a90b46 0x230443c49b18142 0x51c5f78e03103a 0x4146188ac50862) (w 0x291c4cd8802948f 0x1d1c39e867d0dc6 0x21a422784910c4a 0x10841e183c90772)) (q (w 0x16bc3ba809517ce 0x21442168429084a 0x18a41a48853112e 0x228c2fd88af005a) (w 0x255a212c8a90b46 0x4c417380570586 0x1aa41768ac5025e 0xb4428867d0cde)))) (q (q (q (w 0xb0e3db8803020a 0xba439a801f0d15 0x19ac49a85e10262 0x19dc2b682c508aa) (w 0x30c423c86190c2e 0xb0c3758747148e 0xb41a484970602 0x7e3db8803020a)) (q (w 0x1d0400f894b0f29 0x22bc21288870c12 0x225c2d188a30bf6 0x1edc454862910a6) (w 0x2f4c078401f8346 0x98448c40f191f6 0x82c6da883500fa 0x2cf41a4806b0622))) (q (q (w 0x3bc44b8bef17aa 0x2fca035c229001a 0x1bc03388ed1502 0xe0c41a41a39416) (w 0xe401988ec8453 0x30240688bd48587 0xb1616188530e1e 0x225c0b7806b0f6d)) (q (w 0x68c16282c310a6 0xba2035c02d058a 0x26c4451416f8602 0x168c45141a38b46) (w 0x48c575870e8587 0x2dec5fa41a38346 0x1c3c0938cb5045a 0x48e0d180390246))))))) (q (q (q (q (q (q (w 0x2f541488c3d1b1d 0x68e115825f00fa 0x1c72162c55f1919 0xbb611085910d2a) (w 0x105612e84150841 0x8a6130827d0451 0x3102212c4971891 0xcdc6fc82210182)) (q (w 0x17fc40144298672 0x8ac5464455915e 0xd8e1b18cfa8adb 0x20d22c8c9f50e1d) (w 0xce41a4834f071e 0x69a2f0c6751282 0x6643db41238246 0x59438ec07d0146))) (q (q (w 0x1ad432c88970a46 0x33d43db47358672 0x28c43485a312af 0x5944ef848b00fa) (w 0x22bc3a480650a4a 0x29143ca831f05a6 0x9d462182b51152 0xe346ac826f04fa)) (q (w 0x200c39a8349071e 0x214c44b837b0622 0x20d41a78734856b 0x25bc0cb42b5856a) (w 0x290c62147358e3a 0xdec15a888704fa 0x25bc2f0871c92df 0x7c44998d4c9337)))) (q (q (q (w 0x266e4b7899b04ba 0xc440ebc1d70449 0x29141068390844b 0x1c7412e838f06d6) (w 0x266c4b782250bc2 0x17862d188a8844b 0x1c624b7c5b31151 0x266e2008237846e)) (q (w 0x2a442738be10c66 0x169c6618381040a 0x1aec3a6871d12de 0x1ad435786590dea) (w 0x20d45f1834f0672 0x1f8415a8887044a 0x2cac3688972844b 0x225c5888b1f1482))) (q (q (w 0x9e41398a4510a6 0x22c45cb896f8b26 0x7c5004a0b844a 0x20d450582251162) (w 0x282c5214a0184c2 0x221c500837b1886 0x89611288b113e6 0x280650582c31151)) (q (w 0x29120b4c31b02d1 0xad440e431b99ce 0x22c215ac21f0456 0x17ec6ab4a43869e) (w 0x2d0c40e4a478a82 0xbf4016885317f2 0xbe418384549503 0x10842b182c288ab))))) (q (q (q (q (w 0x10b43ba8095160e 0x10b408887748587 0x7d40fb80d895d7 0x278603e89e083ef) (w 0xfe41e580a10845 0x2d543778a9096f7 0x284c2ae8bf08ddf 0x22bc4d680ec9793)) (q (w 0x268c5e485fb1152 0x1bbc458897313da 0x48a377c0a3005a 0x9ec66d88a901ca) (w 0x1bbc41a831104fa 0x280c1f783f910f2 0x3c413088970146 0x3960168225043e))) (q (q (w 0x3c61b0815d17dd 0x5ac091ccb5034d 0x9cc0788a448ddf 0x231460a40f184f2) (w 0x22a42d188a31312 0x1ac4c3822b01e2 0x3940a3892881e3 0x1c3a072c0f1103a)) (q (w 0x51c0ac8a0106fe 0x2074116821f005a 0x39449489790456 0x3c6162825681cb) (w 0xb0c20384530d91 0x11e423b893907a6 0x19dc339895d0dfe 0x1d04016889510a2)))) (q (q (q (w 0x54450688788587 0x97450c8563103a 0xb0c562819b00fa 0x1d044578803020a) (w 0xb42fd8609148e 0xb162a080e50f6e 0xb4507819f0e69 0x21e40a88a00833f)) (q (w 0xb412d8a0f043e 0xdfe16280e50f6e 0x10fe4c2843f1431 0x1832229cbb71245) (w 0x2bcc24083af077e 0x87c500815110f2 0x20741bf84530b16 0x1edc0168897087e))) (q (q (w 0x22a41578a0501ca 0x214c16288a30b46 0x360c06c88ae86ff 0xb141bf86c98bfe) (w 0x96c229858a858b 0x10fc40e8a0b043e 0xb140a3802d0d92 0x228c2d188a9140a)) (q (w 0x291c16188ae86ff 0xb439a85410bf6 0x18244018105028e 0xdfc162860710d2) (w 0x2ef2161c0e50f6e 0x138458888b108aa 0x291444a88510fc2 0x20d41c2827304f2)))))) (q (q (q (q (q (w 0xb4114826104fa 0xb0c13f87750856 0x20d422a8384858b 0xb0c130802d04fa) (w 0x116c308862c86ff 0x22c2229c89510a2 0x8e4229845b92de 0x109c162851d06fe)) (q (w 0x1bfc11483850856 0x19d4339874f0d76 0x1edc01687e10332 0x20d42d3826101ca) (w 0xadc13f877504fa 0xb0c1398279148a 0xb164b782c28473 0x8bc0b0859111d9))) (q (q (w 0x22c45aa881d17de 0xb41148349058a 0xb0c13e883504c2 0x5041e2830c8453) (w 0x1ab407d88ed0a82 0x192c40e86cd01ce 0xd5c1a787cb0d06 0x1edc44a88510fc2)) (q (w 0x3bc17982b701ca 0xbc387430d8f2a 0x39c1178b9d0282 0x8be11588ed06c2) (w 0x30422c86110bbd 0xcdc319862f05c2 0xc34117881d0852 0x20d42d388510fc2)))) (q (q (q (w 0x9cc13c8a4504fa 0xbcc245807f0102 0x3bc35e874f0d5e 0x19cc0cb812d0f2a) (w 0x9fc3ba82290d76 0xb411c807d0586 0xb0c22d80e50f6e 0xb0c13e883508aa)) (q (w 0xcdc4b98a42825b 0x192436680c10a82 0x87c11086910d2a 0xb0c42887e1044a) (w 0xb433981970d5e 0xd02110c0e50f6e 0x23b409f82d7059a 0x39c0a0422f8456))) (q (q (w 0x150416f8bf5005e 0x194434d86cd0532 0x97c19b80c10006 0x894110821f069a) (w 0x21443f0822f103a 0x9e452282b70b4e 0x1fc040807d04e6 0x122c13f87750472)) (q (w 0x19cc0cb80ef0d5e 0x20d409683850d76 0xb4161826104fa 0x27ba001c0e50f6e) (w 0xc3ca8ca701ea 0x1aec33981970a2e 0x9f441a812d070a 0x1edc01682c304c2))))) (q (q (q (q (w 0xc54457400381ca 0x1edc07a849f1006 0x1264495408181ca 0xc8440188af01f6) (w 0xc040879502d2 0xe1435d8673032e 0x225442887e1025a 0x9f441a8261005a)) (q (w 0x1fc1398279148a 0xb0c13f87750472 0x330a001c0e50f6e 0x8a2040c02d10da) (w 0x20604087090d86 0xc04082c51161 0x2582001c23900fa 0xeec1e488691c72))) (q (q (w 0x3943db802d15d6 0xc45485a31146 0x22a42d188a3148e 0xfe431840038006) (w 0x2fbc40e815110f2 0xb0c07287b70482 0x38ea040c003028e 0x30607287b70b46)) (q (w 0x94420d83c30da5 0x21e41fc8a0f15e6 0x51c44b812d82a2 0xb0c00180e50f6e) (w 0x5a446c881c82d3 0x3044548279148a 0x20400181470586 0x82c34f88348183)))) (q (q (q (w 0xd241658a4504ea 0xb41158bef068e 0xb0c13080e50f6e 0x3040408003028e) (w 0x204096881c8103 0xb0c07287b7112e 0x3652001c003028e 0xaa2040c67712ba)) (q (w 0xeec3db81510c12 0xb41fa8b671406 0x11c45a28879103a 0x122c00188871b1e) (w 0xc29288868183 0x1eda060c0c101cb 0x9d46c9412d8146 0x5a61c8838d04de))) (q (q (w 0x19d43db83ef1a5d 0xf8438e80a30836 0x194270890702ca 0x221c0168853112e) (w 0xb44169827b0006 0xad462f8a4514d6 0x5a419788b1005a 0x39436c85fb103a)) (q (w 0x221c42980c1112e 0x4b2032c3110006 0x194096c1a502a2 0x225c5804065903a) (w 0x194292887910a6 0x1960608003110e 0x19cc507860913c1 0x1dd41358b550d76))))))))) (q (q (q (q (q (q (q (q (w 0x22c440e8d8f17b6 0x22a40168065106a 0x97c12381a68183 0x1a84479871d0f6e) (w 0x2a0417e86bb0ce6 0x4b415a86091006 0x19441a80c110f2 0xc443802d1162)) (q (w 0x17ec457881d1b1e 0x2b6447a82a880cb 0x214c4a58471005a 0x221c3048d8f112e) (w 0x255c3ba40c18006 0x30403e80950146 0x225c4a58795092e 0x363c2a0802d10a6))) (q (q (w 0xc44386091006 0x22bc40e89b1025a 0x2fca060c0650bf6 0x13e438788bb0aba) (w 0x30443c89b107f2 0x196001888700ca 0x2e7448c835f1069 0x9843db870f020a)) (q (w 0x26145348bf300fa 0x31ec2af855d11da 0x200c1158d8f005a 0x68c3db40c18c12) (w 0x130405182fd1b9e 0x7c41058835042e 0x2e741b1835f16a2 0x26c406083fd0e1e)))) (q (q (q (w 0x200c00f822b005a 0x17ec45780650c12 0x1aec33989e0803f 0x22bc2af8a8111da) (w 0x9144588d8f0bf6 0x19400f841d106a 0x1eda00fc6091006 0x20d417e87390246)) (q (w 0x2e7413e81470522 0x214c6828bef0682 0x196115806b005a 0x51c56286ef0f6d) (w 0x3c2035c06b005a 0x2f545f58a4514b6 0x2a0435d867300d6 0xd8c6d688b1106a))) (q (q (w 0x17c4457880300ca 0x225c11585fb0c12 0x16fa032c01f1b1e 0x1eda035c01f0ab2) (w 0xba46a480ef0352 0x97a060c1e504a6 0x363c03580c113c2 0xe0435d86a10ce6)) (q (w 0x200c2fd88af05fa 0x1ae41a8349005a 0x3065d08b8d0a49 0x5f412f856317e1) (w 0x1ac0a38ac50f6e 0xe0435d86731b1e 0x200c2fd88af05fa 0x1ae41a8349005a))))) (q (q (q (q (w 0xb410f8a631415 0x67c3db40f1903a 0xe0435d867301e2 0x200c2fd88af05fa) (w 0x7c03588350692 0x2784032881d005a 0xbf41c086bb0ce6 0x363c01685fb115e)) (q (w 0x182440188350692 0x2e441b5831a80d7 0x7a035c01f00d6 0x3c600188871b56) (w 0x302091c6351925 0x101417640c18bf6 0x2abc268823500c2 0x4b65aa86bb1276))) (q (q (w 0x4bc4a98cbf05cd 0x3e424b86a10cd6 0x275445786bb0d7e 0xd3c5aa88030656) (w 0x20d452286090bf6 0x98413e827904e6 0xb406088b101e2 0x1ac032881d1b1e)) (q (w 0x7c44b85f70f2a 0x7e4298003110e 0x284c48982511851 0x277c5fe4065972e) (w 0x27342ca85810836 0x10542df85bd0142 0xb7c429889704fa 0x168c4548003110e)))) (q (q (q (w 0x21e2035c01f1146 0x16fc0a88bfd0902 0x280c55a82510f6e 0x22a42c0841b083e) (w 0xad40a388a30b46 0x7c0018887005a 0x187c5f240f19162 0x9442108b2b04b2)) (q (w 0x3c42de85b70b12 0xc4438853112e 0x7c45185a31152 0x7c68440f1903a) (w 0x5f62da89cc82d3 0x28c3db89811a45 0x984429889700fa 0x221c16f817d0b7e))) (q (q (w 0x228c2d188a90006 0x20d40788169003e 0xb7c0788bed00d6 0x138463240f1803e) (w 0x183454089c10d76 0x2fac1d98147115e 0x9e4522856d18ba 0xfbc1fc843f10f2)) (q (w 0x2e9c63d8a2502fa 0x225c45880f10456 0x22a416f8a0510a6 0x221c00f88a30b46) (w 0x1ae03588350006 0x143c6338b1113d5 0x221c2d188a900d6 0x7c50288a30006)))))) (q (q (q (q (q (w 0x1942ff8d1080d7 0xea2032ca050b26 0x2a2078c4ad003e 0x3dc3db40a98006) (w 0x21a403e80a30612 0x1b6453081650f2a 0x7c016889716fe 0x1ac4018311106a)) (q (w 0x8441308003110e 0xb645788530152 0x225c01680f109b1 0x1784001888710a6) (w 0xe072801f1146 0x2bfa00fc43115dd 0x2dfc4e0402d8b4e 0x2a62d1879280d7))) (q (q (w 0xfd4473879100d6 0x1e3c3c38a61095a 0xa072c52500d7 0x196c05f40f18c06) (w 0x23e205fc2950d52 0x69c068877d0076 0x3de5e98b6d0122 0x7220b4c6010005)) (q (w 0x25ea0cfc15b02b2 0x35820d1c4e309ca 0x3de132878d01ee 0x36145378c130ef9) (w 0x6a62fc8002834b 0x295a108cd8b1a55 0x168c3c8809507f2 0x1e0c5938793042f)))) (q (q (q (w 0x16fc3c9422181ee 0x34ac1438219042e 0xa1c1c8836b06de 0x8841b7836b1a56) (w 0x1df210bc0f70f06 0x57c4c78aa10132 0xe3a04cc21716de 0x8ac1ac415f86be)) (q (w 0x57c13a826f0c42 0x9d463b862082bf 0xc441158df2842f 0xd7c0af82170716) (w 0x85c1118c60842f 0x20020afc31102be 0x2b3210bc79301f2 0x283c3d5422187f2))) (q (q (w 0x1e3407c8ce48447 0x35c2e78c00844b 0x8a607a80e481af 0x5041bc8031009d) (w 0x14fc5eb40318912 0x8be2f38196809f 0x8e650d84e116d5 0x34ea123c2890e6d)) (q (w 0x94450742298452 0x2c242df4253982e 0x36bc1f7871484b3 0x2a4c4fd87208533) (w 0x28c0cd87b88553 0x1a7448c42b580fa 0x20dc0d8826100fa 0x226c0b08257067e))))) (q (q (q (q (w 0x1ee439d80a10e42 0x28e404a87770146 0x95c13c8db28587 0x201408289e6858b) (w 0x1ee416182c50c12 0x233a161ca390146 0x21ac3cb81410e0e 0x215c44d810501ea)) (q (w 0x4ec3cb42c5819a 0x1a9c32c82b50356 0x302406682c505d6 0x317c42b83470522) (w 0x2543bb80a30f72 0x7c4502820f03ca 0x28439081610556 0x7b4402873b1472))) (q (q (w 0xd9467041ed8586 0x7b40b08b9d17d6 0x35fc05081d2856b 0xd146708241146e) (w 0xad40f6885717d6 0x74c15a82a883a7 0xa0f6c22b03a7 0x388429142a98556)) (q (w 0x24cc19e42ab923e 0xb0e07b8782856b 0x314a162c1b90ef9 0x111c70e42cd8b36) (w 0x1d62138c27104ee 0x1dea169c75b035a 0x6de16981b70362 0xcda12cc27d04b1)))) (q (q (q (w 0x172169c151069e 0x816102829505ea 0xa16bc98d0675 0x181400142e18882) (w 0xa8e151800285db 0xa152c2a50005 0x17a4001430d8bd6 0xc6e2ea8002862b)) (q (w 0xa195c9010005 0x174c001433d8ba2 0xac62e082b0867f 0xa1b1c5c10899) (w 0x1704306437f888a 0xf2652a80028767 0xa1f0c5c11409 0x1704589441d8a0e))) (q (q (w 0x10ae2e084c28853 0x2d1221fcb8b0005 0x170459044418b82 0x111e2e084b6888b) (w 0x33f2226c5c116e1 0x1cac00144538b82 0x116e2e08b5688ab 0x11921b8c5c106e1)) (q (w 0x170435544658b82 0x13062e08b3a896f 0x2cf2261c5c11741 0x170425c44f98b82) (w 0x112e2e0844a8973 0xa283c5c11c29 0x3084001435986b2 0x15662e088608007))))))) (q (q (q (q (q (q (w 0x3022aec5c110c5 0x170403240c18b82 0x8962e0822480cb 0xee22b1ca530ec5) (w 0x8fc1fa8afb111e 0x25c1168bf48b13 0x16742f74591800a 0x16560f086410c7e)) (q (w 0x166e437849110f5 0x167619a8a070c5d 0x29322e0c2f319dd 0x63a2e7c48b0a3e) (w 0x3da065c0cb02ee 0x29bc6d3418f8376 0x29fc21c87e28ba3 0x142e2858b8e8ba7))) (q (q (w 0x118626b84610855 0x1fbc6c58b19071d 0x24412e44d78376 0x32722eac1f104ee) (w 0x177e0d080b100e2 0x17863f781bd0fcd 0x149a2f3ccb7016d 0x32da2f4c6d91c6e)) (q (w 0x378c3f785eb93ba 0x1fba2f7c13b193a 0x5e465b85df1bc6 0x1c42f485ef01ce) (w 0x1ff405880b500ee 0x37346f145df8fe6 0x38c1c487bf0fde 0x60e038818302f2)))) (q (q (q (w 0x216042808b0f7d 0x19c06880330f7d 0x22e01b814480cf 0x1fbc2f7c5f71bc5) (w 0x17e63f987fd196e 0x2dc03b85e90305 0x60e04587f30ffa 0x2140c180e70bf1)) (q (w 0x22e2ef808b01c6 0x60e10982d10df5 0x38c0bc8dcd0f7d 0x1c401b8c9d027a) (w 0x1d418c87ef0bde 0x5e604587f30ffa 0x2c6405780670311 0x4d418e8323196e))) (q (q (w 0x26f40c180b680cf 0x378c06885ad0312 0x1fcc3fe8c9d0f7e 0x5e403387ef026a) (w 0x2c401980890116 0x5e4058406782f2 0x16b423f83288113 0xdec04480851bc6)) (q (w 0x5e404587f30ffa 0x19c09e80e31c4e 0x179c3f74085806e 0x5e40338e27010a) (w 0x1a40234067806e 0x3a407183b90f7e 0x11e3f987fd0312 0x2c643f789791bc5))))) (q (q (q (q (w 0x378a023c047047a 0x6241b587ef0126 0x11e02386fb01ce 0x2c641c487db0631) (w 0x11c5e88de30fde 0x2ac0258045009a 0x1ff42fb8067014e 0xb4419440478fe6)) (q (w 0x1ff43f985f680d3 0x1fbc41e8de2810b 0x19c02580451632 0x3272044c085008e) (w 0x2f440d081331ae2 0x2240238067008a 0x1fbc09b838c8117 0x224042808b1bc6))) (q (q (w 0x17ac05940a780ce 0x22c6f187ef008e 0xc641f44047810a 0x1ff4023807700ea) (w 0x22c6f187ef0fe6 0xe22023c0a7010a 0x29e0738139196e 0x1d405683190711)) (q (w 0x1fbc05380470326 0x214044808b1bc6 0x327409d404780ce 0x18e39b8063042a) (w 0x18c3cf81b30fcd 0x11c3af838d1632 0x64c121838e80c7 0x1784031831906de)))) (q (q (q (w 0x1efa031c0470ebe 0x19e47d8bd112ea 0x1fe40d9879f1aea 0x1ff43f980631976) (w 0x1e7a031c0470ebe 0x2143fc81b300ce 0x11c3af806301c6 0x168c2ea87fe808f)) (q (w 0x32dc26b8a6d1632 0x6bc3cf81b90ebe 0x27f43fc81bb0fde 0x2002031c0470efe) (w 0x2c641c880631372 0x1d7c65b84d714da 0x1fe40dd87ef0372 0x18e023877f13fa))) (q (q (w 0x1dfc0dd8a6b0fdd 0x18e53b8063008e 0x11c3bf81bb14ed 0x6e413d875e80cf) (w 0x19c3f789fd0ff2 0x11e023877f00c6 0x2002031c27f09b9 0x2aba033c7ff0b46)) (q (w 0x346a042c2610b1a 0x22640f8813053a 0x22e17e8add0c29 0x2eb2053c58f0c65) (w 0x30fc42240ab9c26 0x432056c00b0022 0x18dc009410d802a 0x16dc6178285198a)))))) (q (q (q (q (q (w 0x321c2c98a410b7a 0x545d68b4b163e 0x3742099cb1b01c6 0xc8c0094135850a) (w 0x25fc00a83e9063a 0x1ec071818901a2 0xdcc6318b2916de 0x4ce00685130266)) (q (w 0x4de18e8323001d 0x6cc00b41398722 0x2afc00441798fae 0x62407381791806) (w 0x4cc0bb8b2700f6 0x227c1b985130a0a 0xe320bbcc630c52 0x318c1b98177026e))) (q (q (w 0x5de1b98dbe826f 0x23c61f4137826e 0x4cc61d80b500e2 0x9fc5d68b1b009a) (w 0x45c3eb4183975a 0x64e0c28071027a 0x62408b8c971bd1 0x34f41ba80e71c4e)) (q (w 0x64c61d8c6f0516 0x2c6c02681350a0a 0x2b41dc8bad0306 0x4dc28885130266) (w 0x4a42da83ec8313 0x1a147138cbd0c6e 0x4d4099828b1a7a 0xcc3eb4135809a)))) (q (q (q (w 0x2d40c28071027a 0x1340c481351876 0xee45d681831636 0x14442898133015a) (w 0x2b41dc8b3f026e 0x144c2888133026e 0x9fc64780b48067 0x4cc5d68b1b009a)) (q (w 0x144c01987a70772 0x277465641358a22 0xe2460186fc826f 0x5dc63181370272) (w 0x4cc019813506e6 0x3741b9897e8067 0x314a019c0331102 0x26c42dd40dd9a16))) (q (q (w 0x4d608d8c068267 0x4de21c89951749 0x4e60b181670f7d 0x25c04e8c570fad) (w 0x60e2ec875c82ef 0x62660f89c919ed 0x1f1a0c9c92d13a5 0x68600b87d7037a)) (q (w 0xdc5d282951581 0x1474112423d8916 0x2b82112c6e90e0a 0x10bc44442438872) (w 0x14e42db8588850b 0x14f429d83b70762 0xa2e0f081db108e 0xe260a889290f61))))) (q (q (q (q (w 0xfbc40b8de1028e 0x8fc5d38873043e 0x1ff40128acb0b0e 0xa2c0b486090c0e) (w 0x76c29e83b50a72 0x14ec61185a703c2 0x143c4ad43b58a7a 0xe245da43b5876a)) (q (w 0x8fc2c383ef043e 0xd240ed853903c2 0x138429e853f0c7a 0x1414439881712b6) (w 0x14f429f863d0302 0x14fc31e836912b6 0x139c43941818a7a 0x181c681844d13a2))) (q (q (w 0x14e4449858902d2 0x220442383b70762 0x77c0ed87eb076a 0x14ec2db889b03c2) (w 0xa2c2fd81810a7a 0x76e3508c1e8303 0x77e17e849101d9 0x1f5a0f0c4fb12a1)) (q (w 0x35466b423f987e 0xbb425b83628517 0x32941458b868713 0x4964e781248763) (w 0x18621d8c0d50762 0x10821dac47712c6 0xa2e1d884830516 0x376a1d8c5251759)))) (q (q (q (w 0x2c6a1dbc8c102a2 0x35409243e98a4a 0x72460b4125890a 0xe840928115039a) (w 0xd8c176412581aa 0x121406a812506c7 0x4945f983fd024b 0x11ec03e88d0824b)) (q (w 0xfec1dd8431083e 0x2d745d643ed9c12 0xfb45e384fb07ca 0x136a1f2c1810622) (w 0xe241fd83e502ce 0x120c06a828b01de 0x6d44194167824a 0xebc304899c8517))) (q (q (w 0x35401d81670892 0xd8a0b3c1250906 0x305c06a81250906 0xec0b381c9039a) (w 0x49606a83a1024a 0x49406a89cf0251 0x4a618b88b2824b 0x1bf2092c4850249)) (q (w 0x1f45ca416782f2 0x1e840d7878082f3 0x1eac0d7878a862f 0x1fdc1db87ec8713) (w 0x49408e85ba8743 0x19141b1411d81aa 0x49408e812101aa 0x4864e78126823b)))))))) (q (q (q (q (q (q (q (w 0x484092848317e1 0x16ea08ec11d01aa 0x47408780d507fa 0x494051841f024a) (w 0x1f6c4ee800e823b 0x6045f241218302 0x49e0c086ec824b 0xd8e0c089331899)) (q (w 0x252a1dcc1810771 0x6044a643e58302 0x11260c088ce87db 0x271223fc1810a01) (w 0x60451944838302 0x12de0c08a60890b 0x1b6225ec1810979 0x60400944d78302))) (q (q (w 0x3e0c0800e8027 0x2e32004c1810011 0x60427f44dd8302 0x12c60c084b089ff) (w 0x2c7a223c181088d 0x60420645018302 0x14460c08742881b 0x2e22289c181188d)) (q (w 0x60462645398302 0x14f60c08cda8a77 0x32aa29fc1810ab5 0x6042d6455b8302) (w 0x163e0c085f68b13 0x2bca2d6c1811451 0x6043e445b58302 0x11f60c0847c8bab)))) (q (q (q (w 0x26d22efc1811381 0x60427a45e18302 0x179e0c08b6489eb 0x241a2f4c18113bd) (w 0x60466c45eb8302 0x17de0c08d408bdf 0x24ba06fc18101bd 0x60463f45f98302)) (q (w 0x8ee0c0823a8c03 0x71a301c1810cad 0x60454d41c78302 0x12e60c084b88c0b) (w 0x2f021dfc181077d 0x60452d460d8302 0x5960c081648c3f 0x13da310c18116b1))) (q (q (w 0x6045f444f78302 0x18d60c08b008c63 0x1362060c1810181 0x6041bb44d98302) (w 0x4360c0810c86ef 0x4c20b7c0f902dd 0x606203812f15ce 0x2d1a31ec27d1bdd)) (q (w 0x138431484c90a46 0x1bf42b08a668993 0x108c52b83cd089a 0x1eac1fc805f19ae) (w 0x1ecc27086290992 0x13fa264c7b50b46 0x15861fc805f1772 0x277406e4641802a))))) (q (q (q (q (w 0xb5462840dd9266 0xb5647b8d0104f6 0x1da4657898b11b9 0xb5447b87ad0f4e) (w 0x7e447f42d58f42 0x2a3462e862683f3 0x20ec0828db08c8b 0xe641cd8b828c93)) (q (w 0x1a0e03e84148caf 0x1e12342c6071075 0x171c2c7862b1a9e 0x139c361872d1086) (w 0x2945d986eb0dca 0xe4c1cb8395020a 0x1e92315c3990736 0x294077810514a2))) (q (q (w 0xa542e687310dd2 0x22fa348c3990736 0x27741b143338666 0x37ba1b1c27d1a16) (w 0x19541c2469584fe 0xe6c513465585fa 0x17ec42a469b8732 0xe641cb8e2e8d3b)) (q (w 0x1aae1c9858e8d3f 0x1aac42184910d39 0x11d405280f90f0a 0x1cc43748399072a) (w 0x29634281690d36 0x164c26e850b0889 0x1b94396865710b2 0xe4c1ca848b08ea)))) (q (q (q (w 0x111641d88550732 0xe540e28465107d 0x5a4303883b072e 0x71627080a51016) (w 0xe4c24880c11085 0x287439e8a4a8183 0x30423a81c50dc6 0xe540af882305fa)) (q (w 0x20ec2fd88550732 0x29440581690c0e 0x13dc266883e814b 0x1244421852109c2) (w 0x1e1437486f508ea 0x216432b81830e62 0x215441d8445014a 0xe5c1ca85fb0c0e))) (q (q (w 0x2960b483990726 0xfe44708a2f09fd 0x273c35c40c185c2 0x71605188ef034e) (w 0x98413e83851045 0x1cf430c85670b7e 0x11d437586e30d86 0xb861cc83950922)) (q (w 0x29416f85910389 0x202c479883e838b 0x12fc03e88ed141e 0x20fa222c399072a) (w 0x23b4405869f141e 0x18f442144658f4a 0x1d940d881b31046 0x7942228465012a)))))) (q (q (q (q (q (w 0x19f435489911a92 0x4146d886eb0dca 0x20ec1c981c50f4a 0x51c24141c581e2) (w 0x3d419d883b0f0a 0x162c3d2821f020a 0x283c67486b91406 0x1e92181c30307f2)) (q (w 0x111634f84d31906 0x34940778303107e 0x1cc4354865b0dea 0xe5c14a869b0e66) (w 0x2940e283e10732 0x2fc458e88ec8607 0x1d5c32b44658146 0x37542fe86bb10aa))) (q (q (w 0xe4c31581b11076 0x120c23287a48907 0x208c13c852d10b2 0x16fc13f876504fa) (w 0x7141f08ba702fa 0xc0c405822b014a 0xfe441f448385be 0xc0c4058c7b0906)) (q (w 0x71605281c507c2 0x1112181c3a50b15 0x248a1d2c399072e 0x111611580a505be) (w 0x2f543d2862b1289 0x6a4232883b0012 0x189c2fe8645009e 0x12c4411833105be)))) (q (q (q (w 0x21641158c850726 0x8ac0be8a8a809f 0x119430d804e88cb 0xbf417d88550f0a) (w 0x9cc13e82791046 0xbcc05282df088a 0x1a4441d404f838a 0x13c40585fd0352)) (q (w 0xbf46d28822809f 0x714179804f10aa 0xe641ca88ea809f 0x21342d18848814b) (w 0x19243d2404f809e 0x1a6c0b4804e838b 0x264c6d744458e62 0x1e9441f883b0c92))) (q (q (w 0xe5c0b581730c0e 0x17341488bd5028e 0xe6c398804f02d2 0x5ce222880b0732) (w 0x26c45d83fd12d1 0x8ac46281730d72 0x5ce02784451016 0x1ae42698175107d)) (q (w 0x2f540bac8c5028e 0x13c1cc83970456 0x2fba222c1730dea 0x1114260822b02ea) (w 0x13c16f8399072e 0x7120bac1730dea 0x26c1fe8a571406 0x7160b986e9009e))))) (q (q (q (q (w 0x1e94077811f1b61 0x283441f83f1074a 0xe641cd80a1079a 0xe940e286b8874b) (w 0x13c0ba880b052a 0x5d60b986f50dd2 0x51c0b684d3107d 0x36c43d280ef1312)) (q (w 0x1ba41cc83970c92 0x13c30381730dea 0x13e027816902ea 0x1fc20b6c3090f09) (w 0x3620b9c04f05da 0x9e412e417599d2 0x13c30587f0838b 0x13c30487f0872f))) (q (q (w 0xf366068a50874b 0x2152222c04f0fe2 0x182c2ff883b014a 0x296421804f0fe2) (w 0x21540fb846f05c1 0xa4430585ff1076 0x294372872d0b9a 0x1e940da83990736)) (q (w 0x210c1888823088a 0x21242d1884d02e6 0x5b2052c04f0fe2 0x215406c82e1022a) (w 0x6d430585ff1076 0xc4441184450f4a 0x2134421804f0fe2 0xe9405288490b46)))) (q (q (q (w 0x13c03287f0814b 0x21242d1884d02e6 0x125c2c7878482db 0x195c39886e908ea) (w 0xe5c41d816d10b2 0x2941cc8393072a 0x17fc1d2817310aa 0x712027c04f0fe2)) (q (w 0x46c4a340a583e2 0x82c0fd411b823e 0x2fac2f7416d91da 0x5ce115820b18d2) (w 0x31c20e2c07d1375 0x2a0c0cb411f823e 0x1d8c0d587a28417 0x1e1a170c1b70f06))) (q (q (w 0x2b21c9c7a7179e 0x6f43b340ad802a 0x82a0dec845104a 0x139c3c4439582a2) (w 0x13942718ac8872f 0x381c40d4399809e 0x22b441988011156 0xc621880308737)) (q (w 0x2b1403e814702e5 0x85c61b43a5970a 0x116a222c88508e2 0xe42113c365044e) (w 0x58c70144659b12 0x24e223ac37f08df 0xf04242448391ae 0xbcc1bc841a8783))))))) (q (q (q (q (w 0x1dcc0d98c3d088a 0x13ec20f8885012a 0x26243da84d509fe 0x1594450437985be) (w 0x86c294854f03ca 0x24d40a085cd05d6 0x19dc1dd848b0e5a 0x2e1425f8aa70cea)) (q (w 0x148c442421b820a 0x1c10d84458366 0x219c067843108ea 0x58c4c487b50886) (w 0x2a9a10dc77301aa 0x219c3c981ab0b9e 0xbcc2228c3c8983 0x10c43b984c10436))) (q (q (w 0x58c4c487b5020a 0xde4221886701aa 0x3542218867019e 0x35cc00a816317b6) (w 0xfe42828502819f 0x11d430483e11b02 0x206c14a80ce81ab 0x2f5406a880108ea)) (q (w 0x29ea067c0db02c6 0x28c206aca0f0626 0x36e17d80f5035a 0x33e0b180cf1c05) (w 0x58e191831d19e5 0x2e1210dc74909ad 0xc6a189c1cf116e 0x594291431b935e)))) (q (q (w 0x5bc2a98040863b 0x179c4558867084a 0x257429181ab0a7e 0x6ac0cd8677126a) (w 0x149410d87930452 0xc7403e80950ee6 0x10647787b5002a 0x10602082ed1001)) (q (w 0x86e31f85d713c9 0x174c1bcc58f0f25 0x10400a85ff1156 0x1ed4177860b10ce) (w 0x21c067887711de 0x10f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,986393881107906624),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(15,63775301488567738366566414),(18,14362787926),(19,103375185313602399407587400),(21,14362001441),(22,105565398114368),(24,4381532844222440022505737640083539),(25,9335137991967364071457),(26,1035927981665894568),(27,14564114486),(31,123157584338977),(32,1080987615492980848),(33,45199106531676837930013731261190864902),(35,12214255649),(36,7969898747490334834823),(39,67),(46,777456570030584208179836887080),(47,120960977551507),(49,136905372541073),(50,1139543212312420467),(51,131956831862838),(52,9150449855604658192552),(53,1013429227599626264),(60,959382729375531144),(64,1292611164287197206),(65,19948530483311984024567814),(66,71635385522569407101362208),(67,8855450565911922999328),(68,41210611604508806885528399841291878432),(69,36574286156377732552253472),(76,8265127751547974066200),(82,132506654679182),(83,14020088496555383291949),(84,131951596724248),(85,1008905832937685025),(86,1008913531800895521),(93,708186330525489717430808944659),(95,130872713745144500380434487),(96,120410953236594),(97,282270278373146871828672757766),(98,2028471242300489109506482273075206),(99,139102986379445),(100,8117522242974715674764),(101,66498963705999737104728202),(103,131956093378672),(106,8080065762536032829471),(107,134702389682331),(108,1035928528602734689),(109,37783174906860529969782809),(110,106113476534302),(111,103916399624360),(114,123709487775768),(117,65289853400927223210492040),(118,4464621020978478514208),(120,1761394),(123,1008889883777048600),(125,117570471175457090184601610),(134,968386080339550344),(136,1622161),(140,203417369329699),(141,9298127374490807648380),(142,1728663),(143,118208171556999),(144,869287097328083083),(145,76473450461724046781857980),(146,123709555278018),(147,15101255874),(148,9298276029016866521177),(150,20771459291823392190458139155609419802),(153,127004264513674),(154,8265109706363072757856),(155,34760011924706101771321366),(156,986388384355237942),(169,122407096840672632358789126),(171,222849156487367540645478612998),(175,16980123835),(177,8855306451825036828784),(178,15101304974),(179,67705675727151245697269793),(180,1892466),(182,1035930730847387782),(183,11437526309087280939033),(185,12550619278),(186,1035948323100368993),(187,8265006123571307733025),(188,43222492662000807533862934),(189,19647110820264355939172366),(190,8892398124748231852202),(191,11843327642267988451354),(192,25577393817150390941041997243886271631642970898438),(193,37783396492984790827851801),(195,12550856839),(196,284755831075917288663650066470),(197,76170444067907465326575764),(198,9150422813657874776121),(199,1008889885924794401),(201,2535600816705977789725482202652727),(207,873792346625630342),(208,67706930105748257946779681),(209,117269494288334069109948482),(210,968361341260800024),(212,2039922),(219,711652313672458273),(222,1008913531800780833),(224,3689583026114675408906),(226,14429511695),(227,98967590600871),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(231,11806461178467179749408),(232,14905419600110310195234),(233,136351992594552),(234,873797843311214726),(235,126456052449453),(237,15237528551280588808230),(239,36574175444400187866800160),(240,15101288643),(241,107214464712872),(245,1324114368224616454),(246,16644530296),(247,132502493708423),(249,56221839838157080735432850),(251,100616522113121),(252,8264983605017978347550),(253,1035927981128999046),(257,86444690122021900145393695),(258,6368961371981203987926392372650033),(261,18136064199188913963876374),(264,75262753524965619140796440),(267,8855256894083166822423),(269,113648362109707314510372920),(270,7416487435123968778406),(272,66194370657973198062354454),(273,86870948790302),(274,583961764442307558823894739001171610361888),(275,842273197957423219),(276,1013393482733314071),(279,3914940843157395123115444261830678),(283,33853944681719847845167138),(284,4650049758758457268843672161872494016852082710),(285,98967926169768),(286,537320987417808517285672173590),(287,67706930159792552986853409),(289,103367400765086945107173401),(290,138554573078715),(291,132504104542361),(293,26599578080260235488075790),(294,14698078355),(297,15168397489),(300,16174817467),(306,1008889889078911009),(308,5239285192883954139162),(310,277328793864097631546246447120),(312,58035080966592741019230241),(320,846816881224440323224990384150),(322,9298276029017134923869),(325,8855301908088200896543),(329,963874236656844886),(332,856689267160496350483743719446),(333,11289920815357093109778),(334,9150449853955188408377),(335,132506990493897),(336,859166961513258265664530341919),(337,102816485367922),(338,99517816004722),(339,19647258430245742634549270),(340,842266599142613106),(341,123705662578718),(342,7505115550092362133623752429551632),(343,1974477),(344,819754100241612915),(345,126456388042891),(346,8264920551324593168415),(348,2312442301262406305528384630046738),(349,1441254689458290720),(352,14020088496554242416693),(353,1008911879848075288),(354,45944568216195854193926161),(356,1139540460647653546),(358,3914950763908924189811467533164577),(359,139102986346675),(361,94905288935630121780789279),(362,9187487461137363451934),(363,1400651923061030938),(365,299616552599018869327990562838),(368,864778000075456545),(369,123709353853068),(374,1499250),(375,8855419042361449373723),(385,11585573202866460909618),(390,134704470073458),(392,1581239),(393,299607786041985620508739362830),(394,139104664068210),(395,6862900447730471485473),(396,869296444452053046),(397,559612373299330689999435923570),(398,1843342),(405,7158178972145177116786),(407,1116994424628682904),(409,767549120744280908782603853851),(414,15235440754),(415,15235178610),(417,68312426362018359441178758),(428,869297544567799922),(429,72846488039983529633185824),(433,16174817433),(440,1139547058120007795),(443,76471716120964359726964873),(444,1080987618647080984),(447,120410684416114),(452,8043492068447883051041),(457,878307491057958945),(458,27505276271257128777539606),(459,37783211994024354503131168),(460,2515308503280075556285756197109812),(461,6490995069910590485377454237941792),(464,4422025862299828705672540457263126),(466,10552379831124628865055),(467,14794739153262386675778),(468,15436792013),(472,972883083232673825),(473,1117019165787865203),(474,36573843362474465589395478),(475,27506087995559712257204246),(476,116561924391106),(479,9187564032779477336240),(480,7933045819780531167379),(482,1035919732711039073),(484,986406529451376754),(486,1499295),(487,126458200146120),(496,15436898419),(498,139103321997465),(500,972883083232739361),(501,864777999537676319),(502,1139534415615557826),(504,34760233285631685872205855),(505,126458535788749),(507,139103389311181),(518,121510599082126),(519,15168282794),(521,74051171000361621890990112),(522,132503366402190),(523,9335043396580691574928),(526,1139540463198052466),(530,12618117929805699014681),(532,9335169523761758765171),(533,8117553798412569755763),(535,9298276025712023183453),(542,16175169681),(543,986399381619105906),(544,1013430327044579443),(547,75263934292251464387018867),(548,977399330331181209),(549,8080637785666051260531),(550,9298240001319695466611),(552,117570471193471488694116358),(553,9298239943588489093232),(554,131951999467550),(555,4543710409148386094868209466605594),(557,6936818044912748806259),(558,16617236399593237087901235419493253126),(560,8117553800061971415155),(562,869295895233044592),(563,849264650346164774728439889952),(565,873796745410429074),(566,16711688373),(567,14698561683),(569,3579439765654531617179110517549393493321203744),(574,1013430327245988034),(575,1139532216458084546),(576,14698602650),(577,10588976087196683132960),(578,7933045819780329840787),(579,896316391606640786),(593,14020088509750865256508),(595,29319845736440270149992480),(600,1121515617918664857),(603,1013429227600052418),(604,9335065930523223466099),(605,792336940066679315466660741152),(606,1121520016837673154),(607,26297162157928485549760526),(609,9335169526510873321587),(610,1843293),(611,1117016417008943256),(612,8855148792848904331294),(619,1013429226861772953),(620,136904298823874),(622,1139543211440177346),(633,8486367051903113371681),(634,1013431426891710658),(636,6899902032168378056819),(638,309521584070576447955929595929),(639,121510733349058),(640,139103053611202),(641,1135039062661112010),(643,777502511240898437642916806682),(644,8043492068451037167649),(648,98968060395688),(649,106114953126023),(650,1135030266232520905),(661,23757373539),(663,1859799),(668,121510599155912),(669,98967859069096),(670,106114953126030),(671,136904298963138),(674,569517102945257196904988704902),(678,12027750053606685204486),(682,299616551934913580619228512281),(683,128106662256808),(684,1666451723256750181),(685,123708749922457),(686,950359589014364275),(688,127008291438739),(689,9150449851753615007760),(694,16443203765),(695,13282160193960348811304),(696,1121528812729376962),(697,132506654941329),(698,139104396042409),(700,16712081577),(702,1117020816129196200),(703,123314123386405015691821122),(708,16711950530),(711,15101083801),(712,126456052310155),(714,76473450412170705508991157),(715,9187564015185411948574),(716,16980222122),(717,9150593986729276547159),(718,37783211994004011390222378),(719,16980517033),(720,1135039062660710570),(722,26106265702),(726,98967590625448),(728,26106183779),(730,120410080870554),(732,124528251295933721028591641),(733,87420973432966),(736,132504103657529),(744,8265109706362737270880),(745,299616249482075199291347124249),(746,76473708761179823499968706),(751,1117025213840326871),(752,123709622509771),(753,503638508511097501600358499547805483597858),(754,963870386419859479),(755,1013431426757615810),(756,123709488201922),(757,123709890822338),(758,139104395993282),(759,98967590600846),(760,132506654687401),(761,58035339135439730027274273),(762,837748703112208442),(763,1121502422503915692),(764,14832836750),(768,132504171847867),(769,8892285518812213018793),(770,1035945576267628679),(774,8892375600152152965314),(781,16980582641),(782,139104932995265),(783,132503232209073),(784,106115557032083),(785,299616249518986732075724759071),(786,62476231120297846563851675032787419202),(792,1135033562888102030),(794,120411087536322),(795,139104060121269),(797,2398346975798534291481),(800,15503941779),(801,14351864145614343323654),(803,14499438098204019736582),(805,14315123789751604543522),(806,2312442300355490579888528234397714),(807,2434136759790973803798492227059736),(808,15089733908562725388294),(809,15089887040847405711394),(810,96723400707105666021908512),(812,3514655),(813,3547451),(814,37782916774058281973399612),(816,837768498281513018),(817,3481873),(821,3449113),(822,3514649),(823,3547417),(824,3288653839),(825,3383583),(829,9150593972441799458873),(830,3547423),(831,14499591230488700059682),(832,14647165183078376472610),(833,132503366402063),(835,26576027750),(836,12654984380961251581974),(837,1751956332824813574),(838,9150553421901131235448),(839,3350823),(841,557110800890329562071922311200),(842,132506252230801),(843,213860112490506),(844,3186995),(848,3383607),(850,16926990841650492131688462),(852,3547447),(855,3383611),(856,2957667),(859,14020088512500852293692),(865,3547457),(866,963870935370252352),(867,3689727158897085054986),(869,14647165200672710262850),(871,14942313105852063088706),(872,13289005227),(874,1765467133854670854),(877,109412816633991),(878,11611021454),(879,614076294640189571752417296415),(880,1819510327235371014),(881,3383639),(883,284755528881373903497283764246),(884,3514711),(888,2842911),(890,3514715),(893,819754099772031030),(894,711649014735487006),(896,69521130730605173451858054),(898,3514721),(901,3252579),(902,1035908187906162790),(908,33853944681719847509622818),(909,7707625169460437396075983185444930),(911,1080944184179867760),(912,1116972981198831736),(913,136355079839911),(914,2040035),(915,284752808613717738307371589654),(916,3579060201952221806617),(918,3416435),(919,3449203),(924,26296202859679909463449626),(933,2454431560583041301546289728946210),(935,3416445),(936,27808651491856696322809878),(939,3383667),(951,1622155),(974,15532703502249109282872),(993,837749804301860922),(995,864771402066083904),(998,36574286205931623916429337),(999,1139543211305935019),(1001,16174629009),(1003,1008886590141939808),(1004,126453434687585),(1005,12953428113),(1007,596758430023459518457370312736),(1018,896316392814665862),(1031,8265105217604838694970),(1043,1116980129165262968),(1047,1117020816129401000),(1070,8043744286519219970071),(1071,127005405552782),(1074,12215115830),(1078,12987070831177367224352),(1094,37783211994006760236449824),(1106,136354877866097),(1114,287236849089221411937397956634),(1115,2629919),(1116,284752808613717738307371589657),(1117,1851531),(1118,9150621011629736509529),(1119,11437373169657520209951),(1120,10551947470165694996502),(1121,1654929),(1122,15503540359),(1123,3449209),(1124,3088705),(1125,8892321535513731235894),(1126,8264979067335235330075),(1129,309521583664748077784295014425),(1130,8486484160886587252763),(1131,2892063),(1133,1080990364070625377),(1134,1080950781651984414),(1135,11584893080700599877643),(1136,14765744338),(1137,1933507),(1138,1654855),(1139,15503909066),(1140,13557260427),(1142,12550717582),(1143,1302675),(1144,1441214007528063008),(1145,86441553801713007995387935),(1147,869298644481982494),(1148,13288857745),(1149,10671562887),(1150,10551947470165694996494),(1153,11585253399457786454071),(1154,11437526296992653131814),(1156,10551974489564368805902),(1157,869296994879168658),(1158,2629947),(1159,309514328670813196232205615135),(1160,15101173919),(1161,16980517096),(1162,16980386011),(1163,139104396001482),(1164,19647258394216945615552526),(1165,103912170848314),(1166,87421510426771),(1167,15101141145),(1168,309521584070576447957808676896),(1169,1085493966248738986),(1170,118208171548814),(1171,118208171557017),(1172,1302682),(1173,14315123814493300736017),(1176,13023964301730452537376),(1177,1581229),(1178,3449143),(1179,309520072249192106574746091552),(1180,12987052816778924843040),(1181,3383643),(1182,106114214731921),(1183,2842939),(1184,3416379),(1185,2580767),(1186,85221144477754),(1187,1134987379708313724),(1188,837756952268292154),(1191,1139534415413846106),(1192,14765744323),(1194,36574249186331140179812377),(1196,2810167),(1198,3449175),(1199,1292580927314640918),(1200,26599578080260235488083990),(1202,309519770017737215563647942678),(1203,7896026205551691227270),(1205,131956831895610),(1206,16980123821),(1208,9150593984536427307062),(1211,1035927981263085710),(1213,14315123807345938333762),(1214,1187979),(1217,309514329630174497402702397472),(1218,12550799526),(1220,10671571094),(1221,132504104698040),(1224,3416411),(1227,15503909006),(1228,12765664863547799822362),(1229,33853944677216248217796642),(1231,139101174407321),(1232,16108011715),(1234,8486484121853924925523),(1235,8338770595062685450374),(1236,16174653606),(1237,309512515282083774287235506198),(1240,1892487),(1241,16174096433),(1243,3039553),(1245,14429569159),(1247,195),(1249,37783211921949166198521888),(1251,2332704912893443004169322554933270),(1252,3039543),(1253,7969898772231695442056),(1254,1049465169229775018),(1255,1237127),(1256,4612231017211802386520),(1257,916113412467674390415538610231),(1258,1116998272919207993),(1259,13872496542212319518776),(1260,13872496542762679066649),(1261,9298275992726473170974),(1262,12953493657),(1265,1414215499172503594),(1268,8053899350),(1271,7651115062),(1272,828762947891413043),(1273,2072801),(1274,11208343687),(1275,13651153631026661179442),(1276,4464580488031405129753),(1277,1392775),(1278,15100985398),(1279,1116976274834137143),(1281,1654943),(1284,10671538311),(1286,14698463374),(1287,1794190),(1288,15167774859),(1289,139104396001450),(1290,9529810983),(1291,13557432455),(1295,1080987066475610142),(1296,7084369466306188484638),(1297,16710811702),(1301,27808651527870649867649046),(1302,16174678189),(1303,14430060745),(1304,309519768837001462063827255318),(1306,12618469225971206258775),(1307,12684992654),(1308,11409891470),(1309,284744042757759830836367278102),(1310,11585073225236054728730),(1311,74961887183172657987985472),(1312,132506990731465),(1316,14698438810),(1318,8855446079355061403737),(1319,139103322202328),(1320,1302678),(1324,13872496542762007986201),(1326,9298140884736309698590),(1327,1103501219409182857),(1330,113643639274792352479641625),(1332,13557612703),(1333,12953493680),(1334,9150454358654328406168),(1335,118208171483271),(1336,1117016417008984216),(1337,9298239983722609852550),(1338,12953518253),(1339,12214599734),(1340,10671538315),(1341,1794246),(1342,299610809352780439751368302624),(1346,1085497268139204777),(1347,139104395952301),(1348,136905372786864),(1349,16712040618),(1350,134702725243050),(1351,139104597278907),(1352,12765709902292852490266),(1353,1269899),(1354,240188176272918688670088126495),(1355,29319845736440270149648410),(1356,1562812850090295378),(1358,856689871660317657048476237834),(1359,16980394189),(1361,2398324455051618361358),(1362,16926990841650492131721238),(1363,26599578134303431016497166),(1364,26599578080272879938953242),(1365,16980123832),(1366,309521584070549423609117614102),(1367,37782916774043986778521632),(1368,8486511167094544711713),(1369,12953518261),(1371,16174817449),(1372,819708464468508697),(1373,10671472775),(1374,15101296729),(1377,44131105699797613446176793),(1378,10551929453568162258970),(1379,130307229155533),(1381,1135039062661095628),(1382,542278793642921171429886263318),(1383,1933451),(1384,33853944717761840547381292),(1385,13557293201),(1386,64985629549024475609833505),(1387,12765561280205473407007),(1389,544755279439118142566552436874),(1391,36573843362462369485094944),(1392,12618009843415447429145),(1393,1843413),(1394,1121499673859096746),(1396,37783211921946417352228890),(1398,873795096142897298),(1400,42041297796418856933272514776873041942),(1402,13651113095330674655303),(1403,132503433461929),(1404,206716307021912),(1406,7626953570371634206016490371997718),(1407,131954281734208),(1409,4021727996733640753158),(1410,12953518141),(1411,11812520081),(1413,120960977551387),(1414,10552235715936553009183),(1415,96767292088455),(1416,139104395952309),(1418,13872496542763148582935),(1419,3039579),(1421,1008911880251703329),(1425,1139516821147566234),(1426,14430060714),(1427,132504104698001),(1430,132506721984657),(1431,15503909023),(1432,132506319544525),(1433,132504104665233),(1434,74960522092585459152912536),(1435,12765561280206010277919),(1436,37222278495847171376844260680000602142),(1440,132506990616777),(1441,11806479192865622130720),(1443,9298167939323516395550),(1444,106115422855322),(1446,139104395993289),(1447,1589839395187032124),(1448,127005405561001),(1449,16175087821),(1450,11806479192865622065184),(1453,8486511163792654278743),(1454,9731924104),(1455,16979959901),(1456,960671696029296940649682370594),(1457,120410079993883),(1460,15237528569424879747159),(1461,27808651527885493341773846),(1462,10671571089),(1463,1008893188151312417),(1465,126458401571018),(1466,1121523865061097589),(1467,569517707961641409315949715604),(1468,131956832157786),(1469,14698602631),(1470,15503802569),(1472,15503941847),(1474,10551929453568162258958),(1479,1117015867454570701),(1480,16174817453),(1481,1139543212379611305),(1482,27808651491856696255627278),(1483,16980517040),(1484,19109721485375914416294164928141738016),(1485,15503802503),(1486,103366643761299),(1487,34760233285634986286137366),(1489,13490045063),(1490,12618090910408166268950),(1491,15839543483),(1492,12618090910408166268998),(1493,309521584070535900715876286496),(1494,1008911880251637793),(1495,4543737650481146651058823999266847),(1496,2535585955985303265378411156332566),(1497,27808651550416138681237526),(1501,4464548965583463874585),(1503,16926990841650492131713038),(1505,8265123235304366096417),(1506,7932964730244871307328),(1509,1008906379672862737),(1510,127005405356167),(1513,1302667),(1514,12550815898),(1516,139),(1517,1794193),(1518,123615100291544634567647238),(1519,11806479223652350337056),(1521,37781330205425513064038426),(1523,1679505),(1525,102816485294234),(1527,12617998490),(1528,1622175),(1530,1035927981263011974),(1531,12886204480),(1532,11806790008310522642464),(1533,14429593735),(1534,1049465171377447046),(1535,981886983952621703),(1538,8264825944946160115767),(1541,873778601589293190),(1542,12282224791),(1543,14429708423),(1544,12953518225),(1545,14429708435),(1547,15168397482),(1548,544759813427198308464242081834),(1549,111829918476942290041921591),(1550,120410617757843),(1551,11437499272096421175334),(1554,37783211944481459865616416),(1555,963870386017198219),(1557,1035947225669755014),(1558,10671472779),(1559,136905372827849),(1560,12617969311018801094687),(1561,112711754195080),(1562,1008923974476701785),(1564,8043618185727237677083),(1566,26296202859679909463449614),(1567,58034269170230913495998497),(1570,1139531664151756953),(1573,91819892392071),(1575,12618009843414642122777),(1577,810742502202261534),(1578,864790096045736000),(1580,36574286124867380446691360),(1581,1121528813400367200),(1583,12416532649),(1585,16980517037),(1587,16980394157),(1588,102815948292238),(1589,9150566928848098377817),(1590,132506654679185),(1593,11437526317883373985814),(1594,7084265879117853933632),(1595,12953542837),(1596,792726453418598542),(1597,15168258235),(1600,16711688361),(1601,10671538203),(1602,16174915754),(1604,11812397191),(1605,1085466478122352670),(1606,16175087789),(1608,16175136937),(1609,139104597450940),(1610,9298140900131283918875),(1611,1008909131271159904),(1612,34760011924705551143452694),(1613,9150422813659485626426),(1615,1117015863091470423),(1617,1117015867252736089),(1620,869298643206914078),(1624,127004197142558),(1625,15637749902),(1628,1843419),(1632,284752505349182113926925770778),(1635,113643491624268673533354039),(1636,3357703786016605945871),(1637,1414228693312036906),(1638,517286689366230118061172669833153459150879),(1639,138553901154417),(1640,13490184327),(1641,2535585955985303143781221217329166),(1642,851283145185804318),(1646,138554573111420),(1647,37783396492999085485940824),(1648,1116991675178483832),(1649,846818694760842776950768074774),(1652,1794183),(1653,1117025211692531864),(1654,15503794335),(1656,74960116241692341310070841),(1657,1080962878159519856),(1660,124806650757288),(1663,9150404784419448447030),(1666,106665245892784),(1667,9150296712871999447073),(1669,12953395353),(1670,12281905238),(1671,1400667868462891030),(1672,1117025214578606280),(1673,126458535788744),(1674,1540340479806816278),(1675,87421510426759),(1676,1135039062660751530),(1677,36574286124867380379582496),(1678,132506654875817),(1679,127006546411689),(1680,126454441320478),(1682,11437499272096421175318),(1683,1022419932166848682),(1684,131956831666206),(1685,810742502202212376),(1686,103366643785875),(1688,11811512359),(1689,132502292406414),(1690,12953428110),(1691,3039519),(1692,7505105637502890508614596360028190),(1694,1008905284121591904),(1695,7896044219949998620695),(1697,475416733042563173506897158177),(1698,986399378061893690),(1699,1035926881885814886),(1700,11437373169657520111647),(1701,11843201538727830872090),(1704,123617129618052973334986786),(1705,7932973744041330139274),(1706,623989487689465360405738193041),(1708,12953550993),(1709,132502560956561),(1710,106115489964177),(1711,1974445),(1713,981883686357368922),(1714,9150566947541339070491),(1715,8043600154838469697559),(1716,123315045737123898500644930),(1717,1008911879848984609),(1718,9150422813660022513722),(1719,931007081019835655304376189044),(1721,1794063),(1722,10671562899),(1723,810742502202146832),(1724,15503335559),(1726,9298275989428407902297),(1728,14765744275),(1729,12282364039),(1730,10671497355),(1731,1794207),(1733,136902151053457),(1734,8265010643114659086369),(1736,7651336278),(1739,981890834323800154),(1740,284753715345052498618726211606),(1741,7896044216647773003834),(1742,131956832206944),(1743,11585046203638290464813),(1745,66498447197165125025235088),(1748,18136064199188363872485390),(1751,12765664862997775466522),(1753,136355549855864),(1755,7158178974346951868550),(1756,126454038667288),(1757,8486466127797655748697),(1760,15101255833),(1761,14697603155),(1762,9150666047630171045977),(1763,9150593984536695742522),(1764,873801143859503238),(1765,16980517057),(1767,124807120380038),(1769,864778000075071521),(1771,131956831944768),(1772,1135039062661095571),(1774,1080990364205138054),(1775,9150593972440189042721),(1778,309521584070553912365539541018),(1779,828746454143230088),(1781,9150449851754554531870),(1782,16711950551),(1783,132506252230832),(1786,9187577554574280925337),(1787,7084369463005371957271),(1788,1414190210337841178),(1789,11437499272096353927190),(1790,16980386008),(1791,16711704662),(1792,27506087995559712257204238),(1793,14698561690),(1794,9150666030035837517881),(1795,96718677800160054364004384),(1796,14362820694),(1797,8486322025806873870470),(1798,12953542832),(1799,8356976724428044529208138765180960),(1800,1761415),(1803,1008899235867918369),(1804,64475265903537215234865257122017591328),(1805,9150296712868308394014),(1807,15503638614),(1808,1013431425616298014),(1809,131951999377438),(1810,869298094323663001),(1811,972877035583225992),(1812,1139547058120065176),(1813,8043645190834743615543),(1814,9150296712869919252510),(1816,104576326557677776622018591),(1817,104579573292723340455665695),(1818,5801393134317497642352485331558432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c222c0150b1d 0x23bc3da8087035a 0x306a043c3111066 0x14fc45544758e5a) (w 0x135600a81268983 0x143c45681830981 0x1e4c0438801002a 0x13544338439088a)) (q (w 0x148c06788770082 0x206c1778a3a8083 0x11162a9816e810f 0x76423244c1884a) (w 0x22b41b9841688cb 0x1bfc28e886d09c2 0x1dcc0d98ac50ce6 0x4fc5c78a5e882f))) (q (q (w 0xc346aa80d11bce 0x33cc15282dd062a 0x5420b84650c42 0x22140d48dc501c6) (w 0x200406788770082 0x23bc3da886705da 0xaf41cc40d194ea 0x1bfc30b851d10da)) (q (w 0x19dc33983d3118e 0xa965628aa90e72 0xa940d98d5d0ee5 0xbcc19181630c42) (w 0x3714455889101a2 0x21dc02088850352 0x219c1768801019e 0xa92068c8ef0f6a)))) (q (q (q (w 0x22444198e05036a 0xa9216ec8ab1002 0x3443c981af0602 0x6a44558dc505ba) (w 0x33c43b889110ce 0x10444288ef0f6a 0xe62068c2ed1002 0x147443682bd07b2)) (q (w 0x231c37f86170c32 0x65c55286770ce6 0x34607880d0861b 0x1b2a20bc04f0ca1) (w 0x13c1d34465809e 0x135602786ce874f 0x190a27bc04f12f5 0x13c323450b809e))) (q (q (w 0x14fe0278b988a5b 0x18922b2c04f17b9 0x13c3a545cd809e 0x18860278ad08b9f) (w 0x3ea312c04f1ad1 0x13c22840fb809e 0x55e027815688a3 0x30a315c04f0e35)) (q (w 0x13c0a940c3809e 0x1176027845c82a7 0x24aa2bfc04f0afd 0x13c041463d809e) (w 0x68e02781a28107 0x1c7a027c04f0301 0xcc470441818136 0xb6188802c8c7f))))) (q (q (q (q (w 0x63a149c2931c11 0xc44485418f8a2e 0x19161888a6c8c87 0x8920eec1dd044d) (w 0x257c562422588e2 0x2ce43dc4227820a 0xcf445d46479bd6 0xf241f088ba867b)) (q (w 0xf261fd88e707f6 0x34225833d09bd 0xfec47483fb0792 0xcf46c08342867b) (w 0x17e02f833d039a 0x13da1a1c301009d 0x275c14b83c98a16 0xbf457e429785ce))) (q (q (w 0x13de0468d3287f7 0xe0419b82f313e1 0x19d433989410d76 0x84c2f743378332) (w 0x1812324c25d03e6 0x284305860915c6 0x16045a08d108ca3 0x1c7a230c51f08c2)) (q (w 0x1e4c493815b11f6 0x2e407f80f31c12 0x192c07d850b0f6a 0x1f74448881b0696) (w 0x6b41bc88848173 0x20cc3da884f036a 0x38c022871e81e7 0xe0a07fc13f0286)))) (q (q (q (w 0x3d4043413f82fe 0x265c704417f85f6 0x206c14a873906f3 0x1640e0438385de) (w 0x12c44bb80fe8caf 0x254427821f0b32 0x3fa342c3e11176 0x65c70480ef096a)) (q (w 0xcec35a8659158a 0xd3c45688bb0d0a 0xf84177881b052a 0x3814179817f0f26) (w 0x3822348c37b05be 0x1ad432c8ac50bfa 0xbbc40d8691147a 0x265c1bd82df1c0a))) (q (q (w 0x382403e82630ee6 0x1abc35d8381158a 0x28f435a86590332 0x98e177881b027e) (w 0x9b4348c07f01f5 0xbe417a82630c96 0x1aec0cc81970702 0x4fc35a86af0cb2)) (q (w 0x206c3ee8891147a 0x3fc3b9426385de 0x3ec25a805300fe 0x2b140cb8e0901de) (w 0x1dca029c7dd0332 0x402c80550086 0x197c3c981c10d0a 0x15043ee88910cfe)))))) (q (q (q (q (q (w 0x1cb4331833b0bc6 0x14c33a86791282 0x381417e837d0c96 0x1f7444882f305f2) (w 0x1e4c177829505be 0xdec1a6834b02fe 0x206c131834f115a 0xd4c6fc86328003)) (q (w 0x2ec00d81568087 0x1172029c0570262 0x14741ed801b09ca 0x19b43828131025e) (w 0xb9c55280570d4e 0x15607a81af177e 0x147400d814f009d 0x1c1409881971212))) (q (q (w 0x3d40d7866d0cb2 0x13942e28a968037 0x142c1d3829b029e 0x38433286670d32) (w 0xf7c00e80bd08be 0xaf40d78131025e 0xf6414b80c2809f 0x14740a7802109ca)) (q (w 0x19cc38481971212 0xaf402786690cde 0x1a9c4ec861905d2 0x3d402a801b0e8a) (w 0x1e4200dc49f035e 0x5a027c7710372 0x29ac29d4017858a 0x2ee1fc805e80ab)))) (q (q (q (w 0x29ac16140bd99d2 0x2f4c62585ba81c3 0x2fda07fc0a311de 0x55e048825d04f6) (w 0x1dcc2d189b1009d 0x23bc5e9827d0b76 0x35ac0dc80a304ba 0x145c0dd80ff02ae)) (q (w 0x9ec583404f8256 0x7c436e805481ff 0x33aa0abc27b012a 0x168c3da8a6b0b2e) (w 0x9ec07f81571562 0x13c58d8b6f0622 0x13e0d7812b0a2e 0x1e4c2d189b10f21))) (q (q (w 0x16ec0878c8904fa 0x2f4c05188ef034e 0x91c16640ff809e 0x145c5b78b9113ba) (w 0x24cc6858d768257 0x145c5b781b313ba 0x3fc5b780dd01fe 0xdac6bb40dd8a2e)) (q (w 0x23bc2dd40ff86de 0x31d20abcbd311f6 0x55c5d641b991f6 0x13c28b80dd0586) (w 0x13c0ab82c2848f 0x35e461f42978a2e 0xa2c3da429b92fa 0x91c14b829a8517))))) (q (q (q (q (w 0xaf60468d428537 0xb0e40481b50f41 0xb163dd81b51071 0x30fa099c8ef0265) (w 0x2cc587807180e2 0x145c5d682bd1ba6 0x34c5ea818a859b 0x11a426e810b12ce)) (q (w 0x3a41d581451bce 0x145c63c8bac828b 0xaf20c5c2791ba6 0x8640c5808d028a) (w 0x374c0258c3303b2 0x324428b8bad04f2 0x45c03880ae811b 0x12a4086813d057a))) (q (q (w 0x12c61980e9011a 0x145c5d682791ba6 0xb3400a860280e3 0x374c0258c3300e2) (w 0x12e28b8279175a 0x3822038c9bf0391 0x24fc4cc408d8c0e 0x14144a840af8672)) (q (w 0x62e00a8070828b 0x2a920e4c5470b91 0xcea15ec30101ea 0xaf2166c905142a) (w 0x24340e743ab852a 0x34c419d43d9947a 0x117635386b5120a 0xb5e10f82d7183d)))) (q (q (q (w 0x95c17981e505c9 0xcec1a4821f0716 0xa5435386b5147a 0x35b42aa878085cb) (w 0x2c44410438b903e 0x165222fc4e109ce 0x2022234c3750a02 0x389a24fc82902a2)) (q (w 0x11ba25ac117008a 0x30b456a446f8886 0x11b41084547834e 0x1f6c28b804f16de) (w 0x29d2108c51716de 0x3792197c311065e 0x1e640a8829509ce 0xd241ae83730f02))) (q (q (w 0x1dec3cb80f1071e 0xc4402380990f16 0x8441978d2b050e 0x26628b8b6f009e) (w 0x2645b7827b01c1 0x5a04cc04f0a2e 0x6942a38bd3013e 0x5e02780991826)) (q (w 0x1742027c0e50f19 0x28243eb40999826 0x5c6098bd3026a 0x12942f380c8813f) (w 0x3864df81268193 0x14e414488e7105d 0x37bc25584ad0c1a 0x27a0d2c5250a46))))))) (q (q (q (q (q (q (w 0x37fc42b409f81c2 0x317c19640e188e2 0x5407080710c1e 0xb44093800b0022) (w 0x3861888c111ab2 0x8463d381ab0ecd 0x36a40a88cb90ed5 0x95c12e821f00fa)) (q (w 0x8341ae87610692 0x3fe07f82750722 0x5c0278211024d 0x217a070c09f01c2) (w 0x8462d18883012a 0x14ac1ee86b10add 0x185430b82110a86 0x1a84396873d0b92))) (q (q (w 0x176414a8d250d46 0x38a4180888b01e2 0x7640fe8d8b1112 0x9ec7068813009e) (w 0x316c59a8b328423 0x181c44142878622 0xa1c168c8850b46 0x1eb413d80f50422)) (q (w 0xc4402380e116de 0x5e04f8017009e 0x246c1c7404f9b82 0x27e1bd881109ce) (w 0x14ec2d6828d1a31 0x3772070c7db06e6 0x2400980e1164e 0x14bc3ed893d0242)))) (q (q (q (w 0x38600b860713ba 0x32a2090c9dd002d 0x8461b78323175e 0x12625981170091) (w 0x34f2108c211071d 0xe42095c2830256 0x38402780170422 0xa2409542118242)) (q (w 0x2400781668257 0x4840958210801f 0x13c168804f01c2 0x2492027c0e101ba) (w 0x5e00b804f0146 0x13e2678b1713ed 0xee400483c71395 0x26005807700ea))) (q (q (w 0x17f4109860b0651 0x11425a8143016e 0x5c1d88117002e 0x303c00b83e9181e) (w 0x303c00b83e880eb 0x17ac0c28048816f 0x22024c00b0a4e 0x12d40a1813d01d2)) (q (w 0x45c0248bad008a 0x303c00b8075016e 0x12627988828013 0x2c203ac2c31025) (w 0x112403b8045011e 0x12bc00b8bad0016 0x2c6a004cc0f0012 0x2c00b8009024e))))) (q (q (q (q (w 0x1cf43094009981e 0x23e162888a80ef 0x5c089818f1789 0x24c0d380991b0a) (w 0x2cc10a80508133 0x304c0d040518162 0x44c53c80170012 0x26604c80171ad6)) (q (w 0x12bc0ad80730191 0x1cc56187c680e7 0x304c29384af00d6 0x17a400480170a1a) (w 0xe7c0388b2480d7 0x24609806b0022 0x1044028406b8132 0xe7c00484ab096e))) (q (q (w 0x37040498ad30a4a 0x2eb2028c06b0132 0x1ae00b82e11b82 0x15f2039c60b0cf5) (w 0x9fc04a85bf1966 0x12403585a301e6 0x24e00b80510a4a 0x1345ae810d047d)) (q (w 0x5c2928093075a 0x26028806b0012 0x12cc2548be70771 0x24257806b015a) (w 0x49a004c051002e 0x5c0048b1b0726 0x341c41b400980a2 0x181c2fe8008802f)))) (q (q (q (w 0x158c0d88dea8013 0x361453785ba809b 0x4740d340519826 0x29c1d3406b8146) (w 0xc3c32786ad06a6 0x24c15f82c08127 0x1474100848d091e 0x1bfc69282eb1272)) (q (w 0x19dc339874f126a 0x1c9a049c2950cea 0x26628c84210776 0x30c41e980230189) (w 0x30f402b81050e4e 0x22fc35386e90e72 0xf4c23c40a7852a 0x2c627786250afe))) (q (q (w 0x1a845c2802105d5 0x1a2a059c1050ce6 0x7410481a30a96 0x5bc49c861907b6) (w 0x1aa437f873d0262 0x109437586e30cde 0xb9a05bc30101f2 0xeec21240c98d52)) (q (w 0x23cc69b89d281c3 0x89c2a783f0821b 0x45e26a87108227 0x1e8a090cba510f5) (w 0x2eaa095c82b0dbe 0x1f0400d413d869e 0x132c0a885330742 0x10e437385d3076a)))))) (q (q (q (q (q (w 0x89420380a68287 0x1fdc4088d250d4e 0x29e0a187d110e2 0x21b20a1c6891749) (w 0x6c3d0415b9262 0x59e3f687c1102a 0x1c5c2d785490add 0x10cc27284d50b9a)) (q (w 0xf4c23b851d10da 0x1ca4463895d0dfe 0x23040a886770ce6 0x1fec3fb87ed0f3e) (w 0x1ffa0c2c3010616 0x5a433b87290f3a 0x1fb43cf88c102a2 0x2be20d0c1850fee))) (q (q (w 0x54433b830d118e 0x154c4fc42119182 0x1ecc05b82138a92 0x59c10887af1962) (w 0x2de01281a1030a 0xba428e801d0685 0x19bc35486ff0262 0x2aa437586e3029a)) (q (w 0xf6c1cc401d989e 0x21b457c8a59058e 0x1cf409781310a3a 0x1bac371866f0dfe) (w 0x1152097c0f9189e 0x19bc029416785ba 0x92c00e86eb0cfa 0x761808c4f1552)))) (q (q (q (w 0x1d1c5d28a6510f9 0x2ab440840538dd6 0x6865fc87a0830b 0x2ea20c2c1851c69) (w 0x10e42ec853f15ea 0x1bfc3ab86e309ce 0xfec23b422590da 0x8fe463893512ba)) (q (w 0x92e40889651041 0x204a139c27303ad 0x9bc0eb42838496 0x233443741d78622) (w 0x8161be8204850f 0x22dc15d42899a4a 0x89427088ca8583 0x12443fb87bd0a7e))) (q (q (w 0x257411f81208587 0xa064ae82810243 0x54444c81a31455 0x124424781050872) (w 0xb1631f89710b36 0x21f2161c2c31009 0x20a435f8e070caa 0x4146cc828110f6)) (q (w 0xb041d242c78c7e 0x196c1448b548583 0x314a144c6c30d52 0x4146fd42d19622) (w 0x30941a787c485bb 0xc2e24885d9044a 0xc3e24888a51b89 0x1ee46f580ed0f69))))) (q (q (q (q (w 0x10b404143238f46 0x8e611c86748107 0x2082194c1051b31 0xcb643e880711e6) (w 0x27f2197c52d0da9 0x22d21a1c34f07b2 0x381c0d0437d8bb2 0x4c00741a18f4e)) (q (w 0xe4e2488224801f 0xc321d0c27312d5 0x23ca186c10505fa 0xa406243a78906) (w 0x11e461882e907a6 0x119c277814d0d42 0x381c53e82a70d76 0x375a062c2fd069e))) (q (q (w 0xdd464942e9836a 0x10b42b14315862a 0xec65a78938875b 0x2262062c4910189) (w 0x3c470443b595f2 0x22cc1a78a3c878f 0x1e2a1edc837100a 0x21040d683e98b1e)) (q (w 0xd3c1ec43fb9052 0x10ce08283c68823 0x1e2c63583091755 0xfec5e1444990f6) (w 0x28d420d43fb832a 0x380433b83ef12ba 0x326a241c43911fa 0x1afc0908dc70b1e)))) (q (q (q (w 0x207c3f68655020a 0x1bea090ce091012 0x25c4161853f16be 0xfc40e182950ff2) (w 0x15d4343870b0a56 0x181c21c85a70a82 0x13741f6851e8387 0x4840e184c31482)) (q (w 0x164c30388e31c12 0xbf422b41c38c12 0xb0e4b88491052a 0xb0c1f6ccc90905) (w 0x115e21c8151032a 0x14fa241c4910651 0x1f044098dc709ce 0x34fc55644a59c12))) (q (q (w 0x12942c78781031a 0x15040ca86071c12 0x2024410881f101a 0x1f41bc44a58386) (w 0x196447e88f306f3 0x54440283db0d6a 0xa5417e87388953 0x54422b8343100e)) (q (w 0x1fbc08688388687 0x181c086ce090686 0x70c30484a50952 0x204c6e3886c8387) (w 0x12962dc87808687 0x22fc66382070c99 0x1aa44638357070a 0x29f40a585dd0d86)))))))) (q (q (q (q (q (q (q (w 0xa9468d87090e06 0x204c6e3834309ce 0x207c3e088151c12 0x222c1868806840f) (w 0xa96459889d0252 0x1e62186c1051355 0xcb433985b90b1e 0x70c0b4432d9166)) (q (w 0x2d5446486128387 0x16f42db82610ace 0x26cc30944ab8bb2 0x1d4c36188c716aa) (w 0x12ac2c6862f0eaa 0xfa2255c5d9069e 0xb1c704859b092e 0x21ec40888410c0e))) (q (q (w 0x5a40e186090fee 0xcc5888d3c8387 0x26fc63185ed18da 0x70c0da819507d6) (w 0xa1c1a7837c858f 0x65403a8ddf011e 0x23e0da80090056 0x5c3c084e10c45)) (q (w 0xb1c047858f0a46 0xfec004802b035a 0x18240238195137e 0xa8414c40178386) (w 0x5c24f8809106e 0x11c08283fb0872 0x70c004802b0c12 0x181c6e3401782d2)))) (q (q (q (w 0x1a1c1338680811f 0x25403e877302f6 0xf641c1834d0696 0x224417788ab1c0a) (w 0x1504400881b0fba 0x3b20e1c609002e 0xa66047881f053a 0x19f447e86911181)) (q (w 0xa5432585e30e66 0x1ce41bc817a858f 0xd341a582c705f2 0x5442a0826b027e) (w 0x16c416242c7852a 0x382421c832907e2 0xb1640282951112 0xb1c3bb8095132e))) (q (q (w 0x1f9440284a90c52 0x70c14c85411132 0xeb433d42c78c12 0xde60ef808c85df) (w 0x2f2a1bec75f0eda 0x23044cb8e09020a 0x5ec35d807d0ce6 0xbbc1be826b070a)) (q (w 0x9a2177c29902a2 0x38244b8837d8872 0xe0e0a882fd132e 0x265c70482c301d9) (w 0xb1c17780950706 0x6540e1829902a2 0xde43fb42998c12 0xa6443d887710de))))) (q (q (q (q (w 0x2a9214cc609002e 0xa541f289d50452 0x207c40284a902a2 0x125419742c390ae) (w 0x53c0a5847b0052 0x2b140828d491862 0x1b8c3038e090872 0xe1435d86730d42)) (q (w 0xb1e3e0854104d6 0x10e408284c51765 0x265c1f783bb1c12 0x1d8404a88c30842) (w 0xb0c3f6829d058e 0x70e30482990386 0xb0e16182fd13f9 0x181c7048cc113f9))) (q (q (w 0x18240e181510586 0x217469241c38532 0xe1435d86070d42 0x9ae3fb887704d6) (w 0x255443e894f0f15 0x382442e83bb1462 0x1dac04a89970842 0x21ec3fb82fd04d6)) (q (w 0x182414c81c31022 0x21041f441c3802e 0x25468a842284d7 0x134c35383ef0dd2) (w 0x19ec08282a11a4a 0xa1c21c8609008e 0x1d46ef8bc3175a 0x240da802b032a)))) (q (q (q (w 0x163c3c040758386 0xab2161c80d0533 0x1d9c1f28d251392 0x2401582e1009a) (w 0x492026c047052a 0x9a4210848b0786 0x5440268095137e 0x182402381050586)) (q (w 0x6c401581950872 0x1d40e18009035a 0x70c0d6807504d6 0x19d43088474809b) (w 0x382419488f30e72 0xb43f782950c0e 0xb6404849f1052 0x1d6026801715fd))) (q (q (w 0x1c4a0d8c8c31759 0x1aa429588bf1aa2 0x22d4399835307e2 0xf9441c85d913a6) (w 0xfbc0d888c305c2 0x11c14a82a11b5e 0x24015843900ea 0x202441b8833005a)) (q (w 0x1f144168829093e 0x15040ca804d104a 0x60200bc169002e 0x105c312402d8142) (w 0x1d627f80bc809b 0x5c1fc8b7d10ae 0x2b3433b8b0c8303 0x2e047048105047e)))))) (q (q (q (q (q (w 0x6c61fc808f0fda 0x1ce20e1c47f0179 0x16d414a82fd028e 0x201a135c34f100e) (w 0x9ac248892114fa 0xa8627080bc84d7 0x2e040e18e0904d6 0x2df430481b1137e)) (q (w 0x6060c0801707f2 0x382444581051461 0x1fe433d8b810386 0x2df40c08813108a) (w 0x606304801707f2 0x5a20d8c105047d 0x164c21441818302 0x51c4728aa8847f))) (q (q (w 0x38242488105159a 0x20dc30487ef1702 0x5c1fc81811056 0x9ae5be84f48303) (w 0xab60f083f9017a 0x34f20c0c0170302 0xb0e5888a870aea 0x1d61fc8b7d00e9)) (q (w 0x10ac08e804500f1 0x2df427f88e100be 0x2c6c004801707f2 0x6540c08bad015a) (w 0x5e00b8cb902d2 0x1f4022c0991271 0x4140d88c3d0e06 0x124409e8807052a)))) (q (q (q (w 0x26606382f080f3 0x2b611f83af1a21 0x17bc21c845f094d 0x2840f78e091b8e) (w 0xfbc64680d90c16 0xf8448b83f91022 0x1332063c813103e 0x117c31b80e70062)) (q (w 0x9443c085ef1aa6 0x2e5c00d827904fe 0x48432a86bb1276 0x204c06387ed053a) (w 0x204440a87c1103e 0xfbc5678c8d1426 0x2d4c2c988e309ba 0x5c1f0891707f2))) (q (q (w 0x98412784ba8037 0x3bc19d85bd0522 0x1bdc1db86c30cb6 0x87c0a88e310872) (w 0x2e8c23485ee8063 0x21bc06c80a103de 0x182c704803110f6 0x164c4718c8d1426)) (q (w 0xf8448b83f907de 0x31e2c980ac8063 0x284c06387cf0a01 0x31e1f0859311c6) (w 0x1fdc06384571c11 0xf8448b83f9100a 0x138405640318062 0xcec35a86f515ae))))) (q (q (q (q (w 0xfbc509821f02a2 0xa541f089170b26 0x7a42288b60815b 0xcec19a82b703ce) (w 0x1a8435785ef120a 0x2e5c35d827904a2 0x21c443d88750caa 0xc414a80ad0fa2)) (q (w 0x245c10f83f90036 0x5c1f08a13191a 0x1964130845c8037 0x195a018c8fd02f6) (w 0x1abc482833b03ce 0x26ec06c40c78d42 0x6c00b896a823b 0x192416780988243))) (q (q (w 0x366454b80ef09c2 0x28470484910872 0x3640fb860b000e 0xbf4018409982a2) (w 0x60614a803182a2 0x98433882d704b5 0x1f406386bb070a 0xd2c44888a10302)) (q (w 0x54417e83d9069a 0xb320c0c29516f2 0x23c20d8c6a10d5e 0xc403e81b10d76) (w 0x19c14a82fd0302 0x2de40a88c670132 0x4846d98d9d07c2 0x662090c01b002e)))) (q (q (q (w 0xb450741819ae6 0xf0423f402d819e 0x2dec6ee805f0886 0x3b40ef88bd1c12) (w 0x19c17e802d0b46 0xfdc6d9814502ea 0x36741fc833d07c2 0x6e00d80170242)) (q (w 0x18ba067cac51c11 0x17602e85c3046e 0x2bc090c60b1c11 0x2d54130825b043e) (w 0x333416941ef869e 0x1af4357893b0e9e 0x2a7211bc34f0d76 0x128c02d83d70802))) (q (q (w 0x1c143a68ad710da 0xf6c35a86af0dea 0x334c03e823703de 0xd3c43d842f02a2) (w 0x332a0f7c81f1166 0x9543aa82f10cb6 0x934270841f0c66 0x9846c1807100be)) (q (w 0xd3c5a18b5505e6 0x8fe10f83f9067a 0x1d3c19c8b630c65 0x93635d86bd0d5e) (w 0x136c5bd8147019d 0x1d3431984e100be 0x81435a86af0cb2 0x2d0c5aa823f100a))))))) (q (q (q (q (q (q (w 0x162c2c6821f049a 0xd3c0f783f90b0a 0xf8444c881f1166 0x371c11240cf802e) (w 0x18aa0f7c7c11c12 0x316424e84990b4e 0x109c136420589ce 0x231c30a856b0b9e)) (q (w 0x12642d382050ea6 0x18aa102c4e718b2 0x8141c286bd0e9e 0xd541ab8499093a) (w 0x182c14e89c318b2 0x20542d384e703de 0x81640c85d90f82 0xcf42378b7b0f85))) (q (q (w 0x119c6e18476849f 0x38246e381050112 0x5d4127829d0fda 0x20842ec82051022) (w 0x22600d80cf002e 0x284704812906f9 0x325443e80d90c16 0xc43388904849f)) (q (w 0x87c28386b3126a 0x195a018c2950b16 0x23f4482850703fe 0xa5433e86a90cb6) (w 0x7fe1ec834d0696 0x1bdc56b83ef0061 0x31c35d403183fe 0x31e17e817b070a)))) (q (q (q (w 0x1de404a8bfb1c15 0x13540e881fd04ce 0x138c2e78619093a 0x7fc018874709ca) (w 0xd2c1a680c704c2 0x201c14a82fd07b2 0x22743f4824f021a 0xf8443e88a7192a)) (q (w 0x22400d80cf002e 0x39c1658ada8063 0x26a40f982f109ee 0x138408a81f7055e) (w 0x4f4490844905e6 0x182c70484910616 0x364002800717fe 0xc1c0e04005869e))) (q (q (w 0x1fec02c823117be 0x104457482371386 0x5442738cd3126e 0x76a063c34f0bb2) (w 0x381c04586bb0a96 0x176443a87f705fa 0xc400280c7069e 0x6c0678017032a)) (q (w 0x11bc03840058112 0xbf403c8e0916f6 0x28bc7044031867a 0x136c27085b50762) (w 0x1d5432d8339028e 0x201c67f834f0c5e 0x16340ba821f0062 0x141fc85850b16))))) (q (q (q (q (w 0x5c1f080cf0112 0x98410140058036 0x1d5410f812d0cfa 0xd3c2ec86b715d2) (w 0x24ec719858a8063 0x2d545f186bb043e 0x1f412a833680e3 0x171a03cc58b0846)) (q (w 0x196c397874d00ba 0x17637b86f31276 0x17471883ef00f1 0x1f5c08580e30a8a) (w 0x10e403882611b06 0x1e340398e0917b2 0xbcc1828309060e 0x176443f87d507c2))) (q (q (w 0x1fe401884eb069e 0x5c43782870822 0x1440988891116 0x188202ec01b0b4e) (w 0x18bc30a8df90ad2 0x1afc357874f118e 0x1745a186bb0d7a 0xa1c01884eb09d2)) (q (w 0x22242ec85a710de 0x204c00d888b069e 0x17600b80051106 0x9345a1823f0cf5) (w 0x16142c5858d043e 0x222c1a7805d07f2 0x5c1f080051026 0x30945bc40058036)))) (q (q (q (w 0x182c0638b7880bb 0xd3c02e84911c12 0x17600b8db30bb2 0x3764674833d1bb9) (w 0xf844b58cdd00ba 0x3674002801b002e 0x37f2002c017000a 0x215c261801b89ba)) (q (w 0x5c6d988b3000a 0x1ce2c7879080bb 0x164c26188e30035 0x118460b401b800a) (w 0x182c7048e3509f6 0x1e642d858f07c2 0x201a044c2291a49 0x19cc350808900f2))) (q (q (w 0x216c2c78821032a 0x1604305803480f3 0x16fc2de8a2f0af6 0x38242458261024a) (w 0x1aec2dc8e0f070a 0x163c3cc830900f2 0x50201ac85b0b4e 0x6c01a407989ae)) (q (w 0x6e002805d002e 0x37f201ac84b00e5 0x293a044c84b0972 0x5fc400408b8c6a) (w 0x37742c786510f26 0x2a7c04588bb0082 0x19a063c9a107c2 0x174c1d58e090c16)))))) (q (q (q (q (q (w 0x1e42067c96b02a2 0x33c06385a30112 0xf8454f808b16f2 0x5c00d8cdd1342) (w 0x37ba00dc05d000a 0x1c4686405d84c2 0x13ec05d407182a2 0x21ec02e80708113)) (q (w 0x201432888570112 0x6c1f0879701b6 0x163c00b8005103e 0x382202ec00510ae) (w 0x18b452c84e10bbe 0x1af435f874f118e 0x382469f818480e3 0x18b427085df017a))) (q (q (w 0x1d1c39f867d0e9e 0x9842df85670c2a 0xd6c2c68071070a 0x1764314818d0f02) (w 0x1c8c10e855680e3 0x162c12884f50b7e 0xfe450780bd14f6 0x2ee21c81208113)) (q (w 0x654406858f00e1 0x1c600d805d000a 0x147c0a884e10061 0x12ac044848b0f16) (w 0xf8417983090f0e 0x1a4c09e40318b4e 0xc61a785d90062 0x163a044cabd0955)))) (q (q (q (w 0x1c401880c7937e 0x6c002801700ba 0x1042d180728063 0x19c3288bd91bba) (w 0x26846d982fd0612 0x1be40a884f08083 0xf7431084651bf2 0x1abc46386150b52)) (q (w 0x1aec35f85350816 0x2d0c4e1888d08b2 0x25ac1a78041027a 0x6c0188db30bb2) (w 0x1600b80050a2e 0x1fbc04c8dfd1055 0xfe426e8829015a 0xf8448b8a9f1abe))) (q (q (w 0x20dc4048825002e 0x146eb80051072 0x13b42e7401b802e 0xeec25f8e088063) (w 0x28fc20d8a2f0fde 0x10c403e80a10b6a 0x127c7018a0f07f2 0x1060028017028e)) (q (w 0x18b408080591605 0x65c0cc833b1522 0x19f432d86f50e9a 0x139c39987310eae) (w 0x18417f81c080b3 0xcec548861500bb 0x19dc4a08991118e 0x87c5fa40718cea))))) (q (q (q (q (w 0x122432d83cb0676 0xe5c316848b0eaa 0x174548407389ce 0x196c49d8c1f0676) (w 0xd4438486ff0d52 0x139c14a8de506a6 0x10241eb862080bb 0x1f4039805d0a3a)) (q (w 0x1c40cb819901de 0x1642e485510a86 0xd4c218843b086e 0xa546f2804f06a2) (w 0xc2c704860b0fde 0x202441687c509ce 0x13e41885a30bb2 0x1384357874d0c59))) (q (q (w 0x1fbc14a8c190676 0x161410f858d02ea 0x13c41483f90b16 0x176440483e10082) (w 0x5c00288370036 0x13e65c849e8083 0x176439680bb0b8d 0x2a642694059906e)) (q (w 0x1f420f83ef0176 0x176402c86750332 0x20ac02788370036 0x188202cc0050082) (w 0x18b456b8043080a 0x1e0c27083d10936 0x122c2c7851f024a 0x26443a788c70c26)))) (q (q (q (w 0x209433a86771282 0x2c543c140438bb2 0x134c379858f118e 0x1f420f83ef0176) (w 0x150c02181970332 0x1764404882500b2 0x20c42d188370036 0x5c020882b009e)) (q (w 0x31c3c1401b800a 0x6c3f783ab0087 0x20ac02788371012 0x20a200dc0050082) (w 0x104415801b1972 0x79c4824005800a 0x3645d18d108037 0x244c1f18d108083))) (q (q (w 0xa8449c404f8b26 0x1761f9808a80b3 0xb9a038c58f0949 0x192a039cc730572) (w 0x40407d80c30036 0x6e0a7814b00e6 0xc545cb82790cc1 0x5c4b5800518c6)) (q (w 0x2f7c1ab801a80e7 0x6e36086a70702 0x1e04045c0e10841 0xd0c5c280c700fa) (w 0x1ba438280f11c12 0x2054408801b0cb2 0x206417687ed0f82 0x2843e1401b903e))))))))) (q (q (q (q (q (q (q (q (w 0xcf47018a0f06fe 0x1c200dc1470036 0x38241038ac50ce6 0x6c3f6880d01e2) (w 0x207c4b582ed053a 0x5c00280731042 0x2b1446b805880e3 0x204a04cc0f11c12)) (q (w 0x1c440880991972 0xbb43f6829d0036 0x5c40f80731042 0x167c670401b800a) (w 0xa7c0e14071862a 0x36cc6af807080e7 0x167c67c40719166 0xc542cf8cf08133))) (q (q (w 0x2ee00280f0815b 0xc545cb82791ac5 0x352c32a40c382a2 0x30c05687df0ff2) (w 0x1400d82ed0b26 0x2b605d8e0918c6 0x37f448983e70ba9 0x30e2c988e3083a)) (q (w 0x2b60028017015a 0x382418781df02cd 0x1c40ca8d9d01e2 0x54400b8067000a) (w 0x231c10d40cf8036 0x2b1415386770692 0x143c0788e09020a 0x19c0a882fd019e)))) (q (q (q (w 0x1c417680ad16f2 0x2b600b80050036 0x325407882a51c11 0xf1a067c2ed10fa) (w 0x22b417680cf065a 0x2b4453885b0b46 0x1ca056c017000a 0x514039c3f90b26)) (q (w 0xbb403340cf815a 0x1746ce802d03be 0x51406780f11c12 0x14056801700e2) (w 0x30642d80c080bb 0xbf40e783331589 0x19f435482ed100e 0x33e02c87090d86))) (q (q (w 0x38240678cb91115 0x1c4056805d0182 0x17600d8005002e 0x8c420087190c65) (w 0x1d3c17c82f5025a 0x19d44d583950ea2 0xbb440288f3020a 0xa140a880bb1c12)) (q (w 0x18a400287e510f6 0x169c00d805d069e 0x364050811c80e3 0xec44cd8a94815b) (w 0x1fdc3de84e71306 0xd3c18382fd060a 0x217406240c18922 0x56c3e888710fee))))) (q (q (q (q (w 0xc32060c4910182 0x30443787f90cf6 0x174002807105da 0x2ec70485a70036) (w 0x18ec063879680e3 0xd3c43d880502a2 0x31606389d48183 0x3144d580c70bc9)) (q (w 0x1b8c04540c5832a 0x31c35d807d0f16 0x3143fb8e070626 0xbb406080f11c12) (w 0x6c02e834f000a 0x10cc4d5407180e2 0x36cc176806705fa 0x1400b807116f2))) (q (q (w 0x1c82038c05d0036 0x380c507837f0142 0x51c566408b867a 0x2142db40c1832e) (w 0x3c45fe84e10b7e 0xfe4674841b017a 0x1c402e801b002e 0x35cc1894085800a)) (q (w 0xbb403380f11c12 0xd3c03880851b66 0x1400b801b00ba 0x24e41cc86128037) (w 0x1bfc17b83d30a92 0x19cc1088aa9118e 0x23cc24881050cee 0xbb43f780bb1c12)))) (q (q (q (w 0x20dc404882d000a 0x127c41480171062 0x30c415405d8036 0x5c002883900ba) (w 0xe9c704405d8036 0x139c17687ef01e2 0x10a038c8291012 0x10e20d83bb084a)) (q (w 0x135c55484450f05 0x1344270851f0916 0x24d44ae804307de 0x23cc33a86771322) (w 0x3c41768e090fde 0x174038882b055e 0x20c441b8809104a 0x6c24f8829002e))) (q (q (w 0x6c00b8dd7000a 0x140018a0e8087 0x442001c0430036 0x25405a8b0f0e02) (w 0x2c6c5d68d9d04fe 0x6d40048017032a 0x6b401a40058006 0xb8434a87928037)) (q (w 0x168c4df858f137e 0x5c0ca80050036 0x20aa002c003035a 0x34cc6f780b5078a) (w 0x375c1f5809504fe 0xc0028825106e 0x20a001c195002e 0x14ea002c0570292)))))) (q (q (q (q (q (w 0x342c4b6827b133e 0xd646b80c08037 0x1b5c1e88431004d 0x51c2b285b51c06) (w 0x1b8c0cd81990206 0x16438486ff0cfa 0x1ef4704854107f2 0x145c1888971100a)) (q (w 0x135437040279ae6 0x10d41e98029080e 0x2a9c1da84790a3a 0x2a9c6e1851c8087) (w 0x10b42d2863c80af 0x17400d877680bb 0x17c27080931166 0x327c24684931736))) (q (q (w 0xfe402c889900ae 0x24d437f82dd037e 0xdec5c286770ce6 0x382408285170a82) (w 0x29da013cd73004e 0x10c460e40578622 0x137a02ec105154e 0x172421885290606)) (q (w 0x172038c3f90b96 0xcf444487d70c22 0x9aa02ec295187a 0x17c038805d03c2) (w 0x19d44a0872d1736 0x35cc1fc8295170a 0x5a4704802700ae 0x1642488034804f)))) (q (q (q (w 0x18d4290403587f2 0xd4409844104d6 0x1fb4082880d07f2 0x207c0b48e090622) (w 0x10a013cb81004e 0x257437f82dd0402 0x19dc33988c7126a 0xa540828b850d4a)) (q (w 0x8c68782ea8087 0xd8c64f40218042 0xdcc18c838c8047 0x8942f2880706e2) (w 0x20144b887f71b32 0x145c0ca83110f7a 0x21dc24188aa80bb 0x2040028ac48107))) (q (q (w 0xca403e80210fa2 0x1614a81050086 0x142cd84910589 0xc44704805d0106) (w 0x9c2a086070a2e 0x246c6ac85f4800b 0x207c28b837b03de 0x337c41040219022)) (q (w 0x206c30380208087 0x160b48027000a 0x1fdc61c843907d9 0x145c18887ed12e2) (w 0xc0405340219c12 0x54424883630f16 0xc4413e822f1aca 0x1401081050a2e))))) (q (q (q (q (w 0x198202ece09004e 0x318c2708d1d1622 0x2044047824b0dce 0x3824010810500ba) (w 0x160028517004e 0x1e2c43e85d905b5 0x181c002402190f6 0xfbc5ca400582d2)) (q (w 0x3494354805280bb 0x163c3c584970602 0x21bc4f98841020a 0x116408b405390f6) (w 0xf54298852b0806 0x89c1f883b716d6 0x14c0a884390652 0x234041c295020a))) (q (q (w 0x9c00280570a82 0x60c4f98820810b 0x382421c858f0f02 0x207c40888130c0e) (w 0x1402b8085101a 0x162fd8169004e 0x1fe43fb8bb1100d 0x15e31a8524804f)) (q (w 0x3a042c0090882 0x9d413d826f0156 0x141402f408d8722 0x241fc844d1736) (w 0x24c1d180748127 0x7840424093800a 0x71c6cb8e24814f 0x25436e825d03e2)))) (q (q (q (w 0x21bc06e838904f6 0x3c13d853a8157 0x3e49989dd1a16 0x328c45f89591749) (w 0x2ac046800f05e6 0x240158105032a 0x2ae1888047052a 0xc5c06e801b0085)) (q (w 0x2044047881b1026 0x140ca80ab103e 0xe1c29d401b8126 0xc9418f8d8d056a) (w 0xdec00d808d064e 0xc7200dc005032a 0x163c2844043812a 0x2ae0ca8841011f))) (q (q (w 0x163c4ee8d0b03c5 0x8cc0e040bb9266 0x38c402d8201057e 0x6746928a3d0676) (w 0x19f4354865b1322 0x2e7c37586e50a62 0x414245823d174a 0x11c14a80090056)) (q (w 0xc4402dc52502a2 0x1d840d582988183 0x30405540c3901a 0x6c02180c30126) (w 0x21042c4401b800a 0x146c5d2409382a2 0xb9417986e9138e 0x11c004802b011a))))))) (q (q (q (q (q (q (w 0xdbc29d40ab8622 0x250419a821f1a3e 0xbcc1a48d250d46 0x9f4046838f14d6) (w 0x11c0828195052a 0x14004802b0622 0x17ec6e340c18036 0x2da42ec8076818b)) (q (w 0x159c408881f1042 0x1d45448b97013e 0x1d8414680c5165a 0x30440688130366) (w 0x6c00280090056 0x23c0a8813680eb 0x148c245828d09c2 0x4140ca85251bde))) (q (q (w 0xc4402380090056 0x144df80a700ef 0x37ba047c0750036 0x27e40680c3051a) (w 0x1400d8075011e 0x1b6c5fa400582d2 0x342c6a3401b8846 0x34aa03ac9dd1266)) (q (w 0xc9c192831f056a 0x2360ca808d06f6 0x1c3423780d51c11 0x283c70180a10862) (w 0xc443ff88d5067a 0x2de2047c147000a 0x54404785a3005a 0x19640c0402d800a)))) (q (q (q (w 0x162c10f833b0d6a 0x23e1fc83e1052a 0x3c470481050069 0x19c04781a91b66) (w 0x1e42053c311000a 0x36cc1d585a300ea 0x1d618880670bfa 0x87c2738b0515d1)) (q (w 0x58c2d088ad08a6 0x2de455583ab0f26 0xeac3c9816307c2 0xc4403385fd1b66) (w 0x1d66ce807503ae 0x14c420188df0d8d 0xfc41db8b6b1282 0x10e433a848d091e))) (q (q (w 0x38240828ac50652 0xc44033829500ea 0xb46ce80a716f2 0x152446d4075800a) (w 0xf4c04a88c70b9a 0x19dc27284e309ce 0x2b141d38aa90102 0x3c4704830f020a)) (q (w 0x2de403a81a91b66 0xb46ce8067014e 0x372016c0050622 0x146ce802d17b6) (w 0x20613d80aa80eb 0x6a46d983c50169 0x2540a8825d0102 0x65406e8b7904f6))))) (q (q (q (q (w 0x240158105000a 0x1d4188802d008e 0x359a016c0051b3a 0x25420a407586c6) (w 0x382424080748103 0x1d60a38311020a 0xecc26d8463077d 0x29e24083f91c06)) (q (w 0x9f41888b311492 0x141f08147005a 0x262c2bc8d968157 0xd8c6e580210bee) (w 0x1403a81d704fa 0x8601680ab02a2 0x7203ac0350115 0x166c1b1878b0426))) (q (q (w 0x23543e8887110f6 0x6a40788e0900ea 0x51c0a880210866 0x66200ec005005a) (w 0x8617286590d06 0x74016827d0622 0x106c2c089cc80eb 0x25841dd85bd0b7e)) (q (w 0xd8c7048ca30117 0x6a40788e09020a 0x9f4002801d00ea 0x120200ec311005a) (w 0x17941104075828e 0x51c0ca80751c12 0x30e41b1877f1572 0x1d600e802d0622)))) (q (q (q (w 0xc442408b7b0271 0x2d62388a228157 0x30649085c118b1 0x30455c83630efd) (w 0x201440384e719fe 0x1fdc6e58311016a 0xc4400e802d0156 0xc4430e83b28157)) (q (w 0xc441b185e4816b 0xd2410540c1832a 0x305c2fb821f1316 0x2d406080270766) (w 0x9f41f080ab1c12 0x1400e81d7005a 0x22a055c0750622 0x3c44f789710182))) (q (q (w 0x7403a80ab0352 0xb4002831104fa 0x211413e80a6803b 0xa1c1f08b310622) (w 0xb400e8005028e 0x1fe413e802080eb 0x1d4016801d0622 0x1db403e801e8043)) (q (w 0x38240408a0f1c06 0x6a4078878d1112 0xa1c188827d06c6 0x8400e802d028e) (w 0x1e342228aa8803f 0x24d444483630046 0xc443fc8ac50cee 0x220c0d480f11c12)))))) (q (q (q (q (q (w 0xb400f8005003a 0x20470b401d8042 0x9f40eb8a6b0a76 0x1400fc311032a) (w 0x25aa00ec01d005a 0x8e00e8021800a 0x7418884330fd9 0x1d61b18780805b)) (q (w 0x371c01a8811016e 0x6a4078881f1c12 0xc440ca8023005a 0x8a016c01d1026) (w 0x7e002802d003e 0xc443f680f500e9 0x207a016c01d0046 0xd242ec898b0bee))) (q (q (w 0x351401ac6330c5a 0x245c50b858d1042 0x1d613e83f90b0a 0xd2045cdcb0045) (w 0x208427385bd0b1a 0x1d3c03a88110116 0x7c1f088130cea 0x741d0802304fa)) (q (w 0x66a00fc311000a 0x9f4016801f0d06 0xc5a00fc0230622 0x204c0ca801f001e) (w 0x3704704400f803a 0x7600781050452 0x16145278ac71595 0x11f41d9401f87f2)))) (q (q (q (w 0xfe40f0801f088e 0x141f0800f0622 0xc4400e8066803f 0x2ec0074023800a) (w 0xd615e8db2805b 0x3c0a88841024d 0x1d42fe803480eb 0xb414a800f01ca)) (q (w 0x1d60108005003e 0x14c0a880350151 0x1400785170106 0xf543634035852a) (w 0x1564201806108b2 0xedc5b582270676 0xca421c89410e5a 0x24c0cb8b790cea))) (q (q (w 0xb403a8e09006a 0x14010800f052a 0xc440338023003e 0xfcc02b401f800a) (w 0x3c400281e10047 0x27f201ac00f003e 0x760078311003a 0x14e2d184c10f25)) (q (w 0x15340f5868f0dad 0x186401483df0412 0x5bc18084250262 0x257402987911b76) (w 0x19dc463866b126a 0x38245bc8db311e6 0xd400e802d00ce 0x1418880f10352))))) (q (q (q (q (w 0x33aa00ec01f0042 0x7e4df83110b12 0x26fc157855b001e 0x2de200ec01d001e) (w 0x14042896b00b6 0xa6188801d001e 0x3c0428077013d 0x368a014c029003a)) (q (w 0x2acc1b58a71081a 0xb6004858f0a4a 0x3fc0d58db90f25 0x11c004802b020a) (w 0x1745b940358622 0x32c01684e100fa 0x29c403d80350c8a 0x41400281950b1e))) (q (q (w 0xc4402380090056 0x6a4292800f0086 0x845bc8bd903ae 0x7400480230052) (w 0x1422010c005001e 0x13840b283ef02f2 0x148c5b9855b051a 0xabc2928def013e)) (q (w 0x140ca80230042 0x240158105001e 0x26fc188801d008e 0x29ac10685ee800b) (w 0x9ec12e86dd1822 0x5bc3c5400f812a 0x121c08785ba803b 0xfe452888ef14d2)))) (q (q (q (w 0x1f5a010c33d0622 0x16442dd40239aea 0x190437e402991de 0x1ed42d187b31362) (w 0x840398005067a 0x124427089d0805b 0x26c43dc8e0900be 0x168c3d985fb0c0e)) (q (w 0xfe400284550f6a 0x1bf423783b2806b 0x9f41c88a170bee 0xcf4002831103ae) (w 0x1d5c038404387f2 0x16438486ff0cb6 0x17ec70487b913b6 0x1e8414a80431702))) (q (q (w 0x10e00287bb006a 0x9f45358ab70a75 0xd40218cb103ae 0x143d680050f76) (w 0x2372010c021005a 0x143d6802d801e 0x13f43bd40359b96 0x314c1a487b91a16)) (q (w 0x29ac1c782f30bee 0x10e0eb827d0722 0x1e6c30383931c11 0x1ee202bc0050f56) (w 0x1eec02180570bf6 0x2a12021c005005a 0xd2410c83b10b1a 0xe3c70487b918a6)))))))) (q (q (q (q (q (w 0x3c40d4839114d6 0x10c65881d704fa 0xd43dd8b47005a 0x8600287ad0042) (w 0x26c403687f50edd 0xa2016c9290266 0xc4401ac0a31576 0x26c45e985ba8087)) (q (w 0x10e021805791de 0x9f469a80a500a9 0x10c01040558146 0x14021879e8043) (w 0x8601080438622 0x112a02dc8fb0e41 0x36006817107fe 0x8202dc59100b5))) (q (q (w 0x152c60f4021937e 0x229c45983010c32 0x231c38486a90f32 0x90c43e405d8e06) (w 0x72430a40618f32 0x1b614a85d9183e 0x1ec1dc836b05c5 0x33445048c890a26)) (q (w 0xa40eb85911222 0x3442038c311001e 0x7a03ac593169a 0x69429283a909ae) (w 0x37b42b884d8803f 0x1794180814280ef 0x181c3bd848b1c12 0x1e8418883e50a4a)))) (q (q (q (w 0x24543d580051962 0x18d2041c0050f72 0x32c429286070882 0x1f347044085800a) (w 0x1eac2c781270ef6 0x1ee404189db010a 0x62a041c0051962 0xaa042c00b0022)) (q (w 0x3c123402b8012 0x22e4ed8c1a801f 0x143d6800f0041 0x2acc1d9831a801f) (w 0xdac00483110c86 0x97c29e84230b06 0x23ec01c8c890076 0x23bc0358029034e))) (q (q (w 0x3c01083110146 0x320423685ee8043 0x8400780a303ae 0x2fc3a386168043) (w 0x8402b800e8073 0x3a010c2ad001f 0x168c3d985fb0106 0x3a01dc0050f6a)) (q (w 0xee01d805700e2 0x130c1b684dd0245 0x318c03a8b9318a6 0x1ae01d800f000a) (w 0x1c601d801f001d 0x1f34710891f0ef5 0x181c3d580250a46 0x3c00283110042))))) (q (q (q (q (w 0x1ee403589db00e2 0x32c400f4021800a 0xec00780050042 0xec02a8070800b) (w 0x3c01d8077000a 0x34a2002c043137e 0x742007c0050006 0x7a40f3834d02a6)) (q (w 0x307c19a833b056e 0x2e5c35086af1916 0x1eac5d686550d76 0x1ebc3cd8073087a) (w 0xa542c987a30f4e 0x1e841f08587043e 0xc6f587b30f72 0x3c2c982df000a))) (q (q (w 0xc546458b96803f 0x14001800f003e 0x87c2c6859c803f 0x861fc858b0b0a) (w 0x2d1c4e181930055 0xee3dd834f0f56 0xa541f089db0042 0x1e8c3d087bb069e)) (q (w 0x1ee416f8deb003e 0x92021c0050006 0x1b0438280f100b2 0x1e846f587b91686) (w 0x15600280030f46 0x1eb402a8bdb1759 0x1ea202ac0050006 0x1e8c1a7864701e2)))) (q (w 0x34cc58781fa80d7 0x2eb4025809504fe 0x2d1c5dd877b00d6 0xd3c3dc87ad00aa) (w 0x1ed43d187a10f76 0x168c02180050006 0xc16f87b3003e 0x1f800a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,39881261899389527615105452986928988191),(1,136352328269855),(2,1581242),(4,1761313),(6,986405976809758835),(7,1117024664419778718),(9,98967590600851),(11,1117019714067316767),(13,1035938977184825486),(14,767588716422459951173956198438),(15,9150621011632018669623),(16,68312389045144562277244978),(17,8264857501484532678752),(18,14362787926),(19,343041848662203887345714254860955479695382),(20,126456052310150),(21,704545),(22,15503638687),(24,20771641865699894035115444214281109538),(25,9335137991967364071457),(26,15436529823),(27,14564114486),(28,3570003706795292972952197595070519),(29,2810198824240287482169650785432432612395638814),(31,123157584338977),(32,614091105974079529077789630561),(34,479141168876062856383724373466844802318358),(35,12214255649),(36,8486511185786645037089),(37,8892195427575795556385),(38,2535548817784198423378719775211526),(39,1139547061341700295),(40,14429708433),(41,846844687477342010843352195127),(43,1892511),(44,12987494182736882229280),(45,74961887138123468850217080),(46,58657297095317311441372486759027793975),(47,120960977551494),(48,6937208072120736654353789046415415),(49,136905372541073),(50,1139543212312420467),(51,131956831862838),(52,9150449855604658192552),(54,62481221061005004897964556338986418231),(57,139104395944130),(58,1139547061341700321),(59,136905372737730),(60,557134680053386916845965181064),(64,132503366402193),(66,1597611),(67,39881261899389527615064919489227513878),(68,4888617853993263303116805355560992),(69,61481906586338495641332317799659790366),(70,9187487461128974622744),(71,569518611002915706970841538586),(76,1139543212111069356),(86,1035946124077113441),(87,284754017687187867269845041178),(88,1010262439826583786834803482646),(89,124824800856404757194203143),(92,326701979066793750471126912718056376582150),(94,1802459),(99,1843353),(100,1950089428668399638),(104,1080944732324888602),(107,134702389682331),(108,1035928528602734689),(109,37783174906860529969782809),(111,103916399624360),(117,65289853400927223210492040),(118,4464621020978478514208),(120,1761394),(121,1080969474289303585),(123,1008889883777048600),(136,1622161),(137,156547004439992124269309886307612053725210),(140,203417369329699),(141,9298127374490807648380),(143,118208171556999),(148,9298276029016866521177),(149,614085966415816501892018495552),(151,164715609056293214608402239853931062886425),(153,15503450250),(154,8265109706363072757856),(158,309521584070535900715809177632),(159,284745856294081232413839851546),(161,284753715345052498620337020950),(169,14942272559708702466054),(171,1302681),(173,309514329630174497402702463008),(175,16980123835),(180,1892466),(182,1035930730847387782),(183,11437526309087280939033),(185,12550619278),(187,8265006123571307733025),(189,19647110820264355939172366),(190,8892398124748231852202),(195,12550856839),(196,284755831075917288663650066470),(199,83569393803297),(201,2535600816705977789725482202652727),(207,873792346625630342),(208,6490762300004344983617753751748638),(209,14315123814493904920648),(212,2039922),(216,1022581393780725258655153668122),(219,711652313672458273),(220,7084265880767926714432),(222,1008913531800780833),(226,14429511695),(229,873796743799586950),(230,124804368777350),(231,11806461178467179749408),(233,136351992594552),(234,873797843311214726),(235,15436619949),(238,102816552427635),(239,36574175444400187866800160),(246,16644530296),(247,337597330710349140059577042347265154826272),(252,8264983605017978347550),(258,185597648335031648404064087007490557686306737542873120),(261,18136064199188913963876374),(265,4464575984432851640345),(267,8855256894083166822423),(273,86870948790302),(274,2535600816706162257166770865717280),(283,6510963002542203947807878729392159),(284,3200501320853966764643850474150350518963355670),(285,98967926169768),(290,138554573078715),(297,15168397489),(300,16174817467),(305,39881261899389527615105454636196429855),(306,1008889889078911009),(308,5239285192883954139162),(312,58035080966592741019230241),(313,132506587676845),(320,69955653855569445169670854628402978838),(321,41875225666774144392830268248814780438),(323,8265123232001669980187),(324,8782592878151301594139630334378006),(325,8855301933377975492641),(329,117660429123670),(331,105563787370529),(333,1040437076837539873),(334,9150449853955188408377),(337,102816485367922),(338,23021416385294900060731287759221440807959687061530),(340,842266599142613106),(341,123705662578718),(342,15503991003),(343,1974477),(344,819754100241612915),(345,126456388042891),(349,1441254689458290720),(352,56520492093217505175404575),(353,9335137995815856603232),(356,1139540460647653546),(360,76473450412155310601125918),(361,94905288935630121780789279),(362,9187487461137363451934),(366,93695994163116321102151711),(368,864778000075456545),(372,8855473088854506086431),(374,1499250),(392,1581239),(398,1843342),(401,614090802119094960404421672990),(405,7158178972145177116786),(415,15235178610),(428,869297544567799922),(443,76471716120964359726964873),(446,5239393280924345622554),(453,5030498141343689653481935330533408),(459,37783211994024354503131168),(461,6490995069910590485377454237941792),(466,10552379831124628865055),(468,15436792013),(473,1117019165787865203),(476,116561924391106),(479,9187564032779477336240),(484,247613398103517339262421909510),(486,1499295),(487,126458200146120),(492,299616248522722925113529073690),(493,6369300612286909530330409959120922),(496,15436898419),(519,15168282794),(521,74051171000361621890990112),(543,986399381619105906),(557,6936818044912748806259),(559,72844643635781692839125050),(564,1139543210299244725),(565,873796745410429074),(569,3579439765654531617179110517549393493321203744),(578,7933045819780329840787),(593,14020088509750865256508),(595,29319845736440270149992480),(600,1121515617918664857),(606,1121520016837673154),(611,1117016417008943256),(612,8855148792848904331294),(619,1013429226861772953),(636,6899902032168378056819),(640,139103053611202),(641,1135039062661112010),(645,1751918947952836614),(648,98968060395688),(650,1135030266232520905),(661,23757373539),(683,128106662256808),(684,1666451723256750181),(686,950359589014364275),(688,127008291438739),(690,15089702383366206349318),(694,16443203765),(697,132506654941329),(698,139104396042409),(700,16712081577),(708,16711950530),(711,15101083801),(712,126456052310155),(716,16980222122),(733,87420973432966),(743,299613227610234533879222730786),(745,299616249482075199291347124249),(752,123709622509771),(754,963870386419859479),(756,123709488201922),(759,98967590600846),(760,132506654687401),(761,58035339135439730027274273),(764,14832836750),(768,132504171847867),(770,1035945576267628679),(781,16980582641),(783,132503232209073),(784,4132561611054912176172),(792,1135033562888102030),(798,1747451637511389201),(808,15100993671),(809,15089887040847405711394),(810,96723400707105666021908512),(814,37782916774058281973399612),(816,837768498281513018),(825,3383583),(829,9150593972441799458873),(830,3547423),(838,9150553421901131235448),(842,132506252230801),(843,213860112490506),(848,3383607),(852,3547447),(855,3383611),(865,3547457),(866,963870935370252352),(867,3689727158897085054986),(872,13289005227),(881,3383639),(883,284755528881373903497283764246),(884,3514711),(888,2842911),(890,3514715),(893,819754099772031030),(898,3514721),(912,1116972981198831736),(914,2040035),(918,3416435),(919,3449203),(924,26296202859679909463449626),(935,3416445),(939,3383667),(995,864771402066083904),(1001,16174629009),(1004,126453434687585),(1007,596758430023459518457370312736),(1031,8265105217604838694970),(1043,1116980129165262968),(1074,12215115830),(1078,12987070831177367224352),(1094,37783211994006760236449824),(1116,284752808613717738307371589657),(1117,1851531),(1118,9150621011629736509529),(1122,15503540359),(1123,3449209),(1129,309521583664748077784295014425),(1130,8486484160886587252763),(1142,12550717582),(1143,1302675),(1145,86441553801713007995387935),(1147,869298644481982494),(1148,13288857745),(1149,10671562887),(1153,11585253399457786454071),(1154,11437526296992653131814),(1159,309514328670813196232205615135),(1164,19647258394216945615552526),(1166,87421510426771),(1169,1085493966248738986),(1170,118208171548814),(1171,118208171557017),(1172,1302682),(1178,3449143),(1180,12987052816778924843040),(1181,3383643),(1184,3416379),(1185,2580767),(1186,85221144477754),(1187,1134987379708313724),(1188,837756952268292154),(1198,3449175),(1205,131956831895610),(1218,12550799526),(1220,10671571094),(1224,3416411),(1232,16108011715),(1234,8486484121853924925523),(1235,8338770595062685450374),(1243,3039553),(1247,195),(1249,37783211921949166198521888),(1255,1237127),(1258,1116998272919207993),(1261,9298275992726473170974),(1265,1414215499172503594),(1268,8053899350),(1273,2072801),(1274,11208343687),(1277,1392775),(1278,15100985398),(1279,1116976274834137143),(1281,1654943),(1286,14698463374),(1287,1794190),(1288,15167774859),(1289,139104396001450),(1295,1080987066475610142),(1296,7084369466306188484638),(1301,27808651527870649867649046),(1302,16174678189),(1304,309519768837001462063827255318),(1307,12684992654),(1308,11409891470),(1318,8855446079355061403737),(1326,9298140884736309698590),(1337,9298239983722609852550),(1340,10671538315),(1341,1794246),(1349,16712040618),(1350,134702725243050),(1351,139104597278907),(1352,12765709902292852490266),(1353,1269899),(1359,16980394189),(1361,2398324455051618361358),(1367,37782916774043986778521632),(1378,10551929453568162258970),(1391,36573843362462369485094944),(1392,12618009843415447429145),(1394,1121499673859096746),(1398,873795096142897298),(1400,42041297796418856933272514776873041942),(1403,132503433461929),(1413,120960977551387),(1416,139104395952309),(1421,1008911880251703329),(1425,1139516821147566234),(1426,14430060714),(1431,15503909023),(1435,12765561280206010277919),(1441,11806479192865622130720),(1443,9298167939323516395550),(1444,106115422855322),(1448,127005405561001),(1450,11806479192865622065184),(1453,8486511163792654278743),(1462,10671571089),(1466,1121523865061097589),(1467,569517707961641409315949715604),(1468,131956832157786),(1474,10551929453568162258958),(1483,16980517040),(1486,103366643761299),(1487,34760233285634986286137366),(1490,12618090910408166268950),(1491,15839543483),(1494,1008911880251637793),(1496,2535585955985303265378411156332566),(1510,127005405356167),(1513,1302667),(1514,12550815898),(1516,139),(1521,37781330205425513064038426),(1525,102816485294234),(1527,12617998490),(1528,1622175),(1530,1035927981263011974),(1531,12886204480),(1532,11806790008310522642464),(1538,8264825944946160115767),(1541,873778601589293190),(1542,12282224791),(1543,14429708423),(1547,15168397482),(1551,11437499272096421175334),(1555,963870386017198219),(1557,1035947225669755014),(1559,136905372827849),(1562,1008923974476701785),(1566,26296202859679909463449614),(1570,1139531664151756953),(1578,864790096045736000),(1583,12416532649),(1585,16980517037),(1587,16980394157),(1588,102815948292238),(1595,12953542837),(1597,15168258235),(1601,10671538203),(1602,16174915754),(1605,1085466478122352670),(1606,16175087789),(1609,139104597450940),(1610,9298140900131283918875),(1611,1008909131271159904),(1612,34760011924705551143452694),(1615,1117015863091470423),(1617,1117015867252736089),(1635,113643491624268673533354039),(1639,138553901154417),(1641,2535585955985303143781221217329166),(1642,851283145185804318),(1648,1116991675178483832),(1649,846818694760842776950768074774),(1652,1794183),(1654,15503794335),(1660,124806650757288),(1666,106665245892784),(1673,126458535788744),(1675,87421510426759),(1677,36574286124867380379582496),(1679,127006546411689),(1680,126454441320478),(1682,11437499272096421175318),(1683,1022419932166848682),(1684,131956831666206),(1685,810742502202212376),(1686,103366643785875),(1692,7505105637502890508614596360028190),(1709,132502560956561),(1717,1008911879848984609),(1718,9150422813660022513722),(1719,931007081019835655304376189044),(1721,1794063),(1722,10671562899),(1726,9298275989428407902297),(1729,12282364039),(1731,1794207),(1736,7651336278),(1741,7896044216647773003834),(1742,131956832206944),(1743,11585046203638290464813),(1751,12765664862997775466522),(1753,136355549855864),(1755,7158178974346951868550),(1762,9150666047630171045977),(1764,873801143859503238),(1767,124807120380038),(1771,131956831944768),(1774,1080990364205138054),(1781,9150449851754554531870),(1783,132506252230832),(1786,9187577554574280925337),(1787,7084369463005371957271),(1793,14698561690),(1794,9150666030035837517881),(1795,96718677800160054364004384),(1796,14362820694),(1800,1761415),(1804,64475265903537215234865257122017591328),(1805,9150296712868308394014),(1807,15503638614),(1809,131951999377438),(1811,972877035583225992),(1813,8043645190834743615543),(1814,9150296712869919252510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x92021c0051bad 0x345c35086e300a6 0xe040a386bb023e 0x15617e82df07b2) (w 0x984035c9f504b9 0x2e2038c6bb070a 0x2414692815503ce 0xd3403886a10362)) (q (w 0x23bc6ee801900aa 0x28c14a82fd0b46 0x9449288bc8033 0x6445081df01da) (w 0x36745bc85910146 0xbf400f82df12d6 0xa447d818e8033 0x10c00c80559b3a))) (q (q (w 0x36cc16f801f1b0e 0x20e0028bf680e3 0x35b411d845f0a39 0x1c145cb815704f2) (w 0x1cc40886550d82 0x284c0418813137e 0x1c41f083b30012 0x320a039c2df003e)) (q (w 0xa5469281b101de 0x195435d86a100e6 0x20c051800905fa 0x7c03882df0766) (w 0x1c434681a680e3 0x7c1d985910146 0x3c4012407185be 0x24e16f81df00e7)))) (q (q (q (w 0x1aa4371815700a5 0x14e66387470e7a 0x4bc04fc1570f25 0x283c43b80530a92) (w 0x377460780251b8a 0x367404988ef1142 0x164402182fd00e2 0x15400f80a305be)) (q (w 0x36cc021801f05be 0x1c60bb8c0a80a7 0x14c027c04f17e1 0x23ec1324053803e) (w 0x1c2014cbf70052 0x6ec07b88fb1aea 0x10c6c3801880e3 0x1c1402c4019803e))) (q (q (w 0x22b40ad86c116f2 0xbf40ef84910736 0x3c4012896b0086 0xb7c02980050032) (w 0x15402140199b3a 0x36cc16f801f0032 0x145fb801e8033 0x186421385ce8127)) (q (w 0x35bc6be87790bb6 0xd2c39e815700a2 0x51c1ec81b1069a 0xbf416f811b1312) (w 0x208414a87e90146 0x17407c804480a3 0x9409481570f32 0x28c17e82df00a2))))) (q (q (q (q (w 0x4ba022c8a71042 0x1e646c3887d0426 0x3c4012812902ae 0xbf402988a7008a) (w 0xb7c00f85910126 0x8145078810808b 0x4ba028c0a3000a 0x1e0440888d30a92)) (q (w 0x9440781571b0e 0x6440c805101e2 0xb7c00f809305fa 0x128c43a4051808a) (w 0xa542ec806d0042 0x152c00e402187c2 0x1640ad887502ae 0x3c40128491198e))) (q (q (w 0x1d3c46387050042 0x1afc36086a10eae 0x381c1a786bb0d7a 0x7c16f804500a2) (w 0x278a00ec09305fa 0x4d45fa8989043e 0x152c56f4021981e 0x1e3461a804582de)) (q (w 0x28c010802502ae 0x1aec35086af0b22 0x220c4458e07069e 0x24c17e801d1026) (w 0x76029801f05be 0x1c40428d5b0379 0x24c028c5910043 0xb7c00f8019003a)))) (q (q (q (w 0x23ec0114059800a 0x67c01e88f88047 0x9fc0488b6d04ba 0x164401182651ab6) (w 0x164422882b05be 0x6400f8005003a 0x3c40a383da803b 0xe0435d86af1312)) (q (w 0x1a3441b88b3069e 0x55c4ff403d8b22 0x640288025007a 0x7c029881f1112) (w 0x1400e883705be 0x21b40ab8c9e807b 0x1c140518a0f10f6 0xd3c44483810d82))) (q (q (w 0x23bc02d40599166 0xf402c89ff05be 0x6400f82df00a2 0x20dc029881f1112) (w 0x388a00cc005003a 0x11200ec7b300ea 0x94063877b1c5a 0x1d5c463806d01e2)) (q (w 0x381c35d86bf0d42 0x6400e87bb069e 0x37ac3d187b30f42 0x7616f80050006) (w 0x37bc2c7827f036d 0x1e8c3d38d210f6a 0x140018019003a 0x6e408487c6803b)))))) (q (q (q (q (q (w 0x28c18e401f91f6 0x7600c801d007b 0xc3dc803d0031 0x235200cc01d000a) (w 0x7639c8c3d1ae6 0xfe404785051615 0x269411c8196808b 0x41402288d510ea)) (q (w 0xb7c00c85fd004a 0x114000808680a3 0x25ac08280510b46 0xb7c00c85fd004a) (w 0x1140d48018808b 0x3ca021c0431a52 0x10c022c0490b46 0x1460ab8043800a))) (q (q (w 0x283437489a515c1 0x22e469283bb0d4e 0x1e445ad82fb01f2 0x940d485a300a2) (w 0x367416f80190bfa 0x28c0028dd712d6 0x2e7c5bc40518086 0x22e41dd854f141a)) (q (w 0x1e4c526821705f6 0x28c02888a102ae 0x144b58dd7052a 0x10c2fe80250352) (w 0x1722021c2df0032 0x147a028c5370a62 0x642878a9f097a 0x6a41f089bf0086)))) (q (q (q (w 0x744f440438032 0x34a414a80190c1e 0x98c10f8c16803b 0x168c456834f121e) (w 0xa541f08043003a 0x146eb8d9d12d6 0x16cc09f401d9a52 0x375c1a785a311aa)) (q (w 0x140c02f4053800a 0x333a02cc3f919d2 0x7402c800100a6 0x10c0028dd71a52) (w 0x2aba000c96b07c2 0x229c27385b30b56 0x240c4c4401d8b46 0x28c435d80ef0d5e))) (q (q (w 0x27a029c34f1686 0x74456805305f6 0x36746eb8d8716f2 0x10c002896b0002) (w 0x400280448003 0x20c16f8054803b 0xb82000c001003a 0x26842c4401d8b1e)) (q (w 0x640d480190002 0x26c116801a8003 0x17f400c404387fa 0x155c12885be808b) (w 0x305c2bc8a7b141e 0x15600c800107f2 0x444285863d0ec1 0xfbc64c8b77077a))))) (q (q (q (q (w 0x1f041dc80e9079e 0x16640c880d102a 0x37d403d82d90321 0x39c2bb80630a2a) (w 0x15e4330832100b2 0x28ac0a3814f0296 0x10e42458d9b091a 0x154408828309ce)) (q (w 0x186c4108813191a 0x6400082af07c2 0xb7c012810517b2 0x367a02ac7a1008a) (w 0x344a02cc6210d5e 0x94c1df405b875e 0x6415783e100b6 0x17600089bf008a))) (q (q (w 0x21f464a84390225 0x17e14a87bb114e 0x18e4158bb11051 0x163454586d10b79) (w 0x24d416e406d8c66 0xcd42b286b303d2 0x1c608282950416 0x161c317817d16e9)) (q (w 0x194c038821f046a 0x1d545bb806d0162 0xa2407484b10dd6 0x21c443788750f16) (w 0x26fc15783e10fa2 0xbcc06d834f075e 0x41451882f505f2 0xb4a036c2df004a)))) (q (q (q (w 0x18c03688f31286 0xb7c0128295020a 0xfbc2c6865c80db 0x1b1a038c58b0b0e) (w 0x13344368401091e 0x1ad40aa86f50e0a 0x1c410f8335015e 0x29743d5834f0872)) (q (w 0x1b43d787a30f5a 0xa541f0861b089e 0x18a036c2df004a 0x132031c7a3020a) (w 0xa1c05987d110e2 0x2d1c0a681510292 0x2d54557813f0d76 0x9842c68063069e))) (q (q (w 0xee41df83d1185e 0x26fc02e805f00da 0x15414a861b000a 0x9400c8001055e) (w 0x1b9a022c2df008a 0x9424584b10bca 0x366c07c8282809b 0x204c16f80250f02)) (q (w 0x186c0228d8702ae 0x15600c85fd0002 0x1bac17d80f90191 0x55c02ec0610f32) (w 0xa5400288391116 0x14c0ab8e2a80bf 0x15402f80051052 0x361c16f85fd004a))))))) (q (q (q (q (q (q (w 0x64000861b008a 0x37dc24986e680c3 0x1a5a031c1570f06 0x14408c8e190802) (w 0x1cbc35d874d099a 0x1acc35781550dea 0x87c19a80af0d6a 0x139c031834f00e2)) (q (w 0x55c60240518872 0x184028882b00a6 0x9402a829500be 0x361c16f80050bfa) (w 0x641f0861b008a 0x11600c81a90002 0x202014c0291759 0x114014805184fe))) (q (q (w 0x600282df0002 0x1622014c9bf00ed 0x600c8001137e 0x1ee43d684910645) (w 0x4cc6138a788033 0x9400c82df02ae 0x1416f8001002e 0x7a022c0010c0e)) (q (w 0x181c000405597a6 0x38b42f28af080bf 0x1ee4012850f0b1e 0x22c4db8e0680c3) (w 0x1eac21c80610f76 0x1ee416f8025055a 0x1ee451087a10f46 0x1140028001002e)))) (q (q (q (w 0xb2022c2df00be 0xb6000804505be 0x4400a85bb0f4d 0x400b802d0016) (w 0x17e4713400b800a 0x9a2008cc4506ee 0xac1388011028e 0x54c19d4011812a)) (q (w 0x1a8c29589410e22 0x79410f8c1f0312 0x41c008825d04b6 0x10e404a829501de) (w 0x276c01d40118056 0x1eac0a180110f72 0x1eb4248829b0ac2 0xac2a08bad1636))) (q (q (w 0xb7c3dc8a210016 0x5c3cd87a30f42 0x64a008c0050002 0x1ee43dd834f0992) (w 0xac15687ab13e6 0x5c3d080110f46 0x2e00580050002 0x2a008c06f1405)) (q (w 0x2e4df800100ae 0x164c30387df0049 0x1eec2c987de802b 0x288470f8491027a) (w 0x1eb43d182df0f72 0x318c01982d0805b 0x276c1a780388067 0x124413f80330f76))))) (q (q (q (q (w 0xb40158bad0096 0xb7c3dc8a210f5a 0x15d4168402b8f46 0x162016cc630a1e) (w 0x1aec22c84a10816 0xd3c09e888d1386 0xb43dd89db1c0e 0x1ee42d3858f0ef6)) (q (w 0x15cc263402d852a 0xb41558009036e 0x28843d087a30056 0x400b82df0f72) (w 0x5200bc00b000a 0x23ec4a4401585be 0x2f4408402b924e 0xe2c016c4e109ce))) (q (q (w 0x346a015c8130056 0x204c0158025005a 0x1416f829d103e 0xa7400a88210bb2) (w 0xb7c409881f1012 0xae00580050002 0xdd427084131925 0x181c62a80251622)) (q (w 0xb616f8c630aea 0x34692801f1bed 0x139c3a388290d52 0x17642488d1b0c2e) (w 0xb45978839004a 0x1544ea400d85be 0x20ac41b82df001a 0xac00580050002)))) (q (q (q (w 0x33b4280400d802e 0x5617e80150586 0x2f4c47d8d75128d 0x7c6c3805c803f) (w 0xbf414a8491027a 0x381c239813c803f 0x2cbc012801f1116 0xbf414a82df002a)) (q (w 0x5c015800b0002 0x33b42344015801a 0x7e631857519c2 0x1c82016c0531165) (w 0x2f4c47d8827123a 0x5400f802d13fe 0x2c000802b001a 0xa5c415400d802e))) (q (q (w 0x2db45e6819e802b 0x8c6b5827f1ab6 0x345e980150042 0x5c0058001000a) (w 0x5a44df8017007a 0x17ec000400b8002 0xc4ed40018016 0xf34432400b800a)) (q (w 0x19a006c00f0002 0x18243cf400f8002 0x3400280030002 0x5e0008864802b) (w 0x3600680150c12 0x342fd800f0bfe 0x1e7c2fe8002801b 0x3862007c001000a)))))) (q (q (q (q (q (w 0x8dc285893b0e9a 0x3f4081807f166e 0x9c669843909ce 0x3c7048a0f0fee) (w 0x1443af87fb0f7a 0xc30d8807069e 0x1fbc3f6800d0f3e 0x3e00087f9000a)) (q (w 0x305c128805b077d 0x1f466987f70bfa 0x186c403834f001e 0x343cf8003055e) (w 0x143f787ed0fe6 0x6a400083e10ff2 0x4002879f0006 0x1e7c0148002801f))) (q (q (w 0x4007800d000a 0x3e2fd800110ca 0x3c00180170f3d 0x102007c001000a) (w 0x1ee406c80a10b26 0x1eec1128222802b 0x38240508491002a 0x3c00680ad01b2)) (q (w 0x14001879b0f72 0x270c2c78e1a802b 0x2c1a7808909c2 0x543d680650f76) (w 0x1ee43d187a10f4e 0x3c00680050006 0x2c2ff800e8017 0x56006804f0017)))) (q (q (q (w 0x204c40881ef1041 0x5642dd4017903e 0x2c60689890022 0xdf443e401f801e) (w 0x55c10f8ca317c6 0x360c362825f04c2 0x5c00f800703ea 0x361c0a380a31c12)) (q (w 0x30344c48011002a 0x3c305800f0016 0x182c6158524800f 0x3c003865117e2) (w 0xbb400785ff0016 0x1e0078609001e 0x2e01f80d90f59 0x14941d484d7036d))) (q (q (w 0x1e8c3d3800b0d2a 0x3400483cd0f72 0xc0008007008e 0x1c0238609000a) (w 0x1c02385ff0002 0xe19880018002 0x732002c15f0001 0x6c21f8c7b0142)) (q (w 0x411582b307f2 0x38141608866800f 0xdec40080f10f6a 0xbb400340098002) (w 0x41fc8c7b07c2 0x2e0d7808c800f 0x2006c2a30001 0x8ac000400f86c2))))) (q (q (q (q (w 0x5619580008023 0x200bc15d0001 0xd74000401f82d6 0x8e0b080008043) (w 0x2013c3410001 0xda40004029868a 0xb61a380008057 0x2019c35f0001)) (q (w 0xd94000403986ce 0xf600189448077 0x201fca8d0001 0xaa400040419692) (w 0x11e4c28000808b 0x2025cb9d0001 0x31dc000404f9646 0x156476800080a7))) (q (q (w 0x202ccc690001 0x34b4000405b91ee 0x17e693800080bb 0x2030cc970001) (w 0x269c000406399aa 0x1b62f9800080cb 0x2037cdcf0001 0x116c00040759b92)) (q (w 0x1ee5f7800080ef 0x203fcbd50001 0x37c00040818592 0x21630080008107) (w 0x2043cba70001 0x2fe400040899a0a 0x23657280008117 0x2047c4f90001)))) (q (q (q (w 0x2a3c00040918576 0x26e1ac80008127 0x204fc56d0001 0x18c400040a3848a) (w 0x29e0c38000814b 0x2054c1ed0001 0x74c00040ab97d6 0x2be12c8000815b)) (q (w 0x2001c00305a9 0x36dc00040b183f2 0x2d60b680008167 0x205bc1730001) (w 0x77400040b9874a 0x616080008177 0x16405eca390bdd 0x51c03e80ab00b3))) (q (q (w 0x6a05fcac5170a 0x2844fa40c187de 0xbf40bd40c388d6 0x322c62a86fb00fa) (w 0x9e413e8261017a 0x2a8c0768792818b 0xdc0958a1f13aa 0xecc24484850916)) (q (w 0x10642ae80d3175a 0x13c03e80950522 0x1fc2c580ab011e 0x4420780a9016e) (w 0x284035404f87c2 0xf8402780a280d7 0x72c0508058809f 0x11602280ab005a)))))))) (q (q (q (q (q (q (w 0x13e02780430022 0xce019805300ed 0x138405e809f0125 0x24ec0cc84d100fa) (w 0xbf404886bb0ce6 0x34a40338b791bae 0x319c2c583ef0066 0xf8405681470146)) (q (w 0xce003804f0022 0x28453987d901a1 0x26c00281d7017a 0x46c84053828e) (w 0x19c6eb82fd0012 0xcc02980ad1a52 0x2602780430022 0x9c02580c30029))) (q (q (w 0x1242d1828a802b 0xcc00280a28067 0x9c4035403387c2 0x845d6806d001e) (w 0x440048033002a 0x2d2004c04f0086 0x246ce40159c22 0x4401580288013)) (q (w 0x2e43788dae8053 0x34a4012806716f2 0x162c1f78029028e 0x6a42fe83e10022) (w 0x28a014c0070012 0x1ba014c02907c2 0xa40d44033939e 0x1f405b40298012)))) (q (q (q (w 0x1260cb819b028e 0xe05880030f45 0xa4001800b05d1 0x262001cd9d0012) (w 0x4450985930102 0x2e13e85be8013 0x18b430a84ef0061 0xd5c1aa874f118e)) (q (w 0x24444686bd0d7e 0x21f441485d905fa 0xa63fb87d110ea 0x51c2448419016d) (w 0xfbc26684d10862 0x10642ae84848063 0x2dc03f80ab011e 0x7144a3404f8022))) (q (q (w 0x13c0a380230332 0x19cc02480f50f32 0x24400086bb004a 0x44642883905fa) (w 0x1240778030809f 0x1d34012867d1276 0x18b424584910eaa 0xc62ec84e7072e)) (q (w 0xa4018804f100d 0x162c2c6817d0016 0x2402183e10b0e 0xa600880ad04e6) (w 0xc6008827d1245 0xbf4027c00100e5 0x14e3fb80311052 0x1bfc43682a51071))))) (q (q (q (q (w 0x9424880b90ce6 0x9cc004803101e2 0x14c0218045028e 0xc00880ad0052) (w 0x1f40604031800e 0x19f449d81991522 0x9449c87090dfe 0xc440384e701e2)) (q (w 0xa4022814700a6 0xc13980090086 0xa600880ad000e 0x37ac3d186c30341) (w 0x5f4316800b0eaa 0xf842c389db0b1a 0x1eec3cf8011015a 0x222018c2730012))) (q (q (w 0x92029c27d00b6 0x2a4449c83ef164a 0x1aec360893b0e0a 0x14c6f587a30342) (w 0x1eec0188045028e 0xa43cf87ab14ba 0x240218011015a 0xa6003800304e6)) (q (w 0xfc31783490119 0x38ac25886270bae 0x21f4414800105e6 0x1d3c0088a8b0b1a) (w 0x142a000c0b90cea 0x139c0d188a7077a 0x13340a5814f091e 0x36bc5d2811908f6)))) (q (q (q (w 0x25742ac80010872 0x19d433b89910e5a 0xfbc2fe81050172 0x600887250b16) (w 0x1dfc018c09f1be9 0x129c1a48493011a 0x201c21c84e700e2 0x940d487f7006e)) (q (w 0x1c942c583ef0bfa 0xc43bd403f8022 0x129c1a48493011a 0x1eec21c804d00e2) (w 0xfc00087ab14ba 0x940be83ef0016 0x1c942fe8a8b0b16 0x4464280290352))) (q (q (w 0x1c00182730012 0x13ac27485ce8003 0x1d3c463862d0c2a 0x1af435f835706aa) (w 0x19ec4158091111a 0x17642c6817d0016 0x1f5444183e10b0e 0x21bc13980091116)) (q (w 0x20aa005c011015a 0x2c057867b009e 0xef41e4400b8ff2 0x53c27584e907aa) (w 0x1334671847b0296 0x19dc4c8895d1b5e 0x41405c84390cea 0x17f42c5802507de)))))) (q (q (q (q (q (w 0x222c00581a90e4a 0x220c43f87d510de 0x4400087f90f5a 0x1c00182730012) (w 0x2143e98bac8003 0x600880030002 0x4405380d90159 0x22ec03080648007)) (q (w 0xc1f08001014e 0x17fc00082ed0002 0xe402e40018002 0xbf404540038026) (w 0x27404b80b2800f 0x2004c0b700fe 0x600080171252 0x18e428f85e10765))) (q (q (w 0x28c30f89228017 0x162c04380ab0016 0xf84008807f00f6 0x2844022400b8002) (w 0x4405b802d067e 0x17a41d9400b8016 0x441f08001081e 0x19c0038dd68027)) (q (w 0x8541078256800f 0x35c2878092802f 0x2c000802b004e 0x135c07540298022) (w 0x18142f7806907ea 0x29451b85e5005e 0x2d451c801b00aa 0x1240cc807d002a)))) (q (q (q (w 0xcc00881470002 0x5600580290146 0x19cc35d8021000d 0x1e00880ad002a) (w 0x12c01380c314e5 0x10c0148011000e 0x3c01340079a52 0x9cc49180c5001a)) (q (w 0x51c00880ad000e 0x72003c0130016 0x40038051010a 0x28c4fd806e800f) (w 0x4400089f3000e 0x1a5400e40078016 0x42c480068017 0xac0134007806a))) (q (q (w 0x174c695400d8022 0x3c01e80630526 0x2c305858f028e 0x92400680a315ee) (w 0x2b40598065004e 0xf842ff80871176 0x4328831105da 0xa3a006c011000e)) (q (w 0x16ea007c0830076 0x4e00f8a930ca2 0x4c0068009000d 0x600680070002) (w 0x33e2003c13b05c1 0x347c05180410156 0x160088001000a 0x2609585e51231))))) (q (q (q (q (w 0x3601280190276 0xa043d186bf039d 0x14942458037187a 0x3403c89d50bca) (w 0x380c3038599004a 0x2d4462f801704c2 0x1414880010006 0xd2405b807d0152)) (q (w 0x334055855d00f6 0x1fc008808f01a6 0x41414086768007 0x5042458037017e) (w 0xa3c02f80170012 0x157c02382610482 0x9405183490032 0x30f409d89d48013))) (q (q (w 0x73c4db8d38801b 0x27f400687a30f76 0x240078c5f002e 0x2547018607004a) (w 0x2dc03e80a90522 0x2ac2ae807b0692 0xc04780d3019a 0x14008807f0002)) (q (w 0x1ec04a800e8007 0x1a004c005016e 0xac413b80cd01a6 0x7645a88c5f002e) (w 0x400280030012 0x40b4801100fe 0x144430f8a2c8007 0xc2f8807f0156)))) (q (q (w 0x1da001c0110002 0x2a4c0ea8a730056 0xc00088c50046 0x75406240058022) (w 0x2ec0118a9300ea 0x2b400088c5028e 0x1e00880050006 0x2bb2004c00b1759)) (q (w 0x2bc004827f0046 0x440018007000a 0x4304800102d2 0x402b80010bf6) (w 0x2001c39d0003 0x1841b073e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u23 := (R u87 Z1129 87)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4046,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z972 18),(R u40 (R u34 Z1906 34) 40),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z305,Z4134,Z305,Z305⟩,Z1222,(R u123 Z2210 123),Z3489⟩,⟨Z529,Z1404,Z2363,Z3759⟩,⟨(R u78 Z707 78),(R (R Z1629 u31 31) u64 64),(R u117 Z2736 117),Z3924⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1046 u23 23) u53 53),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R u123 Z3106 123)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4154,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1267,Z2243,Z3572⟩,⟨Z557,Z1436,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3821⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 (R u65 Z1694 65) 98),Z2805,Z3965⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,(R u82 Z1113 82),Z2102,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2268,Z3618⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),Z2594,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1777 103),Z2912,Z3985⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R u98 Z2145 98),Z3385⟩,⟨(R (R Z484 u2 2) u14 14),Z1344,Z2329,Z3697⟩,⟨(R u78 Z650 78),(R u78 Z1532 78),Z2636,Z3902⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2990,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z986 18),(R u40 (R u34 Z1917 34) 40),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u103 Z330 103),Z4139,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1226,(R Z2218 u111 111),Z3496⟩,⟨Z539,Z1413,(R u78 Z2368 78),Z3764⟩,⟨(R (R u78 Z718 78) u80 80),(R (R Z1653 u80 80) u95 95),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1063 87),(R u40 Z2028 40),Z3177⟩,⟨⟨Z382,Z4162,Z382,Z382⟩,Z1274,Z2253,Z3579⟩,⟨Z564,Z1442,Z2488,Z3830⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1731 98),(R u55 Z2860 55),Z3970⟩⟩,⟨⟨⟨Z176,Z4091,Z176,Z176⟩,(R u82 Z1120 82),Z2112,Z3321⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),Z2276,Z3633⟩,⟨Z630,Z1500,(R u55 Z2600 55),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1789 103),(R (R Z2934 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,(R u98 Z2154 98),Z3432⟩,⟨(R u78 Z498 78),(R (R Z1366 u31 31) u59 59),Z2335,Z3722⟩,⟨(R u78 Z654 78),(R u78 Z1536 78),Z2655,Z3907⟩,⟨Z937,(R u98 Z1840 98),Z2998,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4055,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z3087⟩,⟨⟨(R u87 Z334 87),Z4145,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1235,Z2229,Z3521⟩,⟨Z544,Z1421,(R u78 Z2374 78),Z3773⟩,⟨(R u78 Z722 78),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2776 u53 53),Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4073,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),Z2064,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4166,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1285,Z2257,Z3591⟩,⟨Z590,Z1447,(R u34 (R u18 Z2551 18) 34),Z3840⟩,⟨Z785,(R u98 Z1737 98),(R u55 Z2866 55),Z3974⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4097,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u87 Z1158 87),(R u34 Z2119 34),Z3327⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z634,Z1507,(R u55 Z2607 55),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u123 Z2952 123),Z3997⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4125,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u87 Z1211 87),Z2170,Z3445⟩,⟨Z513,(R Z1388 u95 95),(R Z2351 u14 14),Z3735⟩,⟨Z659,Z1541,Z2678,Z3912⟩,⟨(R u87 Z950 87),(R (R Z1875 u39 39) u53 53),Z3012,Z4036⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u82 Z1011 82),(R u103 Z1997 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u103 Z341 103),Z4149,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1259,Z2235,Z3553⟩,⟨Z550,Z1426,(R u40 Z2446 40),Z3813⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u117 Z2787 117),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2076,Z3223⟩,⟨Z406,(R u18 Z1293 18),Z2262,Z3613⟩,⟨Z605,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z795,(R u98 (R Z1745 u66 66) 98),(R (R Z2907 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R u87 Z1178 87) u119 119),(R u34 Z2128 34),Z3337⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨(R u78 Z645 78),Z1527,(R u123 Z2629 123),Z3895⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1811 34) 40),Z2966,Z4005⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4130,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u87 Z1215 87),(R (R Z2195 u47 47) u59 59),Z3464⟩,⟨Z522,Z1399,Z2358,Z3745⟩,⟨(R u78 Z702 78),Z1548,Z2691,Z3917⟩,⟨(R u87 Z962 87),(R u117 (R u103 Z1892 103) 117),(R u127 (R u123 Z3045 123) 127),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4047,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u34 Z1910 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4135,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1223,Z2211,Z3491⟩,⟨Z530,Z1406,(R u78 Z2364 78),Z3760⟩,⟨(R u78 Z714 78),(R (R Z1630 u31 31) u64 64),(R u117 Z2745 117),Z3925⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4065,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1051 87),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3111⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z4155,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,Z1268,Z2247,Z3574⟩,⟨Z559,Z1437,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3823⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2811 55) 63),Z3966⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4085,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1114 82),Z2103,Z3317⟩,⟨(R u1 Z423 1),(R u18 Z1305 18),Z2269,Z3619⟩,⟨(R Z616 u80 80),(R (R Z1496 u95 95) u125 125),(R u55 Z2595 55),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1778 103),Z2921,Z3986⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1196,(R u98 Z2148 98),Z3395⟩,⟨(R u78 Z486 78),(R Z1362 u31 31),Z2330,Z3716⟩,⟨(R u78 Z651 78),Z1533,(R u123 Z2640 123),Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2991,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z997 82),(R u34 Z1922 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z331,Z4140,Z331,Z331⟩,Z1227,Z2223,Z3498⟩,⟨Z541,Z1414,Z2369,Z3765⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z1654 u95 95) u128 128),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u117 (R u87 Z1064 87) 117),(R u40 Z2029 40),Z3196⟩,⟨⟨Z385,Z4163,Z385,Z385⟩,Z1280,Z2254,Z3582⟩,⟨Z565,Z1443,(R Z2511 u53 53),Z3833⟩,⟨Z782,(R u98 Z1732 98),(R u55 (R u40 Z2862 40) 55),Z3971⟩⟩,⟨⟨⟨Z184,Z4092,Z184,Z184⟩,(R u82 Z1121 82),Z2114,Z3323⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),Z2285,Z3635⟩,⟨Z631,Z1501,(R u55 Z2601 55),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1790 103),(R (R Z2935 u59 59) u61 61),Z3992⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1202,(R u98 Z2157 98),Z3434⟩,⟨Z501,(R (R Z1367 u31 31) u59 59),Z2337,Z3724⟩,⟨Z656,(R u78 Z1538 78),Z2656,Z3908⟩,⟨(R Z940 u23 23),(R u98 Z1841 98),Z3001,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u103 Z335 103),Z4146,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1247,Z2230,Z3524⟩,⟨Z545,Z1423,(R u78 Z2375 78),Z3774⟩,⟨(R (R u78 Z723 78) u80 80),Z1659,(R u117 Z2781 117),Z3936⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z2065,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4167,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1286,Z2258,Z3593⟩,⟨Z593,Z1453,(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨Z786,(R u98 Z1739 98),(R u55 (R u40 Z2869 40) 55),Z3975⟩⟩,⟨⟨⟨Z194,Z4098,Z194,Z194⟩,(R u87 Z1161 87),(R u34 Z2122 34),Z3328⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨Z637,Z1509,(R u55 Z2613 55),Z3876⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1800 34) 40),(R u123 Z2953 123),Z3998⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4126,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u87 Z1212 87),Z2174,Z3460⟩,⟨Z515,Z1394,(R Z2355 u14 14),Z3737⟩,⟨Z663,(R u78 Z1542 78),Z2679,Z3914⟩,⟨Z951,(R u103 Z1880 103),Z3013,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4061,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R u123 Z3099 123)⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4150,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,Z1260,Z2239,Z3559⟩,⟨Z551,Z1428,Z2448,Z3816⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u117 Z2788 117),Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z411 1),(R u18 Z1296 18),Z2265,Z3614⟩,⟨(R Z612 u80 80),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z796,Z1746,(R (R Z2908 u104 104) u119 119),Z3980⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 Z2131 34),Z3339⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3666⟩,⟨(R u78 Z646 78),Z1528,Z2630,Z3897⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1812 34) 40),Z2968,Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u87 Z1216 87),(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨Z524,Z1400,(R u78 Z2359 78),Z3746⟩,⟨(R u78 Z703 78),Z1606,Z2692,Z3919⟩,⟨Z967,(R u103 Z1893 103),(R u127 (R u123 Z3049 123) 127),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u34 Z1911 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z328,Z4137,Z328,Z328⟩,Z1224,(R u123 Z2212 123),Z3493⟩,⟨Z531,Z1407,(R u78 Z2365 78),Z3762⟩,⟨(R u78 Z715 78),(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u117 (R u87 Z1053 87) 117),(R u40 Z2025 40),Z3117⟩,⟨⟨Z374,Z4156,Z374,Z374⟩,Z1271,Z2250,Z3575⟩,⟨Z560,Z1438,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3824⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1719 34),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),Z3967⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,(R u82 Z1115 82),Z2109,Z3318⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),Z2270,Z3620⟩,⟨(R Z617 u80 80),(R (R Z1497 u95 95) u125 125),Z2597,Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1779 103),Z2922,Z3987⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R u98 Z2151 98),Z3412⟩,⟨(R u78 Z491 78),(R (R Z1363 u31 31) u59 59),Z2331,Z3718⟩,⟨(R u78 Z652 78),(R u78 Z1534 78),(R Z2643 u119 119),Z3904⟩,⟨Z917,(R u98 Z1829 98),Z2992,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4052,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),(R u123 Z3068 123)⟩,⟨⟨(R u87 Z332 87),Z4141,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1228,Z2224,Z3505⟩,⟨Z542,Z1418,(R u78 Z2370 78),Z3767⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2753,Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u117 (R u87 Z1065 87) 117),(R u40 Z2031 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z391,Z4164,Z391,Z391⟩,Z1282,Z2255,Z3585⟩,⟨Z575,Z1444,(R u117 Z2525 117),Z3835⟩,⟨Z783,(R u98 Z1735 98),(R u55 Z2863 55),Z3972⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z1126,Z2116,Z3324⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z632,Z1502,Z2604,Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1791 103),(R (R Z2938 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1205 u23 23),(R u98 Z2158 98),Z3437⟩,⟨(R Z509 u66 66),(R u123 Z1371 123),Z2341,Z3730⟩,⟨Z657,Z1539,Z2665,Z3909⟩,⟨(R u87 Z948 87),(R Z1850 u104 104),Z3004,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4147,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1248,Z2231,Z3525⟩,⟨Z546,Z1424,Z2376,Z3794⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u117 Z2782 117),Z3937⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z2067,Z3220⟩,⟨(R (R Z404 u80 80) u104 104),Z1287,Z2259,Z3595⟩,⟨Z594,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z787,(R u98 Z1740 98),Z2898,Z3977⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4099,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z1167 87),(R u34 Z2125 34),Z3331⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),Z2307,Z3644⟩,⟨Z638,Z1513,Z2624,Z3879⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R Z2963 u125 125),Z3999⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4127,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u87 Z1213 87),(R (R Z2191 u47 47) u59 59),Z3462⟩,⟨Z518,Z1395,Z2356,Z3739⟩,⟨Z664,(R u78 Z1545 78),Z2680,Z3915⟩,⟨(R u87 Z960 87),(R u117 (R u103 Z1881 103) 117),Z3015,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R (R (R u103 Z2007 103) u104 104) u119 119),(R u123 Z3101 123)⟩,⟨⟨(R u87 Z343 87),Z4151,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1262,Z2240,Z3560⟩,⟨Z555,Z1432,(R (R Z2458 u47 47) u64 64),Z3817⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2793,Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),Z2266,Z3615⟩,⟨(R Z613 u80 80),Z1481,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨Z797,Z1766,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u34 Z2135 34),Z3341⟩,⟨Z455,Z1337,(R Z2327 u125 125),Z3670⟩,⟨(R u78 Z647 78),(R u78 Z1529 78),(R u123 Z2634 123),Z3899⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2978,Z4009⟩⟩,⟨⟨⟨Z300,Z4132,Z300,Z300⟩,(R u87 Z1217 87),(R u123 Z2199 123),Z3467⟩,⟨Z525,Z1401,Z2361,Z3756⟩,⟨(R u78 Z705 78),Z1617,Z2697,Z3921⟩,⟨Z970,(R u117 (R u103 Z1894 103) 117),(R u127 (R u123 Z3050 123) 127),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R u40 (R u34 Z1916 34) 40),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u87 Z329 87),Z4138,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1225,(R u123 Z2216 123),Z3495⟩,⟨Z532,Z1412,Z2367,Z3763⟩,⟨(R u78 Z717 78),Z1643,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u117 Z1058 117),(R u40 Z2026 40),(R Z3123 u128 128)⟩,⟨⟨Z380,Z4157,Z380,Z380⟩,Z1273,Z2252,Z3578⟩,⟨Z562,Z1439,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3825⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2859,Z3968⟩⟩,⟨⟨⟨Z175,Z4090,Z175,Z175⟩,(R u82 Z1119 82),Z2111,Z3319⟩,⟨(R u1 Z426 1),(R u18 Z1308 18),Z2273,Z3632⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2598,Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R (R Z2933 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1199,(R u98 Z2152 98),Z3417⟩,⟨(R u78 Z497 78),(R (R Z1364 u31 31) u59 59),Z2332,Z3719⟩,⟨(R u78 Z653 78),Z1535,Z2647,Z3905⟩,⟨Z926,(R u98 Z1839 98),Z2997,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),Z3071⟩,⟨⟨(R u103 Z333 103),Z4142,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1234,Z2228,Z3506⟩,⟨Z543,Z1420,(R u78 Z2371 78),Z3769⟩,⟨(R (R u78 Z721 78) u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2773,Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1069 117),(R u40 (R Z2034 u39 39) 40),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4165,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1283,Z2256,Z3589⟩,⟨Z588,Z1445,Z2538,Z3837⟩,⟨Z784,(R u98 Z1736 98),(R u55 (R u40 Z2865 40) 55),Z3973⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4096,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z1156 87),Z2117,Z3325⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z633,Z1504,(R u55 Z2606 55),Z3874⟩,⟨(R u18 Z890 18),Z1796,(R u123 Z2942 123),Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u87 Z1210 87),(R u98 Z2160 98),Z3439⟩,⟨Z512,Z1381,Z2343,Z3733⟩,⟨Z658,(R u78 Z1540 78),Z2670,Z3911⟩,⟨(R u87 Z949 87),Z1852,Z3010,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4058,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u87 Z340 87),Z4148,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1251,Z2233,Z3546⟩,⟨Z547,Z1425,Z2435,Z3799⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u117 Z2783 117),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2070,Z3221⟩,⟨(R (R Z405 u80 80) u104 104),Z1288,Z2261,Z3596⟩,⟨Z599,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z794,(R u98 Z1742 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z2126 34),Z3333⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R Z643 u14 14),Z1515,(R u123 Z2628 123),Z3881⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1810 34) 40),Z2965,Z4000⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4129,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u87 Z1214 87),(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨Z519,Z1398,Z2357,Z3741⟩,⟨Z670,(R u78 Z1546 78),Z2690,Z3916⟩,⟨(R u87 Z961 87),(R u117 Z1886 117),Z3017,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R u123 Z3105 123)⟩,⟨⟨(R u103 Z344 103),Z4152,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1264,Z2242,Z3561⟩,⟨Z556,Z1433,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3818⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 (R u65 Z1692 65) 98),Z2794,Z3964⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R u82 Z1109 82),Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),Z2267,Z3616⟩,⟨(R Z614 u80 80),(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1769 u39 39),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2137 34),Z3352⟩,⟨Z459,Z1341,(R (R Z2328 u111 111) u125 125),Z3690⟩,⟨(R u78 Z648 78),Z1530,(R u123 Z2635 123),Z3901⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),Z2989,Z4010⟩⟩,⟨⟨⟨Z302,Z4133,Z302,Z302⟩,(R u87 Z1218 87),(R u123 Z2204 123),Z3488⟩,⟨Z528,Z1403,(R u78 Z2362 78),Z3758⟩,⟨(R u78 Z706 78),(R (R Z1628 u31 31) u64 64),(R u117 Z2732 117),Z3923⟩,⟨(R u18 Z971 18),(R u117 Z1898 117),(R u127 (R u123 Z3051 123) 127),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
