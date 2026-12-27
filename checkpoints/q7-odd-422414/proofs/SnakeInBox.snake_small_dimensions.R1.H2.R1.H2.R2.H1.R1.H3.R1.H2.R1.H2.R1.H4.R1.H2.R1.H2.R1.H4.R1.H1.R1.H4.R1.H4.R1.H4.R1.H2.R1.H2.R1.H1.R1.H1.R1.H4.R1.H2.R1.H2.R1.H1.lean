import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2392705 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136354072559706) (lf 155655) (lf 155655)) (lf 6912532487) (lf 102158438002440724053245970) (lf 3383707)) (node (lf 5301723143) (lf 132503030833297) (lf 136903762026649) (lf 3293523)) (node (lf 100615582834835) (lf 1024061) (lf 1892455) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 16175136944) (lf 13825064995))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 5973385299) (lf 3260709)) (node (lf 97316511015049) (lf 1089971177462849698) (lf 120960977617050) (lf 3514795)) (node (lf 7896026205551422750854) (lf 680003) (lf 108807456308923179341512744) (lf 10200834072)) (node (lf 720663361889681550) (lf 1053955576194228362) (lf 2007157) (lf 16643981347))) (node (node (lf 1812062219) (lf 1417261) (lf 48934106587159) (lf 3424567)) (node (lf 14161191059) (lf 16443154581) (lf 121510666338508) (lf 3244397)) (node (lf 6107144219) (lf 56630151012359) (lf 1630362445917470762) (lf 10469269532)) (node (lf 88521357631641) (lf 1695823) (lf 2039929) (lf 14362001475))) (node (node (lf 86321394720907) (lf 3288686607) (lf 5973401685) (lf 3178821)) (node (lf 17044108140563) (lf 136901614297241) (lf 778273) (lf 3449251)) (node (lf 711654513434574986) (lf 1035945575865442438) (lf 110016824881924623227781164) (lf 100066161770526)) (node (lf 1384611) (lf 7583948817) (lf 1711436585663037532) (lf 13825441870)))) (node (node (node (node (lf 1335431) (lf 15704342629) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 118211795902611) (lf 3277079)) (node (lf 113809185431691) (lf 1466419) (lf 1794139) (lf 3424599)) (node (lf 118208171548823) (lf 8389107757) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 18144022421519) (lf 99740291233316286277107722) (lf 64329148424243) (lf 14630469667))) (node (node (node (lf 11208417415) (lf 15704490090) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 14564368595) (lf 3211559)) (node (lf 792713258540826760) (lf 4094074931) (lf 6241869909) (lf 3342691)) (node (lf 119307280507017) (lf 11953940565911115726914) (lf 132506789404841) (lf 113259898847256)) (node (lf 2214846489) (lf 630859) (lf 68727329415253) (lf 113261912113206))) (node (node (lf 5033385995) (lf 11879686315) (lf 12617996333166656798742) (lf 3391803)) (node (lf 12013756563) (lf 170427993604118) (lf 121510263619740) (lf 3375473)) (node (lf 50029859659787) (lf 127007486189767) (lf 15839617226) (lf 113260167282716)) (node (lf 88521290514584) (lf 43435743043599) (lf 206716307144792) (lf 16107044931))) (node (node (lf 112711552966797) (lf 166029477363726) (lf 5973401625) (lf 3342661)) (node (lf 47832447000599) (lf 4094058539) (lf 1585318752055656480) (lf 3375485)) (node (lf 981871590588432522) (lf 860233) (lf 132507057627309) (lf 119857371365406)) (node (lf 1482921) (lf 598033) (lf 3129438) (lf 126458199326806)))) (node (node (node (node (lf 89070240874630) (lf 16241279077) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 133605361377491) (lf 3408159)) (node (lf 113810124955787) (lf 7717969971) (lf 12765570287955625000986) (lf 3391835)) (node (lf 100615985488019) (lf 1491102) (lf 127558852591782) (lf 126453501706256)) (node (lf 10551960966121102950414) (lf 129207314784459) (lf 1666395641519685682) (lf 15435874339))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 7181017131) (lf 14832836821) (lf 3440943)) (node (lf 1204243) (lf 12685058227) (lf 68725718605909) (lf 3539303)) (node (lf 6789122479188201341064) (lf 1745101) (lf 136905372803241) (lf 15369175064)) (node (lf 2214830105) (lf 893005) (lf 112434676543674628493180980) (lf 15369420854))) (node (node (lf 13624254603) (lf 12685025453) (lf 119311441649815) (lf 3350935)) (node (lf 86321931657363) (lf 101717107957911) (lf 778271) (lf 3424627)) (node (lf 85232590831888008332066826) (lf 127007083520135) (lf 15772237994) (lf 126454307012636)) (node (lf 352291) (lf 113813011087502) (lf 136904835801273) (lf 119860592590926))) (node (node (lf 17043571204103) (lf 401453) (lf 8120901705) (lf 3162443)) (node (lf 30238650327047) (lf 172627352502314) (lf 106994141370980030466244642) (lf 3539325)) (node (lf 121506572230797) (lf 15638143177) (lf 7584194609) (lf 128653464518686)) (node (lf 1876149) (lf 50033618231379) (lf 3260675) (lf 136353804124246)))) (node (node (node (node (lf 4764852231) (lf 1876092) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 1089990970954121427) (lf 3522847)) (node (lf 927828394254614662) (lf 133602945179827) (lf 121510733373595) (lf 3375457)) (node (lf 118209782210711) (lf 175925887369248) (lf 66527500755017) (lf 136349106503696)) (node (lf 10805829775) (lf 120410416439435) (lf 16376553650) (lf 16107044899))) (node (node (lf 110511187435657) (lf 7181000715) (lf 14832803989) (lf 3309875)) (node (lf 5570256915) (lf 12416622741) (lf 8389369885) (lf 3359083)) (node (lf 7969822190145161576584) (lf 1630279) (lf 9150666052578913616040) (lf 133051108442136)) (node (lf 2214797329) (lf 15906611405) (lf 134706483601589) (lf 133053121708086))) (node (node (lf 11476885643) (lf 15906349229) (lf 972895731106496662) (lf 3473729)) (node (lf 117108525703317) (lf 101717107974297) (lf 6376054863) (lf 3342709)) (node (lf 120407060603027) (lf 127008023044231) (lf 68726792478765) (lf 136349911810076)) (node (lf 1400995) (lf 647245) (lf 136904768684216) (lf 128656685744206))) (node (node (lf 43432789794827) (lf 7583703057) (lf 119311441764505) (lf 3490127)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 958565) (lf 3441023)) (node (lf 6936696433977169445004) (lf 1663051) (lf 16175169768) (lf 10604216350)) (node (lf 6912548903) (lf 50033618214931) (lf 3449251) (lf 126458467762266))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630748250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811120682653817520134) (lf 102158438020455122562727954) (lf 3211535)) (node (lf 5301854223) (lf 132503030800529) (lf 136903761928345) (lf 3342675)) (node (lf 118207768879251) (lf 8389107765) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 58829174300683) (lf 1990771) (lf 13825761358))) (node (node (node (lf 10134610055) (lf 15436054630) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 7852433491) (lf 3309861)) (node (lf 97316510998665) (lf 1089970077883973778) (lf 120960977551514) (lf 3539297)) (node (lf 1253401) (lf 811075) (lf 108807751488355205353373736) (lf 10939990040)) (node (lf 1318945) (lf 1053962173263995018) (lf 68727597867123) (lf 1015843))) (node (node (lf 2885804043) (lf 4094042157) (lf 47834326425623) (lf 3506487)) (node (lf 10403111059) (lf 1499191) (lf 995415378645057692) (lf 3309933)) (node (lf 2080595987) (lf 56630687883271) (lf 1630362445917274154) (lf 10940022812)) (node (lf 88521357631633) (lf 5302214727) (lf 66528306077785) (lf 14630469699))) (node (node (lf 112709673787531) (lf 3288653839) (lf 66526426882133) (lf 3227973)) (node (lf 17044108140551) (lf 136901614280857) (lf 6241853473) (lf 3539321)) (node (lf 981871590655615122) (lf 1646665) (lf 132507057873101) (lf 10603749406)) (node (lf 1417379) (lf 925773) (lf 1711436585663037500) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 15705350250) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 133605361361107) (lf 3162395)) (node (lf 87420906365063) (lf 3691421747) (lf 51133398278219) (lf 3490135)) (node (lf 100615582834823) (lf 8389107741) (lf 128108608413863) (lf 113259361976336)) (node (lf 17044242358287) (lf 120410416455883) (lf 63228563054643) (lf 14631067738))) (node (node (node (lf 13355901063) (lf 133057014022256) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 14832804051) (lf 3309863)) (node (lf 792721505079378060) (lf 7852171315) (lf 6241869901) (lf 3359079)) (node (lf 119309428007063) (lf 1679561) (lf 136904835915977) (lf 117657945423896)) (node (lf 2214846489) (lf 6241755211) (lf 68727597867093) (lf 117659958689846))) (node (node (lf 9597722763) (lf 12684992683) (lf 12617996332616565440534) (lf 3473723)) (node (lf 14161240211) (lf 1396146124410372118) (lf 778331) (lf 3457393)) (node (lf 6107160603) (lf 113812943986823) (lf 15839617194) (lf 117658213859356)) (node (lf 88521290481808) (lf 12322848423038629232654) (lf 206716307046488) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 166029477330958) (lf 66526426882121) (lf 3162439)) (node (lf 30238650327059) (lf 4094058523) (lf 63229100089443) (lf 3391869)) (node (lf 1286173) (lf 14564270279) (lf 1067481769849749676) (lf 10604027934)) (node (lf 1876137) (lf 925713) (lf 3162371) (lf 128657222615126)))) (node (node (node (node (lf 1105927) (lf 16242221170) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 120410953375891) (lf 3440927)) (node (lf 113810124955783) (lf 7717937171) (lf 12765570287955624935450) (lf 3490139)) (node (lf 118208171532435) (lf 4094042145) (lf 15503769766) (lf 128652524994576)) (node (lf 10551960965571011592206) (lf 120410282221707) (lf 1666395090623021106) (lf 15436374118))) (node (node (node (lf 92919001325703) (lf 16241361010) (lf 92919001325703) (lf 92919001325703)) (lf 7181017131) (lf 16443449557) (lf 3457327)) (node (lf 3422740499) (lf 12148170901) (lf 68725718605853) (lf 3211625)) (node (lf 7969714099905612644488) (lf 1876173) (lf 132506789159081) (lf 126454038577176)) (node (lf 2214830105) (lf 14832738507) (lf 112434676557187076642734132) (lf 126456051843126))) (node (node (lf 10403045515) (lf 11879686285) (lf 118211661586583) (lf 3375425)) (node (lf 99516339626131) (lf 12416639143) (lf 6376087639) (lf 3539315)) (node (lf 87421711769747) (lf 127008023109831) (lf 1941613) (lf 128653330300956)) (node (lf 417827) (lf 13893189774) (lf 136905574121688) (lf 13825253454))) (node (node (lf 2080514063) (lf 401449) (lf 5973286937) (lf 3293515)) (node (lf 47830836371463) (lf 172627352502298) (lf 827491) (lf 3359103)) (node (lf 121508719730843) (lf 14564270217) (lf 7584161841) (lf 131951999451166)) (node (lf 1026919682631073954) (lf 63227757764691) (lf 3293443) (lf 14362312790)))) (node (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 981902380739747986) (lf 3178789)) (node (lf 1187857) (lf 133602810945683) (lf 120410684874907) (lf 3408225)) (node (lf 118209782145159) (lf 21475229728) (lf 66527500754985) (lf 9664692240)) (node (lf 10671579287) (lf 129206509461643) (lf 134156727763122) (lf 16107462768))) (node (node (lf 900812294115631238) (lf 129204227498123) (lf 16443416725) (lf 3326259)) (node (lf 5570453523) (lf 16443187381) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 7969822190145161560200) (lf 47834058006599) (lf 1925227) (lf 136349643374616)) (node (lf 2214797329) (lf 14832738445) (lf 136905641074869) (lf 136351656640566))) (node (node (lf 13624369291) (lf 15906218125) (lf 118761685827734) (lf 3506497)) (node (lf 954862087250813074) (lf 136901614297269) (lf 6376054815) (lf 3252619)) (node (lf 120407060603019) (lf 963883583378350214) (lf 68727060930637) (lf 10469998620)) (node (lf 1466531) (lf 647241) (lf 68727329366109) (lf 131955220676686))) (node (node (lf 5301723147) (lf 7583703085) (lf 136903762043081) (lf 3342673)) (node (lf 84023517438318590189256710) (lf 499765) (lf 1908965) (lf 3473791)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 132506990739632) (lf 12214255651)) (node (lf 56628540153895) (lf 63227757748243) (lf 3482023) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 15435874405) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 120410953392339) (lf 3162391)) (node (lf 81605370651179753903570950) (lf 97318323159184) (lf 1117012018962530504) (lf 3359063)) (node (lf 87421443301511) (lf 8389107741) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 1302559) (lf 99739700883462732043010058) (lf 64329148555347) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 131957099724906) (lf 11208351879) (lf 11208351879)) (lf 12416524425) (lf 7852466261) (lf 3326245)) (node (lf 6493974569610265067656) (lf 1089971177395601554) (lf 120410617757850) (lf 3162467)) (node (lf 84122774184073) (lf 696393) (lf 136905372803303) (lf 100065759117336)) (node (lf 2214846493) (lf 1053962173398212746) (lf 66528306159701) (lf 1335420))) (node (node (lf 5033287691) (lf 7315267629) (lf 12617996333166656897094) (lf 3522871)) (node (lf 12013723795) (lf 170427993702438) (lf 121510666338460) (lf 3342701)) (node (lf 50029859659795) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 88521357598865) (lf 5302214671) (lf 1693419988130267224) (lf 15435874371))) (node (node (lf 95118293082253) (lf 2886000655) (lf 5973401673) (lf 3260741)) (node (lf 30238650343447) (lf 136901614182553) (lf 761889) (lf 3187075)) (node (lf 981871590655615114) (lf 598087) (lf 132507057873069) (lf 113260301500446)) (node (lf 1482915) (lf 630801) (lf 1711436585662906428) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 16107044965) (lf 1335435) (lf 1335435)) (lf 819747502366670982) (lf 120410819158163) (lf 3277083)) (node (lf 113809185431687) (lf 7717953587) (lf 51133398278171) (lf 3539287)) (node (lf 118207768879239) (lf 12685050028) (lf 15571148998) (lf 117657408552976)) (node (lf 10551960966121102983190) (lf 129206509478091) (lf 1666395641519816786) (lf 1335397))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 16443416787) (lf 3359023)) (node (lf 792721505079378056) (lf 7852236853) (lf 8389369947) (lf 3424615)) (node (lf 119307280490633) (lf 1745097) (lf 136904835915945) (lf 119856968712216)) (node (lf 2214846481) (lf 7315497035) (lf 68727597867061) (lf 119858981978166))) (node (node (lf 10403029131) (lf 11611234445) (lf 119311441748167) (lf 3506491)) (node (lf 14161436819) (lf 12416639155) (lf 778327) (lf 3482023)) (node (lf 6107127827) (lf 127008023060679) (lf 129758144315562) (lf 119857237147676)) (node (lf 1335331) (lf 113813078204559) (lf 136905641238745) (lf 1015875))) (node (node (lf 1171471) (lf 166029074677774) (lf 8120901717) (lf 3211591)) (node (lf 47830836371475) (lf 4093992987) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 88521223397525) (lf 15638012103) (lf 1080994217999302828) (lf 15369224222)) (node (lf 1482925) (lf 12396716463577138528272) (lf 3187075) (lf 131955757547606)))) (node (node (node (node (lf 1543626759) (lf 16643981413) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 133605092909203) (lf 3473695)) (node (lf 711647915559436422) (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 3244381)) (node (lf 118209782145171) (lf 21475328048) (lf 1908841) (lf 131951059927056)) (node (lf 10805829787) (lf 129206375243915) (lf 134706483585203) (lf 15704342563))) (node (node (node (lf 110511187370119) (lf 16644014200) (lf 110511187370119) (lf 110511187370119)) (lf 352267) (lf 14564368533) (lf 3522863)) (node (lf 5570224147) (lf 16443154611) (lf 8389369941) (lf 3309929)) (node (lf 7969822190145161576596) (lf 1876181) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 2214830097) (lf 15906480331) (lf 136905641320661) (lf 128655075131446))) (node (node (lf 11476787339) (lf 15906250925) (lf 118761685926086) (lf 3408193)) (node (lf 117108525670547) (lf 12282388631) (lf 6376087631) (lf 3277173)) (node (lf 87421711769739) (lf 118211393151111) (lf 68727060930667) (lf 131951865233436)) (node (lf 811043) (lf 13893157006) (lf 136905574121656) (lf 15369617486))) (node (node (lf 5301739535) (lf 401425) (lf 8120901657) (lf 3342667)) (node (lf 47832447049751) (lf 172627352436762) (lf 860261) (lf 3383707)) (node (lf 121506840682645) (lf 15638012041) (lf 1657386792527921200) (lf 133051511095326)) (node (lf 1368103) (lf 63228026200147) (lf 3326211) (lf 14630559834)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 1089988771796639890) (lf 3195173)) (node (lf 79724190736521) (lf 133602945163411) (lf 120960977617098) (lf 3440993)) (node (lf 7895918115861830975622) (lf 581699) (lf 66528037642313) (lf 85772107743256)) (node (lf 10671579279) (lf 129207314768011) (lf 134156727763122) (lf 16241279011))) (node (node (lf 900812294652502150) (lf 94569476931722) (lf 9003002018649834406036) (lf 3359031)) (node (lf 10403094675) (lf 12685058197) (lf 121510733455517) (lf 3457387)) (node (lf 1269787) (lf 56630687899719) (lf 59930565173323) (lf 10201563160)) (node (lf 270361) (lf 15906480269) (lf 1103514964915290292) (lf 12214829110))) (node (node (lf 13624500363) (lf 8707709976289488486540) (lf 118211594469526) (lf 3522881)) (node (lf 954862087519248530) (lf 101717107875993) (lf 6375989279) (lf 3375481)) (node (lf 120407194820755) (lf 1035941177416278150) (lf 68727060930605) (lf 10603487262)) (node (lf 434217) (lf 925775) (lf 68727329366077) (lf 133054732320846))) (node (node (lf 2080497671) (lf 3288670225) (lf 119311441666201) (lf 3162451)) (node (lf 84023517546404981246148614) (lf 499757) (lf 1941733) (lf 3506559)) (node (lf 8117414157133615939732) (lf 58829979623499) (lf 132506990739632) (lf 12215148598)) (node (lf 3691307015) (lf 63228026183699) (lf 3514795) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 133605092925651) (lf 3211543)) (node (lf 87420906365067) (lf 131953275011240) (lf 1117012018828214424) (lf 3408215)) (node (lf 100615985504407) (lf 8389107765) (lf 1612345848116068390) (lf 10939924496)) (node (lf 18144022454287) (lf 99740291179273090748661770) (lf 64329148555315) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 136355146301546) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 7852499029) (lf 3162407)) (node (lf 720655664502898824) (lf 1482805) (lf 1810525) (lf 3309923)) (node (lf 101715094462601) (lf 827477) (lf 132506789404873) (lf 10201096216)) (node (lf 2214846493) (lf 1679437) (lf 66528306159669) (lf 12214362166))) (node (node (lf 2885902347) (lf 7315365933) (lf 12617996333166656897046) (lf 3359035)) (node (lf 14161207443) (lf 170427993702422) (lf 121510666272924) (lf 3285391)) (node (lf 2080595979) (lf 118211393167559) (lf 130307900137643) (lf 10469531676)) (node (lf 88521223381137) (lf 5302181903) (lf 206716307144808) (lf 15704342595))) (node (node (lf 112710479126669) (lf 166029477363750) (lf 8120901719) (lf 3293509)) (node (lf 47830836387863) (lf 1116994424628740264) (lf 729121) (lf 3219847)) (node (lf 981870491076804746) (lf 729161) (lf 130307900154029) (lf 117658348077086)) (node (lf 1417385) (lf 925769) (lf 1711436585126035516) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 16108003440) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 133604958691475) (lf 3359007)) (node (lf 113810124972175) (lf 3691405331) (lf 12765570287955625001034) (lf 3359067)) (node (lf 118209782161559) (lf 1499295) (lf 15571148966) (lf 119856431841296)) (node (lf 10551960966121102983182) (lf 113813212455051) (lf 1666395641519816754) (lf 1876131))) (node (node (node (lf 7305658333200028598407) (lf 16107143280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 368683) (lf 14295916693) (lf 3408175)) (node (lf 792721505079361672) (lf 12416622771) (lf 6241869853) (lf 3457383)) (node (lf 119309428007061) (lf 1876169) (lf 136905372803273) (lf 10201374744)) (node (lf 270367) (lf 761933) (lf 112434528969722038816768052) (lf 12214640694))) (node (node (lf 11476770955) (lf 15906218155) (lf 119311441748119) (lf 3522875)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 778319) (lf 3391859)) (node (lf 6107127819) (lf 118210990497927) (lf 129758144315562) (lf 10469810204)) (node (lf 319523) (lf 13893189830) (lf 136905641238713) (lf 117661569302606))) (node (node (lf 17043571204107) (lf 1450033) (lf 5973385241) (lf 3342663)) (node (lf 47832446984211) (lf 3422904347) (lf 106994141352965631956762658) (lf 3441021)) (node (lf 86322065875085) (lf 13490512009) (lf 1974385) (lf 126454441230366)) (node (lf 1876141) (lf 1728595) (lf 3195139) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 1015909) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 133605361344659) (lf 3490079)) (node (lf 927820697673220230) (lf 100617462112403) (lf 121510733439179) (lf 3318163)) (node (lf 118208171532423) (lf 21475328032) (lf 66528037642343) (lf 133050571571216)) (node (lf 10805829783) (lf 129207314800843) (lf 16376553682) (lf 15704809578))) (node (node (lf 92919001391241) (lf 876587) (lf 16443482325) (lf 3162419)) (node (lf 3422773267) (lf 12685090997) (lf 8389369933) (lf 3342697)) (node (lf 7969822186296669536392) (lf 125358554317000) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 270365) (lf 13758980237) (lf 136905641320629) (lf 131953610063926))) (node (node (lf 13624270987) (lf 12684992653) (lf 118761685926038) (lf 3440961)) (node (lf 99516339658901) (lf 828762948696850582) (lf 6376087583) (lf 3309941)) (node (lf 120407194837147) (lf 127007486173319) (lf 68726792478797) (lf 133051376877596)) (node (lf 1368227) (lf 113813011087502) (lf 136905573990584) (lf 126457662455886))) (node (node (lf 2080497675) (lf 925745) (lf 136903762043093) (lf 3457359)) (node (lf 47832446984199) (lf 172626681348122) (lf 893029) (lf 3408255)) (node (lf 103914654638221) (lf 1044953874296258696) (lf 132507057856689) (lf 136350046027806)) (node (lf 3691323431) (lf 63228026216531) (lf 3350935) (lf 15369715802)))) (node (node (node (node (lf 11208302727) (lf 133056342933606) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 1089990970819895442) (lf 3227941)) (node (lf 97316511015053) (lf 819754100241744018) (lf 990912328639266970) (lf 3490145)) (node (lf 7896026202252887867526) (lf 614467) (lf 66528037642281) (lf 86871619387416)) (node (lf 10671546511) (lf 981897982156300426) (lf 16309174450) (lf 16241680498))) (node (node (lf 1138699) (lf 128654404575394) (lf 1761367) (lf 3408183)) (node (lf 12013707411) (lf 16443220149) (lf 121510733389981) (lf 3178861)) (node (lf 2080612379) (lf 56630687948871) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 270353) (lf 1062970472097464460) (lf 1117027413064843444) (lf 13825065027))) (node (node (lf 7453250302387237781643) (lf 3288686631) (lf 1777753) (lf 3547567)) (node (lf 1237015) (lf 136901614297257) (lf 778329) (lf 3424633)) (node (lf 120407194820747) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 10940039198)) (node (lf 10773348927599370633250) (lf 647185) (lf 68727329235005) (lf 136353267253326))) (node (node (lf 43432789794823) (lf 7583703081) (lf 136903762043033) (lf 3277139)) (node (lf 87421443301523) (lf 499741) (lf 2007269) (lf 3539327)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 16175169712) (lf 1335363)) (node (lf 6912663591) (lf 102157552558725185994768402) (lf 3547567) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a41bc41108a9 0x1aaa41cc82d07ba 0x1bd430746ab8dea 0x18c241dc6530c1f) (w 0xf4a318c6ad0dc2 0x1bd4329483d80aa 0x20b423a8736907f 0x210e0a5818c9083)) (q (w 0xc6c32ec5ff0cb9 0xc6c2fe865a908b 0x1b8436f48478c2e 0xf52425c6571093) (w 0x11f419b484d8046 0x214637a862c909f 0x1a7636f86e10d39 0x17a236fc5170b89))) (q (q (w 0x1b72429c6010de6 0x1bd437948558dea 0x21662f4869910af 0x140c42dc6ab0db9) (w 0x191a42ec5170dbe 0xfac38246478dea 0x1a5c311485f8ee6 0x218619481df0cce)) (q (w 0x1424357c5fb0d5d 0x215e42b86dc90c7 0x20fc31648658bd2 0x18f2433c31b0c5b) (w 0xe5c24e485590aa 0x21ae19c83ce90d3 0x14e2436c353079d 0x14c1e9486f843a)))) (q (q (q (w 0x21ce1c683d290e3 0xf5243ac5ff0c31 0x7fc1334877811a 0x21ee42886c890f3) (w 0xc6a43ec02507a9 0x1bf42f4487f84ee 0x17a42ff86fe9103 0x1b3430a46198c32)) (q (w 0x219c13348838c66 0x221617f875490cf 0x116a443c08f07a9 0x13343f14889821a) (w 0x52c0c7488b8996 0x1da2447c1af111b 0x9a2448c4cb09a2 0x1b9431b4893846e))) (q (q (w 0x18de0ef82950c36 0x16fa44ac3010629 0xabc14f48978576 0x226e32386529133) (w 0x176244ec31705e2 0x1bb434d489f88fe 0x1e1c00848a18dd6 0x229616e81309147)) (q (w 0x196c34fc6a10d3d 0x19de3668676914f 0x190233cc6a10cf1 0x1bb432a45f98bf2) (w 0x134c3b446418dd6 0x22ae37a868e9153 0x17f432648ad8d32 0x192637686488c9b))))) (q (q (q (q (w 0x193434948af8c22 0x1e2e3c580108c9b 0x42458c8ab0dd1 0x1be42f448b38f4a) (w 0x213e23c884e8df3 0x9ac45ac5fb0c65 0x24400848b78cb2 0x133c26687870f9e)) (q (w 0x59400581628f0f 0x1d9426d87ce82c7 0x137426c876682cb 0x1e3c008416582ca) (w 0x1fda45cc3370f1f 0x132c40147f78996 0x18f637a863c9177 0x172245ec8550591))) (q (q (w 0x18f432948bf9096 0xbca461c2c91183 0x17f432148c58512 0x1a2637086888c87) (w 0x1bd434246138c26 0x42463c6dd0d0b 0x1b3437d477d8efa 0x9ac319c5e90c66)) (q (w 0x18d62ff86349193 0x232e3d584670f75 0x185a466c6ed0dd5 0x11fc2eb45fd8bfa) (w 0x233e33083288c2f 0x1e9640c87a503e5 0x17de0ef85f70c49 0x1662312c0c70941)))) (q (q (q (w 0x114c1eb481989fe 0x229e453831891a3 0xc62469c41308ad 0x1bb434848d5916e) (w 0x208c292882e91af 0x236e1a983d491b3 0x185246ec34707a9 0x14943f448df8cee)) (q (w 0x22a43b348e18fda 0x136c26b87e29153 0xbfc3ad48a99152 0x20fc37948e38602) (w 0x42379c5e90632 0x13443b347838f06 0x13443b7483f899a 0x239e275877091cb))) (q (q (w 0x372474c4d10eea 0x13443b648eb8566 0x23be268875e91db 0x165a478c4bf02f5) (w 0x220c0c848f389fe 0x15a42bc48f584d6 0x23e6204845691ef 0x75c10748fb88f2)) (q (w 0x85c10e8580841f 0x1bf635086fc91fb 0x175247fc6190321 0x1602480c4fb09fe) (w 0x17ec365490386e2 0x92c12c854e8bf7 0x1ae637a86b88d97 0xd5c1ea46f58dba)))))) (q (q (q (q (q (w 0x241e28a8580920b 0x2426182823705e9 0xc6a485c2750635 0x15d245bc275116e) (w 0x1b84368487b90f6 0x24362a9857e8da3 0x1602487c5530af5 0xd541ea4911844e)) (q (w 0x79c0f682e69227 0x245e10f8284922b 0x23c0ff88b70e1d 0x1b426784cb0fa2) (w 0x179432083169233 0x22da48dc4b90616 0x6dc48d491d83fe 0x14fc35c86e89237))) (q (q (w 0xdde1138376923f 0x1b72490c6dd0b95 0x13f42b549238c8e 0x249e01583d4924b) (w 0x226e18b889b05e5 0x17aa45bc1bf116d 0xc30d89298dca 0x16942e4492b83be)) (q (w 0x24be23a85c8925b 0x1b3a498c5a30eed 0x9bc2bf46cf8dda 0x24d611b826c9267) (w 0x1de249bc3730075 0x18b418c49319262 0x9d4180862d84d2 0x17b42f580029273)))) (q (q (q (w 0x17b61cc83d28bd7 0x24ee16488550b95 0x1322317c6ed0c5d 0x246c3a4493d8856) (w 0x1f7248dc5a3099e 0x133c3d4493f899e 0x250e26787de9283 0x1f424a2c4cf0fc1)) (q (w 0xb224a3c4cb099e 0x17fc327494983fe 0x193e2a985e68bff 0x1ba24a5c1ff0a11) (w 0x16c2a8494d8c8e 0xe5c1e9494f80b2 0x15402b855092a3 0x255626687ce92a7))) (q (q (w 0x255e267888b072e 0x24824acc3eb0fb5 0x13443b249218a2e 0x22441cb895b899e) (w 0xa4417f889a92bb 0x257e268871e9137 0x1d824b0c3eb0ee5 0xa442c9496389a2)) (q (w 0x2556267895492cb 0xf3a477c8ef0021 0x23041634967868e 0x13443b84969862e) (w 0x1af636686bc92d7 0x1b362a182f50c96 0x18fc4b6c6ed0d75 0x133c3c1463f8a8a))))) (q (q (q (q (w 0x25c61a483d492df 0xbc24b9c4eb0a89 0x149c2bc49758bfe 0x18be31786ba92ef) (w 0x160235dc1ff0589 0x132c3fc497984de 0x25f626587fa92f7 0x19f24bfc4cf0fad)) (q (w 0x19c233ec6610dca 0xe1433086718dca 0x168c3f049818652 0x26161cb84a49307) (w 0x261e13b82750e29 0x116a4c4c5550bcd 0x1044252498b868e 0x1ab637086ac931b))) (q (q (w 0x141a370c87b04d5 0xcda318c2670c62 0xdac22b487b8862 0x14da4c8c35d131f) (w 0x264e2bc857f0446 0x12824cac35508b9 0x24ca4cbc3370862 0xecc25049338aa6)) (q (w 0x266e21583369333 0x174c2ec82bb0b79 0x175c1138534933b 0x247c2f3499f8ba6) (w 0x268635e8542923f 0x424d1c02307a1 0x1ba42f347238e46 0x24a433046018c02)))) (q (q (q (w 0x24aa330c3290006 0x16fa494c28b051e 0x78400849a5857e 0x174c27f899c83c3) (w 0x26a626787d8934f 0x131a453c8a709d1 0x2222262c4c50662 0x10dc2cb44c7909e)) (q (w 0x26ae20584a11113 0x11724d6c397079d 0x2664252498f931e 0x136c073818c9333) (w 0x26c63768610935f 0x215e2f488570b91 0x216427449b38b46 0x26d646b86f690b3))) (q (q (w 0x12b44dbc5e9091e 0xe0433049b98996 0x16c1d049bb86f6 0xc5a4dec4a1093a) (w 0x22fc18b430b8616 0x15ae1dc856a917f 0x180624786010d1d 0x114622984510879)) (q (w 0xf2347c5550a7d 0x8944dfc02106de 0x270e29285809383 0x1982348c9b10d21) (w 0x241a4d8c3f907e2 0xc6c2e589c584de 0x15e412a856a938f 0x4fc0c649c98b02))))))) (q (q (q (q (q (q (w 0xcdc202839e9397 0x273e1a9845c939b 0x21c24e8c4ad0925 0x89401d487180b6) (w 0x17d43288674844b 0xf4a33ac003070e 0x190c34549d38716 0x2756294850e8c87)) (q (w 0xf6c19449d7840e 0x18405349d98cd2 0x17a437e868a93b7 0x277630c88428dfb) (w 0x17a234dc69b09d1 0x12e442c49df8dee 0x278e256885893c3 0x17a437586ed0ded))) (q (q (w 0xca2376c5e10dd7 0xc409846698cd2 0x15b410489d48def 0x19042f349d583e6) (w 0xc040de831713cb 0x27a604883d693cf 0x1a2a4f5c08907a5 0x1bec2f4468b8d42)) (q (w 0x27b62ff86fe8df7 0xc2a4f7c5e905ee 0x197c322430b8cba 0x17a416386ff0c8b) (w 0x115401584568cbf 0x27ce0de885893e3 0x27d61e98027079d 0x268e4ca83551345)))) (q (q (q (w 0x11524fbc30505e5 0xd7a4fcc9f106ba 0x11124fdc3cf13ea 0x145c28149fd8dfa) (w 0x143c10c85d893ff 0x81c2874a018a5a 0xa642cc4a038a5a 0x198c1944a058b6e)) (q (w 0x143c016835a8cc7 0xd5c2894a078a1a 0x143443785129413 0x282e29285d290df) (w 0xbda506c83d0a9d 0xe344fd4a0f8296 0x16dc14c859a9423 0x28560a584929427))) (q (q (w 0x16fa333c6670651 0x285e2cb859f056a 0x148a432c8650b95 0x148e28185090426) (w 0x175a33ec67d0651 0x1a843494a198902 0x1a864f685e88d27 0xb1a4f6c5150a05)) (q (w 0x36421e4a1b81ea 0x1a8635082f2887b 0x152c2a4805d073d 0x28361cd8a0c943b) (w 0x26d62f489b50921 0x287e13785150af5 0x1152510c24b0479 0x14942bc4a2386a6))))) (q (q (q (q (w 0x23ae05f88ea944b 0x832151c1db0545 0x13fc2de420d83ae 0x8f60ec823c8b7b) (w 0xa9211fc1d9047d 0x76c15042a583b6 0xa7e0ed829e8543 0x16fa44bc4ff112d)) (q (w 0x13ec29a45bf89fe 0x14e627d85388a6b 0x14da2b6c4fd0ad9 0x76c44c453789f6) (w 0x269621b89a49133 0x1482510c1db1441 0x13e42d8452189ea 0xe2618f83888b63))) (q (q (w 0xe121c3c31f070d 0x13e42d94385863e 0x16be27c85ae8b67 0x158214ac1d30529) (w 0x13dc2af456189ee 0x100e19084028abf 0x10021ffc32107fd 0x73c10144018642)) (q (w 0xd1618e83448407 0x13b2277c1d509dd 0x75427844ed83aa 0x1e1e3c3883e89e3) (w 0x210a47dc10311f5 0x132c4e8484389ae 0x223e268888e93a3 0x19d231bc1d30c6d)))) (q (q (q (w 0x24644484675863e 0x26ee18f89ba9233 0x26c24f1c4cb13c5 0x244ea49b18642) (w 0x17ce2f9800293ab 0xa2fac5f50005 0x17c400145ef8bde 0x17c630d81de8007)) (q (w 0x77a30dc61d03bd 0x18840ef461d8c3e 0x77e31181de8c3f 0x17a2194c6650651) (w 0x1b9435245e98dfe 0x188e372866a8c43 0x182a302c6e50c09 0x1b94313460b8dca))) (q (q (w 0x17be37385ee8c4f 0x187230dc6e70c35 0x1b6c331461d8db6 0xe36380028cc7) (w 0xca230fc6c70c3d 0x1a5c33943298d8e 0x19ae34b86808ccb 0x199a2f9c6970be5)) (q (w 0x194431d46678d2e 0x17d632885f48c77 0x420ebc1d70021 0x73400841e583ca) (w 0x7660ec8010839b 0x420edc1db0021 0x1dfc00841e383c6 0x19ce3c680108ca3)))))) (q (q (q (q (q (w 0x42340c75f0021 0x1e7c00846978f26 0x1b1e3cd80108d4b 0x4236dc7430021) (w 0x1c1c00846e58f2e 0x2600481f28023 0x7ca006c00d03e5 0xc8c277400f801e)) (q (w 0x13b619184ec83e7 0x7ca277c32309e1 0x13cc27641f389e6 0x13be27984ee89db) (w 0x2752278c4ff1349 0x82c14f46e789fa 0x76c1ac841a8dff 0x14dc2c04707819a))) (q (q (w 0x1d0e492825503ce 0x5044fb475f9326 0xb4616888988eff 0x1e36006800903b5) (w 0x16623c9c2ff062d 0x15fa3cbc41b019a 0x146c430479b8772 0x214c329479f8a32)) (q (w 0x275618082f2934b 0xbfc4fbc13f05e5 0x28a61c589fa944f 0x2222515c645058d) (w 0x10b42cf48898856 0x237c0c74a2d8b32 0x9544924a2f8796 0x17d2518c5790b02)))) (q (q (q (w 0x28ce0c880f301da 0xf4a184c3090bed 0x22c42494a3586f2 0xc1425981410bce) (w 0x28de2da8a0a9163 0xc6251cc9a50635 0x31c20d4a3b93ca 0x28fe2fa86a8947b)) (q (w 0x632520c2150bed 0x212c2e546198c32 0xfbc2cd4a438636 0xa241f7859e948b) (w 0x29261448598948f 0x28ea525c5251391 0x15e42c0855304de 0xd6422e4a3b8a4a))) (q (q (w 0xff61fe89ba949b 0x18024ddc6eb0bc9 0xc5a527c55506fe 0x24342f34a51934a) (w 0x163429e85e094a7 0xc5a29ec8cd091e 0x16242f24a559076 0x2966127856c94af)) (q (w 0x111a52dc5490aa2 0x199c3614a5d81d2 0x91e12386c38abe 0x1ace30d86b30a41) (w 0x1a3a52fca3f09d9 0x168c27586df0dea 0x1b7e17f8a508d1f 0x156e2ae855b10c1))))) (q (q (q (q (w 0x15762fa866f0689 0x1172337c3ef08ad 0x19f420046f5804e 0x19f61bf89b68803) (w 0xc5a4dbc10908ad 0x31c20f4a61837a 0xd34531c45b08aa 0x157e360855e94cb)) (q (w 0xd34360c5270a19 0x29a61b6857894cf 0x116a535c10908b5 0x82c2894a6d869a) (w 0x43c22d4a6f86b2 0x29ce1a6851094e3 0x111422480b50805 0x29d60ab84a08807))) (q (q (w 0x12ee33186950975 0xffa331c3ef0b2d 0x2ee2c7858d0176 0x1a562b183910a91) (w 0x293253bc3b7014d 0x22842744a4d8236 0x8f253cc5e51143 0xdc1154a7b8496)) (q (w 0x144c1b6850e8457 0x29fe15f85be94fb 0x2a062a483b31439 0xc6a541c35908b5) (w 0x3440674a858ca6 0x128c065841c950f 0x2a2e1b88a309513 0x106a546c3010de5)))) (q (q (q (w 0x1112547c39f0016 0xfbc2224a91867e 0x156c13f83149527 0x179c2f285ad0b56) (w 0x29961968a648ab7 0x128a487c515121d 0x12f419b4a9586f2 0xee452c4a97897e)) (q (w 0x2a0a52cc5490aa2 0xd3c22d4a99822e 0x176e2ed853e9537 0x143c286802d0419) (w 0x2a7e22f85d6953b 0x28042ec82d31539 0x158c2bc42d38a1e 0xfec076844a9543))) (q (q (w 0x2a962b185489547 0xcda553c52f066d 0x8f2554c47b08ee 0x15242a8856700b2) (w 0x2ab6295850c9557 0x2abe286836b140d 0x2ac62418481066d 0x282c559c4371339)) (q (w 0x14bc4ce4ab58a4a 0x2a2424e4ab7865a 0x2ae618083169513 0xc6255dc1590941) (w 0x176c05d4abd8602 0x148e291833f0786 0x179a169c52505a5 0x1b442c645db8ae2)))))))) (q (q (q (q (q (q (q (w 0x87c2c0458d8df2 0x2b0628a8506957f 0x16f2561c2db0bad 0xb7c2ec4ac5857e) (w 0x2b1e01b813885bf 0x16f2142c2490509 0xff2564c53503d2 0xfdc54843f587ea)) (q (w 0x16dc56143fd8dfa 0x2a4620b859e8dfb 0x2b0e1dc83b50939 0x165a565c0650149) (w 0x18842f847978f2e 0xe341e74acd89de 0x123c1bc886a959f 0x21ae34288ab088a))) (q (q (w 0x27ea568c3530a19 0x21a2569c3cf06d6 0xe2c5444ad58852 0x2b5e127823c9513) (w 0x2b661aa884d08b5 0xe1a56dc08907ad 0xf3a1c3c8cf0ce2 0x11a452e4add8732)) (q (w 0x9fe13f85f694bb 0xe1a544c3311511 0x2a5c2514adf8092 0x111400e834495c3) (w 0xd1c5314345888e 0x20f42a84ae3865a 0x2b52573c39b15cb 0xd241e74ad58862)))) (q (q (q (w 0x2bae1cb886c95d3 0x1792552c38d1549 0x1a742744aed8b46 0x9ee13d827e8d3b) (w 0x7ee28d81fb0a09 0x64213fc589058d 0xfdc4354aef81ea 0x2bc6207833690d7)) (q (w 0x16ba579c3390a05 0xf5236bc6670dae 0xecc43d4af580da 0xab421286d695ef) (w 0x2bee1cd83d295f3 0x2bf620a811508ad 0x178257fc5b50b2d 0x15e257cc5e715f2))) (q (q (w 0x14944368b01876a 0xcdc2978a309607 0x2c1e20a8456960b 0x1212508c32b1421) (w 0x210a584c32b0662 0xed43a14b0b81ea 0x2c36158829e8e87 0x264a580cb011461)) (q (w 0x16842cd47438e86 0x2c461d9899a961f 0x140c589c5151461 0xf541e983390716) (w 0x2c5e20684a0962b 0x265258cc2390a89 0x2822426c355109a 0x82c2884a098416))))) (q (q (q (q (w 0x2c7620b8aba9637 0x288a58fc429083d 0x2c861a9845b018e 0x21ba591c2170a21) (w 0x1762592c50d06e2 0x2ab2593c52d05ca 0x23f42874aad8692 0x832595c5291653)) (q (w 0x15cc18d4b2d842e 0x214c42486530b96 0xd2c1ea45738df2 0x2cc61fb8446965f) (w 0x682535c84f14d5 0xfdc2224b3382a6 0x22fe2d188be966b 0x2cde1a3841508a9))) (q (q (w 0xbd2490c8531241 0x17fc17a464d8c9a 0xcdc1dc85789673 0x2cf621985bc9677) (w 0x2cfe1b882230a71 0x75a5a0c1410921 0x116a5a1c029018e 0xfac3844b4586aa)) (q (w 0x2d261ee87a8968f 0x1ee25a5c1530ef9 0xf342524b4d8b36 0x1c925a7c41308ba) (w 0x1eec46584750212 0x2d4e4d2889496a3 0x26541aa849b07ad 0x2d2e0aa8b4a96ab)))) (q (q (q (w 0x2d362d085a31699 0x17d25a3cb470f6d 0xc5a5abc143028e 0x9cc2f84b59860e) (w 0xbec18b4b5b84e2 0x9c413981de96bb 0x270411485d896bf 0x343be49c1937e)) (q (w 0x2cb25b0c7b1001e 0x245b04b2d804a 0x10cc214859696c3 0x2d96214841a96c7) (w 0x127233ac0450ce9 0x22fa5b3c4a30196 0x10a451e48bf8602 0x13a4456848e947b))) (q (q (w 0x2d863d88b60915b 0x29c0558221137d 0x9dc28b8a4296d3 0x172c42d85069487) (w 0x2f40c1485b8a2e 0xdc419b40bd82fe 0x5f412b806a96d7 0xd2419b406b82f6)) (q (w 0x4f40d9889a96db 0x56442688ee96df 0x126c1cc8b6f0e7e 0x256c1c5884f12be) (w 0x1344476883f1122 0x1b8c06f8a2a909b 0x1684477892f132a 0x167c2cb82890192)))))) (q (q (q (q (q (w 0x126c1cc884d0eea 0x213c4af8aa90eee 0x20fc448895b0716 0x20fa371c4d111da) (w 0xf4a426c95b10da 0x137c42e4095812a 0x137e3bb84eb1262 0x224242ec3050e7d)) (q (w 0x25344c44b6f893a 0x253609e83051212 0x12944a68a5912d5 0x2dbc2538a970e7e) (w 0x1dcc44888ed0ef2 0x25364ad883f12ce 0xf425b7c9eb12b5 0x22421e8c355011a))) (q (q (w 0x287c2814b71894a 0x22d435788e904d2 0x8dc484864b0b3e 0x25aa325c8e50a76) (w 0xcdc1dc864b1556 0x115c39f849d0862 0x4f406180c902b2 0xd1c036877916e2)) (q (w 0x25341e783d30672 0x21b444888ed0826 0x23ba325c83f12b6 0x20fc1e8864b16de) (w 0xd5443b464b92b6 0x2536554874290ef 0xd4c20980c308ae 0xe2c1ea834712ba)))) (q (q (q (w 0x20fc43b88ef11da 0x256c448864b0732 0x2c5418586b0943f 0x2a5c39f81b30617) (w 0x23a447d895f0942 0x25741c583371356 0x287c3bc835311ca 0x23bc20983d5068e)) (q (w 0x256c325839910ee 0x6ce4768891107e 0xc42497c6dd125d 0x6cc1e6845d022a) (w 0x20fc43b88ef0826 0x256c448864b0732 0x287e2cf87748367 0x20fc08a811b11dd))) (q (q (w 0x23ba5b9c96316df 0x1b8c5b94b7590ee 0xe6441f845508ba 0x1dd2371c95b1122) (w 0x115c2cf8aa909be 0x137e20980c30192 0x129c54b885d123d 0x137c4d588e90942)) (q (w 0x239447783370826 0xce41a98355068e 0xe2c1bc883f11da 0x15544ad88910732) (w 0x25ac0d987730ef2 0x287a48fc64b12ba 0x2aa406287770d1e 0x104c22a845d08be))))) (q (q (q (q (w 0x10444d58a16943f 0x1ddc23a868f0eea 0x287c5ba468f8ef2 0xe2c1bc883f11da) (w 0x25ac4ad88910732 0x6cc3b9864b12ba 0x2c9250fc91f0ef2 0x21dc4778b211552)) (q (w 0x2c864ad883f11da 0x247c5908a1f11c9 0x192c1c583990366 0x1d0a0d9c89112b6) (w 0x1154554864b9516 0x256c1e788ed107e 0x6cc38283eb0ee6 0xe2c1e748e58a02))) (q (q (w 0x22444ad88e5123f 0xd540d9809491cb 0x2564ad883f11ca 0x2dc250fcab30ba5) (w 0x25604a895b10e2 0x14043b9899f0d1d 0x10dc39f88e90616 0x126454b84311112)) (q (w 0xf341bc896b0ef2 0xcdc47d895f0376 0x23bc47683470716 0xd5444880950732) (w 0x1c144ad883f11ca 0x25343b941bb8366 0x128406184df08ae 0xce4280896b0376)))) (q (q (q (w 0x23bc47683470716 0xd5444880950732 0x2564ad883f11ca 0x267a0ddc2910b1d) (w 0x224a185c99d1592 0x9bc28186b10c6a 0xee44e4857f0a2a 0x21c41e984a300da)) (q (w 0xd1c4778337071e 0x25ac476833906aa 0x104447484050826 0x256c41f8891012a) (w 0x23bc3258ad88933 0xf3c1c58399160a 0x256c448883f11da 0x101420985010932))) (q (q (w 0x258441f8891012a 0x23ba04ac1b30e0a 0x256c41f835515ce 0x256c41f8413135a) (w 0x2b0c2a441b39122 0x30c22b8431066e 0x26b41a3887111de 0x6cc43489a3094a)) (q (w 0x20fc476809512ba 0x2c9204ac89112b6 0xe2c554833714ce 0x2543b7835311da) (w 0x224441f840512b6 0x11545a1845a8367 0x171445e89628933 0x1ddc49880df16de))))))) (q (q (q (q (q (q (w 0x117c0d98aa9139e 0x144c28a81f50932 0xd4c47687750a1a 0xe2c41f80950ede) (w 0x6ce4ad88910732 0x166c31e85a1125d 0x23bc0fa80c50592 0xf541b880230a22)) (q (w 0x257c2188963066e 0x128406f8b6f0eee 0x273c3718aa9109e 0xe640d98411106e) (w 0xd4c44888ed0716 0x20fc4ad80950ede 0x25604a876f109a 0x144c28a81f51275))) (q (q (w 0x134404a41b38a1a 0x137e58f845a812b 0xa7a325c0c503b5 0x167c2cb868f856a) (w 0xbfc46183168d63 0x20fe1b5835c8dc7 0x167a426c99108b9 0xad42cf48918822)) (q (w 0x167a45ec4110b2e 0x22f620888bd053e 0x265a461c5551289 0x44c3c548e59332) (w 0x87410648e9822e 0x24c476c50d0a26 0x251c1a9809507aa 0x23be04a830f1116)))) (q (q (q (w 0x23c38781bf1239 0xc3c3d683d500da 0x23c45b870e925f 0xed41e948b780da) (w 0x1384521493b9326 0x200445b893b0ffa 0xd1c0ff884f08fe 0x146c49544e188be)) (q (w 0x8d400a80b30516 0xb241628507045e 0x18f4355826704d6 0x7fc18d865310a2) (w 0x14dc11480ac916f 0x9d449dc5810e1e 0x216c3fe88b704de 0x1f0c3c487f51002))) (q (q (w 0xedc5b4485b83fe 0x22de13a870f07a6 0xa24148859f0ffd 0xc6c329863d058a) (w 0x246442d8aa9116e 0x1134270872d037a 0xc3c3d681ff08be 0x138649783470672)) (q (w 0x2cc1488a3f09dd 0x142411b8235002a 0x99c13582c9058a 0x194c428863d0d56) (w 0x1e2a42dc1ff0636 0x1444e0833711f6 0x15fc05580ad076a 0x9d43fe870f07a6))))) (q (q (q (q (w 0x246442d826f04ee 0xd5419c87c30f12 0x5543c548b7868e 0x4244db81a10196) (w 0x1c3c396874d011e 0x25360df81bd036e 0x9dc13a893b0ff9 0x22dc48c885b04de)) (q (w 0xd1c19c87c30f12 0x24bc1aa84e1129a 0x1fdc04a830f0f5a 0x23bc4bd888b128e) (w 0x22de0de872c89c3 0xc62477c23704cd 0x13820dac2ff036a 0x10a422d44e18996))) (q (q (w 0x241248cc355132a 0x263c472492f8126 0x2536209893b88ae 0x256e2a88ad70a91) (w 0x18b2317c62f0a85 0x2524aec23705fe 0x24744bf419d833a 0xe444e683710a22)) (q (w 0x8b411b89a90aa2 0x258649c87e092bf 0x117422d81bf12be 0x22c01280270e16) (w 0x1f5403684e1000a 0xc3c4a084cd0f9e 0x26a24afc4cf012a 0x6fc4b082370aa2)))) (q (q (q (w 0x21c02b80550e16 0x1b427084130f06 0x133c04a84cd0f9e 0x1f54270893b12be) (w 0x67426684cf0f9e 0x1c8a0cec095033e 0x144a3e7c72b0226 0x247434b895f86a6)) (q (w 0x1b43c3801103ae 0x254049808f0122 0x24760cf80948f0f 0x23c00881bf0f0d) (w 0x1df404a80910126 0x2540ce80930122 0x1faa3c3c095061e 0x24e411682370aa2))) (q (q (w 0x258603683cd0fe6 0x1ac3f5895d0e95 0x9d41e78497072e 0x1fca035c0c10e1a) (w 0xe5c3f582371272 0x247c0354939894a 0x1c340df893912c2 0x13843c3815d169e)) (q (w 0x23c048806d099a 0x1ae48e8095033a 0x22f435281b71135 0x24fa0cec77d0db6) (w 0x250444d8787917a 0x6745aa8749036e 0x55c09e830f099e 0x1ac27081a102be)))))) (q (q (q (q (q (w 0xe5c2a8419d812a 0xbd411682370fd6 0xbfc18b86530c8e 0x6744aa874b036e) (w 0x2540d0813d02ae 0x67603584cd09c2 0x228c4aa806b124d 0x133427089550bda)) (q (w 0x18fa44dc19d00d6 0x8dc35282c909d6 0x1b943be81ff117a 0x144c1bc83970d2e) (w 0xf5e2f681d707ae 0x6f43718a970db5 0x1a5c0ff819b0942 0xf5c1a9834708a6))) (q (q (w 0x133408487cf01be 0x45c2f681190efa 0x57c46884a48337 0x1e3c0cd43d78732) (w 0x1f820cdc11707ae 0xcda1ebc9690602 0xa443c3463f869a 0x250439481bd07ae)) (q (w 0x226c08c81090336 0x138404a819d01be 0x1fca0cdc06b099e 0xa444b4819d8602) (w 0x1cac0de859f0fde 0x3fc06280c70f56 0xc3c0d080df0226 0x254035819b02ba)))) (q (q (q (w 0x23b2035c4cd09c2 0x7e4495419b86a6 0x65404a43d78402 0x154c2a744e180d6) (w 0x65c04a46e386f2 0xc8c42d478780d6 0x1aac1ea83390a12 0x21440ff826703a2)) (q (w 0x1ac0d1831b0ca6 0x17b43be46ab84ee 0x132c3d68113022e 0x226e04a830f0d56) (w 0xf4c20983990ef9 0x1eb444d893b1226 0xc3c26586ab0f62 0x1642355c09509c2))) (q (q (w 0x18d4133489b8d9e 0x24760cb806a91a3 0x29f248fc2910589 0xe6419b869703ae) (w 0xf4c20284130716 0x201a49cc9131276 0x24e2403c4fb15a2 0x13840358807032e)) (q (w 0x1eb249cc6ab012a 0x236c4bd495d8996 0xf52355c6ab1272 0x132c3fe4939889a) (w 0x8dc137886692c3 0xe341da897d0afe 0x1ac0d1833707a6 0x25ec0ff86ab12c2))))) (q (q (q (q (w 0x263c187895d11b6 0x219e04a87f71272 0x16744b1c4cb0ffd 0x18f416282890522) (w 0xc0445d459d83fe 0x167432983171177 0x68c49c88670866 0x25ec187895d00d6)) (q (w 0xc5a2cec09511b6 0x258a433c06b0346 0x194c31e82c50522 0x7fc20388bb10ce) (w 0x9bc28a86309177 0x25f42bf8579046e 0xcdc1e9838d076a 0x116c19c83471176))) (q (q (w 0x25ec0ff859d08ae 0xc3c4ae87f711b6 0x16763558961012a 0x18c619184f31255) (w 0x25403581970b39 0x24e44c588b8832f 0x16763c7893b080a 0x13ec27e8579101d)) (q (w 0x274c2ce478f9276 0x244c3c784130bda 0x138435581970f0e 0x138626787d4832f) (w 0x17c1248549047d 0xcdc1dc83bb0afe 0x254035819509c2 0x29a41b8845a8b3b)))) (q (q (q (w 0xdb422d46ab8af2 0x279c3f0478786e2 0x133c2538a6b0e52 0x167435585530656) (w 0x65425184a5080a 0x251c270809500d6 0x216c4bf46ab832e 0x9bc3558339069a)) (q (w 0x68c2ce87870b02 0x1014251830f1282 0x251c0358195094a 0x25426787810f7e) (w 0x18f4162459d832e 0xbc18d81f50ca6 0x116c2c0837304de 0x26a2355c34f0f0e))) (q (q (w 0x7fc34a885111de 0x28ec55e897f0ca6 0x246c2bf894304de 0xcdc4a288e30772) (w 0x16744b786ab152e 0x68c26787db0522 0x263449f830f1282 0x129420284a3094e)) (q (w 0x138404a806b032a 0xbc22cec197128e 0x191c162825f84be 0xbfc18b86530c7a) (w 0x9d438581c30e92 0xe4c3c146ab8346 0x144c5338359066e 0x251c0fa81ff12fe))))))))) (q (q (q (q (q (q (q (q (w 0x2a1431e82c509c2 0x133c3ed82910d56 0xc3c4a081a30b3a 0x24ec208893f080a) (w 0x254035819509c2 0x21fa2cec197128e 0x230c4d446ab8346 0x1e0c1c985530a92)) (q (w 0x14541ac83370aea 0x25fc287851314fa 0x17ec16281f503fe 0x1aac32986590c7a) (w 0xc3c4a084cf0522 0x24ec208893f080a 0x251c035819509c2 0x65c04a859d04ee))) (q (q (w 0x133c0ae894c899f 0x65c2708947012a 0x20fa0cbc095123a 0x133e22e8457004e) (w 0x138601280270a25 0x117422b834d11c9 0x17ee3c383368b3b 0xcda31ec3cd12b5)) (q (w 0x9d455e46599206 0x2540cc81968d57 0x255c1e9419780d6 0x47a3c7c19712aa) (w 0x107208fc0050016 0x68c44e47f78856 0x20fe3f7819d0522 0x105c19b8b2f1145)))) (q (q (q (w 0xbc4144859f1356 0x20fc43386530c8e 0xe643c787eb046e 0x6643f383d30716) (w 0x25540ca830f0f56 0x25403581971116 0x1ae2668197033a 0xbc204ac5250a1d)) (q (w 0x1e2a0cac28b0606 0x174a0cbc0ff020a 0xdb41af419993da 0x1e3e1b5835e833b) (w 0x175a3f3c52f0af1 0x2dac2ea483f9132 0x33414f889903e2 0x216e5b185990b2e))) (q (q (w 0x219e2a583b50aa1 0x2b9c476844d06b5 0x7b411e488b800a 0x222c066829f113b) (w 0x7a419585630a6a 0x222e0668867053e 0x222c2a483950479 0xa7c44c81ed0baa)) (q (w 0x165c066885b10ce 0x20c382485b8b32 0x1cc385488b80ea 0x23fa445c88b0eca) (w 0x19c05748b98106 0x230e1ee87649177 0x23be3eb83dd1039 0x246e3b9813f0ea9))))) (q (q (q (q (w 0x1dca48ec5650a95 0x216c41f492b9186 0x20fe2cc8597019a 0x1f6c40e833f0795) (w 0x24e613b857490b7 0x15b449fc3310f2d 0x16452c85490946 0x25d42f4494180ba)) (q (w 0x1a024a2c3011287 0x3c3b68009001a 0xf8438249478eda 0x16645168896929b) (w 0x1a7634e85c8912f 0x106a4aaca7d06b5 0xf7c4ac49578856 0x12b4257875a92b3))) (q (q (w 0x25861ee87fc92bb 0x11d438e49638fa2 0x11d439649698eb2 0x1e1c29b496b9002) (w 0x17dc35481f292df 0x25ee20a884c92eb 0xe824bec3dd0e29 0x1ca21d0c4a51332)) (q (w 0x12e4401497f87ba 0x1f724aec95d0e9a 0x1e7c41149839306 0x13d42d185a70f46) (w 0x264627587b29317 0x265e1c0837b1361 0x1c2a4cec5a11489 0x1dc24acc95912fa)))) (q (q (q (w 0x93c4a3497d8aaa 0x26a60ad84a29347 0x2706044808d0d01 0x251a299c5331651) (w 0x4ca4e4c2810506 0x14942bd49cd8072 0x27b602d816093a7 0x176251dc6d10b25)) (q (w 0xdfc2494a3f957e 0x1a1e46686869487 0x107c531800706b9 0x175c5548b64948b) (w 0x20fc2cc80cd059a 0x77414a4a63876a 0x17cc31586390406 0xbc417a8017016e))) (q (q (w 0x2144323826704d2 0x77611b83150ca6 0x191c134804105e9 0x774329885190a2) (w 0x21420eec237062a 0x8dc2a04851846e 0x15241c688c2950b 0x16642da83370ee6)) (q (w 0x12b43b448c38eda 0xdc41b5850c9517 0xa7c005895a86e3 0x16dc4a38ab3840e) (w 0x1a0255fc5970b3e 0x250606685951282 0x2afc1f7806b13f9 0x15242b3876708be)))))) (q (q (q (q (q (w 0x1db45b18337071a 0x165c4a085989593 0x1734564850e9283 0x2d8c19b8aa51282) (w 0xd5c1a983390eda 0x28044a349418692 0x1a02564c5b71403 0x16640668ad995ce)) (q (w 0x25061ab89411592 0x1524340838d15e1 0x1db44a0824f0476 0x1a024a0c34906ae) (w 0x219c1cd8337081e 0xd5c3b689410aa2 0x14b428749418692 0x2afe55f89471593))) (q (q (w 0xcdc1c685490ace 0x25042cb85b50b6e 0x2b7a2b3c3490eda 0x123c248846308d6) (w 0x1ba434288ab088a 0x60439f84b30bc2 0x105c06587691152 0xfbc3b3876b0ec6)) (q (w 0x1e5c2d085bf057e 0x285c56c84170182 0x154c1dc83bd0ef2 0xcc41d3838d0a92) (w 0x1ddc1e0853b0eda 0x1cfc17c818088c7 0x19240a082f108d7 0x16402789df13de)))) (q (q (q (w 0x1a041cd8551045a 0x10bc20787691152 0x28b414488890816 0x14a4559850e8d0b) (w 0x154452d824f128e 0x248c2e249418a92 0x2a7439f85150efe 0x28840f3824d0302)) (q (w 0x251a3bfc289047a 0x119c3bf891d1656 0x60439f477f8736 0x15b4458825b04b2) (w 0x2a72458c7790aa6 0x152c11e81e70a72 0xa74064877f1162 0x25041bc839b0d02))) (q (q (w 0x10ec3b488a90ef2 0x165c43485a10b72 0xcdc4448a2d0d0a 0x1d9c2b3877708c6) (w 0x1db41a983570692 0x17411e43578672 0xe7c1988a1688c7 0x2a741b6835b0b3a)) (q (w 0x324062846303ce 0x1db400380cd053a 0x8f22b3c05d06ae 0x1c1c50b468583ce) (w 0x1743b6839f0662 0x60442e470786ae 0x27bc324813d05e2 0x251c126824b13be))))) (q (q (q (q (w 0x16e421d87790d0a 0xcdc444840b0b2e 0xd440b287070722 0x1db42b3868106b2) (w 0xa2402e822d06ae 0xd6c003841a8acf 0xd6420a86808d0b 0xcdc1c886848e0f)) (q (w 0x287420b86808eff 0x1c1c3bf832b06a2 0x1742b3859f145a 0x151e1ab876d0a8e) (w 0x2a3c20b839d0d01 0xd341a88a170acf 0x219c1ab876d065a 0x16741ad485d8a8e))) (q (q (w 0x167600380c9018a 0x281c0f3891d0a71 0x167434083590dce 0xe7420585970b72) (w 0xcdc516854b06ae 0x1db42a3886710ba 0x178c259846a8b3b 0x10ec42986e90bc2)) (q (w 0x101c2cb87790b42 0x14028805b06b6 0x16743b4839f09aa 0x154c42e83371112) (w 0x1db42a3854b10ce 0x2502235c3570eca 0x28b420385970b72 0xf743b945478662)))) (q (q (q (w 0x151c19b85630b3b 0x1d943b6800506b6 0x2176235854906ae 0x1db43838547142d) (w 0x1a1450b454788d6 0x1c7c25689e69153 0x1b9c15782b3026e 0x152412785530ef2)) (q (w 0x28b45b183310aa2 0xd6c010802b1152 0x1db43b4885d0a8e 0x1b9a015c46b06ae) (w 0xcc420585970b72 0x88c054894c8dcf 0x1a541de87730a72 0x138401086e7066e))) (q (q (w 0x1d943b68a0706b6 0x15442a4824f06ae 0x151a373c02b08d6 0xac373898d00b2) (w 0x2a2015c46b0aa2 0x9b4133888b04de 0xf842c087728a8f 0x151a1f0c0a90e0a)) (q (w 0x8b44a9804f0c66 0x5941b7846b0aa2 0x29f40fa834d06ae 0xae235895b0056) (w 0x15242a8824f1401 0xcac1b583510ace 0xac2db85b506ae 0x152429689a282cb))))))) (q (q (q (q (q (q (w 0xcdc3bf8a0710ce 0xd5c3b6870702ca 0x59601585b70b6a 0xac2a4824f157d) (w 0xb414e868088d7 0x24aa2a3c50f153a 0x219c23583b5144a 0x16d41ab876d066e)) (q (w 0x151a235c02b0b6e 0xdac2958a0103ce 0x16dc0b2859f08d6 0xa6441f41658056) (w 0x2d8c3bf446b8b32 0xa7c16685d712b6 0x11ac2cb8599019a 0x1c1c066868106a2))) (q (q (w 0x1db40b285970b32 0x165a0b2c02b06ae 0x15441ce876d14c6 0xac0b2823b0a96) (w 0x29f416785d886a3 0x16d419b836b0a56 0x251c11d886706a2 0x5943b682991406)) (q (w 0x16dc14f42cf8056 0xb3c01581650016 0xb3e01582cf107e 0x251c10b821b07c1) (w 0xd463b2824f009e 0x219c19b834d0acd 0x141ab876d0aa2 0xb3c516859f02ca)))) (q (q (q (w 0x254c1ab835087c3 0x14b4287805d0a92 0x5941f0823b128e 0xac16785990b6e) (w 0x158c29383368057 0x14e41958a5a82cb 0x166451685b702ca 0x152447689470532)) (q (w 0x1db4002805d0476 0xac2868513043a 0x22721a8cad7059f 0x14944614357859e) (w 0x10b42ca85bf0a56 0xac286835706a2 0xf8637f868086a3 0xd442cc452d819a))) (q (q (w 0x144c1ab82cf0a5a 0xa7447643518056 0xf8628983e1000e 0xd5c1f083510b3d) (w 0x16c2167c02b059e 0x9e437043518db2 0xe6c05487051116 0x143428a83e112a6)) (q (w 0x1544015851303ea 0x1664167854b0aa6 0x14e419683750b7e 0xac2868513043a) (w 0x96c12a81ed0ee6 0xb3c2a588670ada 0xf8402d88b084f3 0x102c217806b0ed2))))) (q (q (q (q (w 0x16d44448a2d0b2e 0x7b413c852b066e 0xac286876d0ada 0x15441bc88670a96) (w 0x3a40d94279859e 0x7c09b871f08ce 0x1d8428988ed0052 0xacc2cb84070ece)) (q (w 0x28b42dc8299055e 0x5943bb894716c6 0x1db413c8525123a 0xac2868513043a) (w 0x5a2015c2cf0a96 0x6f451c41b380b6 0x13ac43186fa84f3 0x165406682a2859f))) (q (q (w 0xdfc4144357856a 0x31416a868e87c3 0x2d8c20384570b2e 0xac3ba42d5945a) (w 0x151e29885808a5b 0x159e0d781bf0e09 0xb8c2cac0d70275 0x4143be468f9562)) (q (w 0x113c51e46e181fe 0x1bfe21b8ac48dcf 0x27022b5c4fd0ad5 0x41c3704707811e) (w 0x1dfe26b8a148dc3 0x2cc23c6c00f0f19 0x135c446485d89a6 0x218e1978ab689af)))) (q (q (q (w 0x2bba445c4db1545 0x1344440488d89b6 0x18c60ea8630913b 0x285a0b2c4fd02c9) (w 0xc8420048a991e6 0x1b5e27c86d68803 0xff21c3c31f070d 0x7c434743fd89aa)) (q (w 0x22c61958a288d1f 0x1e7a1ebc1cf07ad 0x16944c5479f89ea 0x136e26d8a329187) (w 0x2cd2266c4cd14b9 0x11ec571492389a6 0x19f626a867c9283 0x1bca269c4d310d5))) (q (q (w 0x16fc2cc486b85fe 0x8c37a4947945a 0x253625384a08deb 0x1c6a282c4eb0a09) (w 0x24924c5c7e107be 0x13f42bd49a38656 0xcfc411457b89f6 0xd7422d49c18fc2)) (q (w 0x14de4d1853693cf 0x268e2878a7d0a71 0x280641185171069 0x118e2a584630a91) (w 0x26c250ac093165d 0xafc2ea4a21867a 0x152c433856c9453 0x207c28b88309467)))))) (q (q (q (q (q (w 0x207e4aa85128a2f 0x25563f785a30fe5 0xf251ec39713e9 0x3c0eb4a5b86ea) (w 0x16f621685bc94bb 0x298e41785a31055 0xc2a547c5a30f75 0x10442cb430b886e)) (q (w 0x2ace20889f09547 0x3e255bc0e30be9 0x21ea55fc5ef0c0e 0x2b1622b845d06d6) (w 0x253229bc5370b01 0x1bac576494d87de 0x12444ce85e495af 0x214c34986e9133b))) (q (q (w 0xcfc3b24ad99102 0x1dd4015877095bf 0x175459e85d88057 0x2bbe14882c695c7) (w 0xd6c40f85330419 0x1744c6453391da 0x45c3e74af180b2 0x240ec47cf887e)) (q (w 0x243c14b21801e 0x1f563ea800f001a 0x135c594c13f0e99 0x18bc4494b31831e) (w 0x149454e462f846e 0x13ec27e8578966b 0x1b3611b86cc967b 0x27c2594c14b1651)))) (q (q (q (w 0x394395499b9336 0x8dc3da4b4f81ea 0x1c9407387aa96ab 0x23442f44b4f969e) (w 0x20825b2c1ff11a3 0x24ea5b5c7bb03fe 0x13745174b6f8822 0xcfc04183ca945f)) (q (w 0x2dce325845696e3 0xc62524c5a11491 0xa3c1654b7584ee 0x2de61de856c96ef) (w 0x5f40bc80670981 0x16bc31d86d896f7 0x2a7a2d7c2ab052a 0x13ec2e9463b8b42))) (q (q (w 0x7fc40d44ff89fe 0x2a7e13588930f6a 0x22525bec8951051 0x87c14349e593ca) (w 0x2e06005829e96ff 0x2ac0538221050d 0x193632684929707 0x2e1612d82550155)) (q (w 0x1ce0a58073031d 0x9142d185ad1599 0xc5a566c5e50bce 0x19744668acd09c6) (w 0x2982566c5e913be 0x12d43334b878cba 0xc1e18383089713 0xc2625b84b50cd1))))) (q (q (q (q (w 0x25d25c4c4b71711 0x80a4bac5a30b5a 0x5e1338269002e 0x12dc25a83dd1301) (w 0x23344c483e7095a 0x5e24c0c3190caa 0x189c00b4b8b80c2 0x25540dd40178be2)) (q (w 0xe644f541bb8fde 0x241604689048c4f 0x2d9a4aac6bd0a81 0x138440f4b8d872e) (w 0x2e4610b8a9c971f 0x17aa5c9c3991685 0x14942ea4b95828e 0x157e30e855e972f))) (q (q (w 0x18763f688e10b01 0x2942470cb390bd1 0x106a268c4d1035e 0x267259cc59f145a) (w 0x17a24cec8cd11ae 0xc6432e8b9980d6 0x17aa5cec26f1737 0x108c2d940f181e2)) (q (w 0x2e7e29785808b67 0x294a21ac4350305 0x2b944ad4ba1895a 0x8dc2774ae5872e) (w 0x5400e826d0a12 0x2d6c310860501f6 0xb2448f828b051e 0x1f8a302c1ff058a)))) (q (q (q (w 0x2b344d94ba19742 0x2e820ddc7ef0376 0x26e43f14acd95ca 0x6841bc83ef02ae) (w 0x22c082895b0d62 0x2b342998005000e 0x214c374853b0376 0x1fb4139826f0da2)) (q (w 0x68c13a870d04ee 0xc5c0db874b0e56 0x197453086050fd2 0x191437c86ad0602) (w 0x1fcc5a985e90c6a 0x1f943c2818500d6 0x6ee3d583110fe2 0x18840f9890d1509))) (q (q (w 0x25140ca829116b6 0x18140dd87eb046e 0x9bc13b8a610fda 0x19142ff86ad12da) (w 0x277c5a9865d0c6a 0x1e143f285e90df2 0x6143f983010f56 0x2ae20ddc06b0622)) (q (w 0x1c362f485338cba 0x1c340de860516a5 0x18d40c287850fca 0x1be435685e90c8a) (w 0x9dc30e46058fd2 0x9dc44a461d84de 0x140430e8b528e97 0x1ac0dd87f30c0a)))))))) (q (q (q (q (q (q (q (w 0xcda0ddc3110f56 0x18162bf89030772 0x2e5230ec1f70589 0x1eae2f887858286) (w 0x250a078c0eb01e1 0x16cc2c947e3846e 0x1b6427685b38b1e 0x1f962f885f70c42)) (q (w 0x77c27685a70b1d 0x126c2a846a78d4e 0x1f403b85f28fd3 0x1fc611782668fd7) (w 0x1812486cb4f0ecd 0x52c4ce46058862 0xc042684943895a 0x1d9a566c7f3133b))) (q (q (w 0x2b360dd8acd061e 0x250a5a9cb8916bd 0x1dfa462c14b118a 0x9cc133494386fe) (w 0x150a5cac63707ae 0x8dc2aa88511302 0x9dc18c86530d72 0x15a455346b98602)) (q (w 0xbc22b4c57f0b02 0x1940554851846e 0x29460358a509303 0x1ac5464aa78602) (w 0x228e08088a29743 0x28e243fc9a510fd 0x2e8e13b8a3980d6 0x171c2e584250b61)))) (q (q (q (w 0x15141d68560974b 0x9dc3794ba7950a 0x14ac24185d89753 0x25b42a2448385c2) (w 0x2a325d5c4eb13be 0x20c26b4bad84ee 0x2ec63f58b5e975f 0x2002548c29d1521)) (q (w 0x18b25d9c835095a 0x9f418d4bb584ea 0x2ede027818084fb 0x20925dcc4ad0bc9) (w 0xcfc4a54bbb87ba 0x2efe1418546977b 0x2f0612c825113a5 0xf6c1ec84610cc1))) (q (q (w 0xee1ba803a9787 0x1f824ddc4ad1375 0x2f1e4178bc587ba 0x10fc5a780e90e3d) (w 0x2f2e04181909793 0x2322590c00d1641 0xa0c3c648c983fe 0x12342234bcd8502)) (q (w 0x220442c86190d16 0x2f3e2988578891b 0x1c3a5e8c3dd1059 0x23aa5e9c71b095a) (w 0x2a2c3bc443b8876 0x1f0c33e87c691d7 0x2e42f54a8b8642 0x1ec1e28493091e))))) (q (q (q (q (w 0xa2435040b98102 0x100e1b2840297ab 0x23842fe826109ad 0x52c1808881151a) (w 0x13e427a85c497af 0x2f6e176826897b3 0x91a5eec5250bb1 0x91e2f085e50762)) (q (w 0x29a2f0c2811301 0xea4249498180ce 0x12ac4ef88d717bf 0x2f8e03280a697c3) (w 0x29a5f2c16f014d 0x2aa5f3c0610112 0xc1c1844be984a2 0x14003816897d7))) (q (q (w 0x2fbe033817a97db 0x2fc61df80bd0365 0x2fce25e80d902f5 0x1e0a5fac0d70261) (w 0x209a5fbc15b02b2 0xb745634bf9846e 0x3f630380fc958f 0x5fa303c3db0611)) (q (w 0xa443504bf197e2 0x2ff609280a697f7 0x2ffe0db81bf0e05 0x1242600c1010d01) (w 0x175a1fac49307ea 0x172a601c2e30b6e 0x10e40994c0588ce 0xcfc2844c078862)))) (q (q (q (w 0x1f642aa87da9813 0x120406c81349817 0x2400786c6981b 0x6dc3a44c0f801a) (w 0xa441fb85929823 0x20343e488609827 0xe44ed48618f32 0x20a425687fa93b7)) (q (w 0xc3412b817a982b 0xf641ed89b0982f 0x198260cc07b0102 0x2f843344c1b87e6) (w 0x1dc03e818b0bea 0x111405a8abe983b 0x28842244abf8892 0x14642e54a21888e))) (q (q (w 0x21642fa84a90cd2 0x1dc510818901da 0x214c36e846700fa 0x2f7a0c4c6f90d12) (w 0x6242558859030e 0x62623389df11ae 0x2c82507c237141d 0x268a510c2230492)) (q (w 0x1e3459c4bdf841a 0x1ddc09f8908983f 0xefa484c8350eb2 0x8dc41240a38146) (w 0x308e26b87789843 0x272a22cc45f08b1 0x13f42314c25834e 0x30a63748988984f)))))) (q (q (q (q (q (w 0x1c7a615c1bd0e6d 0x1232616c1af037a 0x307a246c46901ce 0x203c6074c1f801e) (w 0x1ca423a87de981f 0x1cf423a8834985f 0x1d2425c87e09863 0x1ce039871a8973)) (q (w 0x1d263e880750e1d 0x302e3f08c0b0bcd 0x200a619c39712b5 0x52c4014c239846) (w 0x25a66128968986b 0xf52612c3b50afd 0x2c9422d4c378112 0x242648488269873))) (q (q (w 0x20aa61dc15b093d 0x30e261ec82f1366 0x20a261cc353100e 0x2e4c4364c3f846e) (w 0x2c944378a2314ca 0x268c2808353100e 0x288e2808c38900f 0x260e45c898310ad)) (q (w 0x116a592cc3d1059 0x2452e4b9386a6 0x14544324a5d801a 0x20c0a587d09873) (w 0x121a61ec191031a 0x310622b845d06d6 0x1bb2621c02d041d 0x88c28746ed8aaa)))) (q (q (q (w 0x7642a84c45840e 0x1cdc23487ec988f 0x296e1148a5a88d3 0x1f3a12dc25b16f1) (w 0xb0c5e447cf8212 0x136626c8b7096f3 0x25d2361c4f70d85 0x13dc2af497583aa)) (q (w 0x24a60e989288abf 0x22e22b4c1ef0ad1 0x135405c44dd89ba 0x22e64a88b148173) (w 0x290a462c4cb1189 0x13e44ba4a4389aa 0x279618089e492eb 0x15a2302c57b0c09))) (q (q (w 0x132c4dd45698502 0xfd626a83f48997 0xc743e589230f81 0x1bd401384de89ab) (w 0x93e1278b2089bf 0x14f646b86cf0a79 0x15641f9828d0f3d 0x2a142c6858f0aae)) (q (w 0x1bec35e85a309d6 0x1dba3e0c6f90da2 0xa744f649bb95be 0x27b62cf84a1093a) (w 0x28024bcc52512f1 0x28ca56fc8651366 0x2b7c28b4b1584b2 0x14dc2bf451790ca))))) (q (q (q (q (w 0x145e28b8b248a6f 0x208a3f9c4670fe5 0xfac3894adf9242 0x288c10e88069643) (w 0x1272403cad112be 0xc144fb4a238822 0x19be22f866e93ef 0x10444f688891151)) (q (w 0x18a4000820293db 0x60e9861b0c6e 0x427984f71509 0x9b412182a90422) (w 0x8dc4498a0f05ea 0x1854324896d116a 0x1dc2000c14b0c22 0x119c3f646299126))) (q (q (w 0x7645194b25905a 0x2dc603280ae9467 0x4542cd84331881 0x2f2620a8afd053a) (w 0x2a2469c11511a5 0x99a0bbc0ad02ee 0xc3c616426784ee 0x2b7e5d68ade9893)) (q (w 0xebc25a85ad0f3d 0x27cc42b886504e2 0x20bc40e8737151a 0x312e56f87990f92) (w 0x2982626c4a710b1 0x313e41787370602 0x312a628c4370b35 0x9ea625c30f185a)))) (q (q (q (w 0x19a42718a8d16b2 0x194c37483e30ab6 0x1c84393830110a6 0x11c461888410e5e) (w 0x9ee625847508da 0x2e241838b5f0de5 0x1dca183c8590612 0x21fa184c1af061e)) (q (w 0xa345a943e389ce 0x16440d7831915da 0x298c41587730602 0x1e643e4880d105e) (w 0x115c1f7830f07c6 0x119c2388acd021e 0x1ba4367851708be 0x9ec42989df0ca6))) (q (q (w 0x1bce187876e8b23 0x1bca420c30f0ef1 0x1bce56f81af1242 0x2b82531c08915f5) (w 0x194c55c4adf82b6 0x20bc184870c9897 0xf8e1f183098de6 0x9141d681f910c1)) (q (w 0x16b42f38507112a 0x194c37486ad0b86 0x26e442986f90996 0xc0440e847108da) (w 0xf8c41787fd095a 0x116c1f784110672 0x119c566810f08ae 0x9ec2c8830908be))))))) (q (q (q (q (q (q (w 0x9ee0e38b8a83f3 0x3002184c10f1145 0x71c0984107820e 0x115c56643e381a2) (w 0x1c8a283c45f08ce 0x1c7a184c0c30612 0x164606f810f12d2 0x43c38f884312d5)) (q (w 0x71c0bc46f381be 0x6dc0d7873e8e3f 0x68c1878b8b1087 0x218615182b10566) (w 0x1dba451c1af0ec9 0x24dc0984969835e 0x6bc3404937826a 0x2e2e01c80a692d7))) (q (q (w 0x21fc4164c01838e 0x12b42ed4c5383f2 0x214c3748a8d0602 0x216433784908bb7) (w 0x1dda337c8810d26 0x7e462981af061e 0x26964d2890a83f3 0x107c196842913cd)) (q (w 0x74c0ea859293cf 0x3b419e86690bea 0xfdc42e892301e6 0x20f602e883c98a7) (w 0x230c18d8243062d 0x194c25588330f9a 0x21644f1886510ae 0x27a43bc48c390a6)))) (q (q (q (w 0x314c19c89c106f2 0x305441189231756 0x1b4401f8c3f1066 0x220434584d50df2) (w 0x21645ec84ab0952 0x2124566846713c6 0x21244e344d58df2 0x27a642986530df2)) (q (w 0x4643794c5383f2 0xcd4198875e8de7 0x141c3afc41f065a 0x135462984750de6) (w 0x7e400588810bfa 0x20cc4e0892289ab 0x22044f1868b15ce 0x213262acacd08ce))) (q (q (w 0x1bcc57389e793ce 0x22042fe89e908ea 0x135462a800b03f2 0x7440e989ee89ab) (w 0x1de40c48c2293d3 0x20a450787788313 0x278c2f485ff18ab 0x2ce4144830f08ce)) (q (w 0x31660058acd18af 0xc6e3338b5f0635 0x194c5ac89b906fa 0x52c3b5875d10a6) (w 0x12b44dc866f063e 0x27740598c1c86fb 0x1f3462a87791846 0x22042fe88170f46))))) (q (q (q (q (w 0x1dc2333c5e90bfe 0x12b41be866f0296 0x1bcc28383ef0cce 0x314c23a846d08e2) (w 0x316444085fd061e 0xea418d44d589aa 0x214c3298b591372 0x1dac3ae847108da)) (q (w 0x52c4dc831f061e 0x1bcc283866f07de 0x11d425688810bfa 0xc6e4f18467159a) (w 0x1e8c40b830f0311 0x298c3f041898f9a 0xc3c3bc8baf00e6 0xc6c26a88810bfa))) (q (q (w 0x1b7432989c680e7 0x1dc4498853c8637 0x12b4337814b0eea 0xfbc18789df0cce) (w 0x11c456686f30a0e 0x314c233847508da 0x208a1d4c8810bfa 0xdf43d241898312)) (q (w 0x7940f081e307de 0x1bcc57e85070dca 0x11b4238830f159a 0x314c22f846708ea) (w 0xea403988810bfa 0xdf623388c283c3 0x26e424a814b0ef1 0xfbc187895b06f2)))) (q (q (q (w 0x17f434986f30a0e 0x11d41be8acd1102 0xdf60f080731186 0x22044f185fd0311) (w 0x76c4a3418988ce 0x62456643a983ca 0x11f42b189928313 0x2bf45e488f3109e)) (q (w 0xdf41d48189082a 0x1ce03981f903c2 0x6263ff89b31005 0x17142f182450f3d) (w 0x168c1808a8d16b2 0x1ba436e8653096a 0x78642c83af10a6 0x2d6456b847116a5))) (q (q (w 0x194c18089b3151a 0x1f0c401837d90a6 0x1cc3ff87890fea 0xc1c335840289ab) (w 0x12d45ac827316be 0x194c2338859151a 0xc1e440868b10a6 0x1e243fa87c31006)) (q (w 0x200a201cacd0b06 0x1ce039853d8e1a 0x1d0a335c9b30d49 0xcd620e832d066a) (w 0x215c4c185df0ef1 0x214c329885914c2 0x1c9c390837c883b 0x43c20e873d0e72)))))) (q (q (q (q (q (w 0x214c36e8bd901be 0x28c427d85fa883b 0xcd4202830f083a 0x1cc00583930732) (w 0x2eac414433583f2 0x2d4a20ec9b3187e 0x1e444118abd16b2 0x20cc3ce830689f7)) (q (w 0xc741b284fb083a 0x194c42c8acd088a 0x1b745ec88810d16 0x19ac459441d90a6) (w 0xcd420e84130bf7 0x128425183ef06f2 0x1cc2448859094e 0xcfc4d987dc866b))) (q (q (w 0x270418e836509f6 0x128c1f78397088a 0x1a2c2538bd90942 0x220442c86530dba) (w 0x17ea20ecacd10a6 0x12842518413073a 0x1cc19a841d189a 0x107618085e4866b)) (q (w 0x163422d85c315e5 0x20a439e84eb021e 0xfbc55c88231066 0x214c329845f094a) (w 0x20a22e1c6f90d5a 0x208c4198c3f12e6 0x25b42e183790e1a 0x119c566847513be)))) (q (q (q (w 0x43c1ce87228b87 0x234c23a8507094a 0x17ee22f8467159a 0x312c39e8c011315) (w 0x13f426483d3066e 0x15242518953009e 0x1a5423a895b0aa2 0xdf4352466b90a6)) (q (w 0x22cc33981cd0ca2 0xdf41ce866a86fb 0x234c2e185fb080a 0xcd422f8467159a) (w 0x83a19ac1f900e6 0xdbc09b437d91fa 0xcfc27d45c386d6 0xc1a27dc31d159a))) (q (q (w 0x17ee18e89c10f02 0xe6445981cd060d 0xc741b284fb0bf6 0x1b743458bd9088a) (w 0x214c44088590ca6 0x104456684670912 0x128425183ef082e 0x17ee03983350b06)) (q (w 0x4642c884bd1151 0x17f4566841108ae 0x220422f846708ea 0x129c039833510b2) (w 0x9bc55e41198bf6 0x141c3798acc866b 0x6222c8c46708ea 0x32c3af41899186))))) (q (q (q (q (w 0x22042fe81890b22 0x1d4a0c4c11903f2 0x238411b8c3f13c2 0x4f40ad859191c6) (w 0x1a5c0e681e08bf7 0x78635288b30ca2 0x17ec0f081590b21 0x238c4704591827a)) (q (w 0x56c09e870d187e 0x22cc4ce86808cd7 0x2b34469866b061e 0x6242c8845f08ce) (w 0x238c18b41898232 0x7840ac88530ca6 0x7643f441e1929e 0x2b3418488d30a0e))) (q (q (w 0x78422f846708ea 0x4640c484d5129e 0x7861bf87d68313 0x100a184c5c306bd) (w 0x167a201cacd18ae 0x100c26ac0c90196 0x199a201c1890232 0x1bcc33784ad061e)) (q (w 0x46409e85e910ea 0x11b423a853d0806 0xc1a201cc5308e2 0x27a445986730ca2) (w 0x119c244813d0bf6 0x6242c18403159a 0x56c4f643078232 0xc1c448830f03b6)))) (q (q (q (w 0x4640c4840309aa 0xf6c27d8a92860f 0x129c25c8bd9093a 0x216442486890cba) (w 0x2b3423386f90bd2 0x25444fc440395f6 0x1274264832d0862 0x153c2b184030822)) (q (w 0x16c029805902b6 0xc1c0fc81190752 0x215a039c0730312 0x32c2cd85070b42) (w 0x46403980c90186 0x6f438040738312 0xc042654119837e 0x1da43ba87791262))) (q (q (w 0x626039830f035e 0xc1e2ac879f10c9 0x1b0c10082710fe1 0x1d9419f83db157e) (w 0xec4183877114c6 0x132c2f385ad0b56 0x1ba447587790602 0x18d437c868910a6)) (q (w 0x1da4233803f0bd2 0x2b340d7875d0ec6 0x48c2b3856f0586 0x2132183c969185a) (w 0x12441bc83ef13d6 0x2e521d8c4ad13a2 0xc0411b87e30ab2 0x123c1bc85488807)))))))))) (q (q (q (w 0x1dc4531884d07de 0x5342d685530806 0xc041d884cb0bce 0x1ba42c188eb0ef2) (w 0x235c2f4863510a6 0x1dac3b4803f13be 0xc1c08781af0ec6 0x30b40fc82c312d6)) (q (w 0xc3c183c9690ace 0x53c24a43b180e6 0x18241e7800306f2 0x1da43ae80f90eca) (w 0xce41a1833f035e 0x119c2228447063a 0x33c1f78415159a 0x2c414e810101a2))) (w 0x277c34488d70762 0x210c4b481230df2 0x1cc161830f185a 0xf98312)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,710612040883729943690815463438),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,50180425894264476946820392258879422498),(21,1040418382992457758),(29,1049431081818857606),(53,95),(57,74961887142613322434330656),(74,136905372786854),(81,71334740848004539675189385),(92,963221926042033299858917703695),(93,916177787583101432530488442964),(94,8117414157133615882380),(120,117570471175457090184601610),(124,614087780763781117068073443422),(126,118477903405421912725274630),(131,6752197464743073595422),(140,10201727009),(143,963870386017198219),(177,119857371906203),(178,8892398125847945208020),(187,6973661979718022447240),(196,614091407984119460654503370846),(202,1414199006162493482),(203,8043496572600890507354),(204,108208048433055081740124230),(205,1040449725315596422),(206,1049465171377447046),(217,981896329801457810),(218,175925081907217),(221,14362787926),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,282282671486174455608551800866),(239,14905419600110310195234),(240,8486430074260350001227),(241,95117554827398),(242,99515601338502),(249,194621209362531),(252,1117024664419754078),(253,13208413748962376736809),(257,10847144912192706764806),(262,100066833784966),(263,126455112851590),(274,900821639964467334),(277,70124486732194071539032209),(286,11544125578),(287,15704883371),(291,63140865388219903370051416335550316610),(295,1067478468093370536),(301,16108069005),(303,1414163271699013671),(307,166033839439910),(316,6308626457),(317,56825306493165181198278795),(318,175924612169745),(319,11437508310083813433366),(322,97318256050320),(330,11289920813158069854226),(335,100067639189650),(336,133053122248883),(337,133052988022930),(338,133053122240658),(359,4243233078744483151910),(360,101716839293074),(361,136905372786904),(362,16309215445),(367,1121523865061089449),(387,337600487951436928586505763115291852390433),(388,569517102945257196904988704902),(389,5050926655077383331691285249196232),(397,1855615545748684832),(404,14794739153262386675778),(410,175933739737120),(418,6937391252185562137352696987500616),(424,15053101674829869383732),(427,16443400371),(440,15503925449),(443,7969898772231695442056),(446,132506587553926),(450,12175256455500821782538),(451,262473514573395310948597170186),(452,12175328519691929477130),(464,8634062630277010899082),(468,1117026308049682566),(488,968387732895309959),(491,255045873673483131460744527882),(496,1053910488633172043),(497,55616380669045303061651592),(506,57491443542417847953778846112267059206),(510,4243215057748501389391),(511,12470404365078758055954),(512,282280555275775397087943393298),(526,208915598835804),(538,66498926925102680015872140),(541,134702188167317),(542,73752592536779443454320793),(552,73752592532275843088703636),(556,968389381894357081),(561,15839617196),(564,1080981568514555993),(565,1121530463943221429),(577,1121523314298642585),(582,3468397761254389964825),(588,972895730300936330),(605,2515266406971510306941989988876316),(610,14832844956),(611,8412683683694915035271),(613,68727262109756),(614,1540278906819895321),(615,8486470663288824971407),(616,491551),(617,124829228345221518832894039),(618,16308723859),(619,1288079523354763278),(620,12322888959833657655327),(621,8296213655892576140887563882840074),(622,43432857034774),(623,73148055835457595490033799),(624,15503319175),(630,194620672491619),(631,194621209395299),(632,136355885326525),(639,16711983320),(642,13208386729564038815782),(643,115458788237401),(651,74962330121229046781821016),(656,13282160193960348811304),(657,1247046469598402444111371694857565554346160134192789567782743683227720),(662,1058472916629209118),(665,29059162144),(666,1080992019110232232),(667,74962293200719305290121384),(668,1117024664621220008),(675,136905372336297),(685,517282369375258677201055587897399556145186),(686,2068998919981883390543564107759622),(687,277331515939561726010775109666),(688,13429788193594314162220),(691,10604380193),(692,1121528812594897041),(693,130307833176236),(694,131957301805228),(697,544997683627753504),(701,16175112368),(710,522480785271013458),(714,65288783476248604570755208),(718,131951999180830),(727,36272091640008663909163026),(728,13724936101522781667380),(729,921139219441970303187357696050),(734,134706416476340),(735,136355885252788),(749,563012082137260064),(752,8892109854235006476430),(756,3539038),(757,14351864145614343323654),(758,120410415939723),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,3449143),(766,3514655),(767,3547451),(768,309517654286876930768894509116),(770,132505983983792),(771,15053106169082238591042),(773,3186971),(775,3383583),(777,2810143),(779,1121530462063755417),(780,423355959239458838),(781,14499591230488700059682),(782,170427993702441),(783,14794739135668052885538),(784,3187043),(785,3187015),(786,990912324880752787),(787,120410415964299),(788,11142887349698013937678),(790,270242368740130830),(791,486447588594548750),(792,29922832695026112912244742),(793,2482270),(794,3547439),(795,282280554095039643588122443794),(797,136901546647641),(798,1058459725241376906),(799,8523422700980582056135),(800,3121473),(801,2810167),(802,3547447),(803,3383611),(804,3416379),(805,98416425255046),(806,28413151371721600210911258),(807,1711498158918041660),(812,8892357583554284716208),(814,3547457),(815,51680737902614),(816,2028448957264014187361744988487686),(817,16376553555),(818,3318091),(820,15052993570294320398402),(824,3187019),(825,80273610948709),(826,262466865186225991416331493382),(827,3481935),(828,3514703),(830,481935743771099215),(832,711649014735487006),(834,65894353330339971014918343),(835,3121495),(836,3449175),(837,3514711),(839,75263159357832243644145800),(840,2842911),(841,3514715),(842,132506923524301),(843,1035908187906162790),(845,1873549128207368224),(846,4464634535077707710496),(847,3514721),(848,51681073446938),(850,1089951383434608754),(851,549957784193497929607120731413282958934050),(853,175930249314321),(854,3449191),(855,3481959),(856,133604757127314),(857,2271889873848535090615370251567138),(860,4612194984015864283168),(861,170431214968882),(862,3481963),(864,132506654941382),(865,277331515939597768003812868140),(867,1080944184179867760),(869,129206173802669),(870,486447588594647066),(871,3416435),(872,3449203),(875,297140974714950986839901093940),(877,702641815480746012),(879,6308495389),(880,716156463526002742),(881,129204025663563),(882,1053922586415644778),(883,119861331779735),(885,3121246),(886,4612208498113751269468),(890,118211594018951),(891,55616491349509745386070151),(892,3440734),(893,3473502),(894,1121529912375042229),(895,134706416558269),(899,932325396946477086),(911,56825306493165181198278796),(913,684627416971264024),(932,981897978128842767),(933,21475860593),(958,819735405792378934),(959,1558296054712582175),(961,927821796849270862),(962,14351864145615215878150),(963,128107534688406),(965,981864992377716826),(966,1026919683100868776),(967,1035947225669755014),(969,21475098653),(971,1099011914372661460),(973,132505983885488),(978,98967590600828),(981,2028404384168011861222356397809670),(992,20771641890459904041835615415018471458),(999,968361341193633816),(1002,927840490828922958),(1009,58830180810802),(1010,4125806661722910743014263376384913609589063714),(1011,136905372827849),(1013,14942159955973921456143),(1017,117656066662489),(1019,1089992620221554834),(1027,9150675063626660503759),(1036,16309330098),(1039,1040449175492542598),(1051,1094495120471548102),(1052,136355549659256),(1053,2629919),(1054,13892935819),(1055,1121530463943221430),(1056,12281937950),(1057,10604478497),(1058,29058531360),(1059,19260637216),(1060,3449209),(1061,3088705),(1062,8486470663288824971398),(1063,1026940026482163865),(1064,172630506700850),(1065,3383390),(1066,3088695),(1067,66528238878808),(1068,51683221241888),(1069,6774919088359350094984720541106190),(1070,12618090910408166268950),(1071,131951999713310),(1072,599218293974999435340634218529),(1073,1121529364297220297),(1074,66527433572440),(1075,15772262570),(1076,1058466873409683663),(1077,51680267993117),(1078,127008023109834),(1079,9150666051479401988294),(1080,13892804747),(1081,129206509478030),(1082,3547423),(1083,118211392708743),(1084,1360143716006101034),(1085,1026942225639637192),(1086,113812742398087),(1087,7584071712),(1088,3506270),(1089,2482463),(1090,131951865233469),(1091,113812742332561),(1092,16309264597),(1093,12618090908207934595091),(1094,10551929453568162258958),(1095,157236269932558),(1096,133605361377458),(1097,166033436835854),(1098,21475860528),(1099,136355750813874),(1100,101717040849042),(1101,1878064824006098994),(1102,3506207),(1103,1121523864993988761),(1104,1715923141249400864),(1105,113260301500449),(1106,55314591967526261657600136),(1107,3468402265405652336672),(1108,136355751035090),(1109,3383643),(1110,28413151371729298268962848),(1111,2580767),(1112,1035948325181448397),(1113,80273610948732),(1114,3481903),(1115,119856968712225),(1116,108207753172554966517997666),(1117,7563957791726800871560),(1118,1094495120404168850),(1119,563016481593032736),(1120,2629943),(1122,126042102344546816096698399),(1123,3088727),(1124,463922442357047310),(1125,1117010367546597430),(1126,3416445),(1127,14315123807345938333762),(1128,51680268075046),(1129,986407080079843475),(1130,270242368471695374),(1131,3416411),(1132,1121524408642306150),(1133,127008023109774),(1134,118211393167502),(1135,2744607),(1136,51681073381402),(1137,1278013),(1138,8412701705241055789210),(1139,8633787858466026315806),(1140,8043748777478558138458),(1141,119857371389982),(1142,127006882054278),(1143,131956832059494),(1144,66196252509633430609363084),(1146,28411527819529241829228558),(1147,132506722082989),(1148,972895731307430035),(1149,118211795427475),(1151,423355959239426062),(1152,16711983288),(1153,132505715417264),(1154,127007485730951),(1155,16174678121),(1156,11585672299650651226232),(1157,21475098641),(1158,7896026205551489368087),(1159,132502963200105),(1160,132503567728809),(1161,118211392684167),(1162,136351858475181),(1163,101716705247376),(1164,968391031765778567),(1165,1080950782457413659),(1166,132506923147434),(1167,170432020275238),(1168,544997684231782488),(1169,12618090910408166268998),(1170,130307833036972),(1171,113809588076679),(1172,247607957162471252242194317318),(1173,131955221053470),(1174,1693419988063027285),(1175,127007485845639),(1176,1116979576859156510),(1177,16174129201),(1178,166033436753934),(1179,455612715245090992391564951686),(1180,202317723697256),(1181,8412701704141543784598),(1182,121510196510876),(1183,1099011914372661453),(1184,9187568539678377894089),(1185,12765628834750780792863),(1186,68725785378858),(1187,136355750772914),(1188,170431214968854),(1189,1612345298024710199),(1190,120406858768467),(1191,15771852939),(1192,129207314800782),(1193,15771754635),(1194,1914089222441812010),(1195,995415378779332754),(1196,16107815056),(1197,15772237962),(1198,14631010397),(1199,127008023109798),(1200,131956025802831),(1201,131956026753114),(1202,1666395090623021111),(1203,118211393175753),(1204,126454441230369),(1205,711649014735487009),(1206,3416427),(1207,9150634525731381903510),(1208,127007486189710),(1210,37783396502000237560561704),(1211,132506990731465),(1212,136905372786737),(1213,73450730012249808406995078),(1214,8633787863964255625246),(1215,113259899133976),(1216,7563885732482690171016),(1218,1058466323049865370),(1219,16107307057),(1220,14020088508102268911676),(1221,13825605756),(1222,1094495120404332698),(1223,118211594494102),(1224,8486321992267675230262),(1225,9150670557827942875336),(1226,968389382498336903),(1227,2028466291749516073564784185065478),(1228,120410617782426),(1229,68916926151810173283926151),(1230,1024031),(1231,75264635363109006095352008),(1232,1914089222441615402),(1233,1117024664486740134),(1234,6308495377),(1235,1121529363693240532),(1236,990912328102027403),(1237,133605361361050),(1238,129207314800838),(1239,10551929440923711389721),(1240,2028466291749516060052333485178886),(1241,563016481593081944),(1242,423388948615282714),(1243,972895731106177177),(1244,68725584314442),(1245,8486430102296889712670),(1246,8634067138824709456076),(1247,109412682498185),(1249,136905372786864),(1250,16174096433),(1252,8892141388778314014750),(1253,10551960966121103007766),(1254,65289410570967669760229521),(1255,1040449725517127830),(1257,1121528814205984944),(1258,172631714578458),(1259,132506654793897),(1260,15052993570294521757762),(1261,60754426100887966954143883),(1262,423388394899628054),(1263,3407966),(1265,68725584363552),(1266,68726725247024),(1267,599232500292500697545736077446),(1271,51680402292762),(1272,118761685926023),(1273,51683221241881),(1274,13893189767),(1275,1414199005826768925),(1276,8486475169637500305608),(1277,1035945575932575944),(1278,423386749323591750),(1279,13208413754460270772294),(1280,1117019159747502185),(1281,136904701305001),(1282,136905506611381),(1283,1044962121505947848),(1284,127007486042247),(1285,1121530463808970968),(1286,129758144356491),(1287,1414189112973738015),(1288,1058472370632253645),(1289,1121529911972389045),(1290,113812943659143),(1291,1117026313553215698),(1292,1121530461929537689),(1293,1396163716932059167),(1294,1062978719307120844),(1295,9187568547375831818456),(1296,1049464069583937707),(1297,1094495670428688586),(1298,136905372827879),(1299,172626681258013),(1300,1121523863249158325),(1301,238047958810646),(1302,16309199026),(1303,23879015370781403396653070),(1305,8855495595860815855750),(1306,13892698187),(1307,9187573055923462799573),(1308,393248),(1309,1896078671618916402),(1310,129207314800775),(1311,1121528813937426601),(1312,123616539322239865447612450),(1313,12765628834750780792858),(1314,4908912642396202648349303235002568),(1315,16308133939),(1316,16308412467),(1317,9187564044875917459677),(1318,1040449725516931207),(1319,2535581007247571375893920432644156),(1320,491552),(1321,14020610960294868123708),(1322,19260735520),(1323,114852565067372739238002739),(1324,131957167726794),(1325,128103306305670),(1326,1026919682631073959),(1327,262474119589653374185372729350),(1329,129206508986507),(1330,8929264583050610270409),(1331,132506655056073),(1332,132506990485703),(1333,8412683683694915084441),(1334,1040450275608436886),(1335,127008022913159),(1336,972895730301067417),(1337,1044962121573015718),(1338,990912328638914717),(1339,7564079388915934544008),(1340,37783211930971210739318816),(1341,12684976266),(1342,15503794342),(1343,136355885252797),(1344,1062978719508545742),(1345,1040450275608019079),(1346,199018853261410),(1347,63475173277808086433841299),(1348,8929215044004330725581),(1349,1053962165746786371),(1351,9150404784419448447030),(1352,133605361115283),(1354,120960977158219),(1355,1026942225773822109),(1356,1040450275608092807),(1357,972895730502123655),(1358,127558852460712),(1359,11142887389289425272846),(1360,132506923630797),(1361,134156727836887),(1362,132506923425997),(1363,1024032),(1364,1121521666105204940),(1365,129206375235739),(1366,136904701501641),(1367,1044962121707339982),(1368,1121521666105114777),(1369,1094495120471548039),(1370,75264561580636860640370904),(1371,1012654900665982928595003260938),(1372,21475860512),(1373,990912328638898323),(1374,175930249445408),(1375,3813555389741971526666017119122403945823158278),(1376,1612416766616059942),(1377,130306826453197),(1378,8412710711340798935190),(1379,65288746528717261354746001),(1380,136904701190310),(1381,53199119357155448965939336),(1382,1753174),(1383,129206509478086),(1384,127558852731087),(1385,1035947225669820618),(1386,1058466323519676623),(1387,4612231017210527318076),(1388,601692660903777071975251804186),(1389,932356186828841099),(1390,120410416398475),(1391,8412701696994047139979),(1392,8412701696994047139994),(1393,1121529363692978356),(1394,15772377295),(1395,15772278923),(1396,127007486197961),(1397,1058472920723677391),(1398,14020088512500852293692),(1399,170432020275222),(1400,1094495120404078731),(1402,13893156879),(1403,1026942225639629000),(1404,517249969341432039186687935647780430217282),(1405,129206508961931),(1407,136905506857170),(1408,132506856521931),(1409,9187564043225576104141),(1410,9187564044875716001996),(1411,1094493471136465043),(1412,136354006221005),(1413,10551947485560401297439),(1414,103916064104594),(1415,133604757094517),(1416,1026942225236975816),(1417,132506856292457),(1418,1080994218468941994),(1419,990912328840200339),(1420,1630361895557480459),(1421,1044962120432017543),(1422,1094495670428213395),(1423,1089990971155439762),(1424,128652525052010),(1425,1044962120431968425),(1426,1117024663345430617),(1427,1121523315305160857),(1428,119857236664347),(1429,16175128745),(1430,100067437764751),(1431,113812943519879),(1432,86446239585475344420036622),(1433,5903674262249538740366),(1434,1121528813870039208),(1435,8966090515553747280019),(1436,1094494570581213330),(1437,8892375604000712196296),(1438,1974501),(1439,1117024664621359281),(1440,12765570287955625000989),(1441,116009685147786),(1442,972895730904776839),(1443,131953610326070),(1444,113261912399926),(1445,6715331001493094449206),(1446,63475320946320323218677814),(1447,963870386016215063),(1448,9150404803113427607606),(1450,128655074705451),(1451,15089733908563597942790),(1452,175930249486368),(1453,1747451634491203618),(1454,21475270688),(1455,1819509228529131554),(1456,819754099772031030),(1457,16309231829),(1458,463922442357047338),(1459,120960977551507),(1460,7342524800849396482188),(1461,1117019163639873575),(1462,8523422699330979070151),(1463,8966144560948835467414),(1464,6494033124652764766344),(1465,7969961829223145488518),(1466,175929444237344),(1467,1396146123604934675),(1468,711652309847171095),(1469,539805937133561809179447034001),(1470,175937564786736),(1471,131953811923116),(1472,100067639189643),(1473,8855211862487154671756),(1474,1067448230181216398),(1475,29058629657),(1476,14942425704639981224002),(1477,7416311777693990502540),(1478,1058466873409659027),(1479,1040449175492542607),(1480,1044962119358226599),(1481,1040450275608486038),(1483,1121530463808970936),(1484,432),(1485,4026925088),(1486,11878760480),(1487,136905372541104),(1488,8389001248),(1489,925728),(1490,113652751979878864227467316),(1491,901329760961728956335556755498),(1492,62128715694112),(1493,4243233078744483184682),(1494,68727060807712),(1496,247607957051781775102520213519),(1497,136354072559709),(1498,270239069534035982),(1499,66497856824778177679360139),(1500,1711436585662898236),(1501,131957099675727),(1502,13208332681419566997559),(1503,136905372278929),(1504,1121528813870096557),(1505,2028461339989211299521756143894534),(1506,13825441905),(1507,16107815036),(1509,10551960991959693385750),(1510,8892357563211104788625),(1511,136905372827817),(1512,136355548954703),(1513,119856431865872),(1514,98412599410714),(1515,563001636574986271),(1516,206716307021912),(1517,1360120625791983630),(1518,1121528813870317752),(1519,9150666051476314718342),(1520,51683154042906),(1521,6383294111765278867592),(1522,48362825760364177378099336),(1523,7637672708777528352904),(1524,6973648470568407777420),(1525,309515236398254127625273671714),(1526,119857371897991),(1527,66498483964537087903039633),(1528,4787193425973100968204719336169612),(1529,66196547657538609962229900),(1530,55617266144289887205113992),(1531,8080601732130087682126),(1532,136355146301483),(1533,517965638221094938),(1534,48362678168397189192204428),(1535,10470162465),(1537,1121529912375025817),(1538,206716307046487),(1539,8154420235271450837128),(1540,13208332681419566997542),(1541,114856808354500720858873916),(1542,75263491412736369298186390),(1543,1080962878159519856),(1544,113260167282721),(1545,13651108582384393183287),(1546,128657491050589),(1547,66497893758800371213615252),(1548,30226503189645947121713167),(1549,156546505898354161178027518096747805097990),(1551,73450656238788712510881960),(1552,131957099724843),(1553,10552519481750370648078),(1554,132504910127280),(1555,15772459180),(1556,15200680128819680215100),(1557,131951596797985),(1558,10604445729),(1559,1117005967486820430),(1560,136349643407449),(1561,129207314800778),(1562,119855089180699),(1563,113812742217867),(1564,128101225578584),(1565,8117553796212875042955),(1566,86446239810655325788561430),(1567,15704490027),(1568,9150553451042148909206),(1569,126457193234599),(1570,127005875380393),(1571,1058456972905496710),(1572,12282167329),(1573,27649876000),(1575,175937967816816),(1576,1094496219781808306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2392705,get4 s2392705 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2392705 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1722183c30700e5 0x30c0658507161e 0x214c36e83070192 0x3e60c480f9061e) (w 0x2b820c4c1b70db5 0xc1e23e884f0726 0xce419f8add0ec9 0x14242c285c88687)) (q (w 0xd0c2228abf0402 0x1d743b1803f08ce 0xb644e443b1835e 0x83c4b782d70b02) (w 0x2b340878307158e 0x1b7434486ad0762 0x1db43ba88530df2 0xb0c4b58861035e))) (q (q (w 0x210c2b381a303f2 0xc3c4b48c2d0246 0x118a183c07301f2 0x12dc2a986c30482) (w 0x2b5c2f18771096a 0x171418085190f82 0x1d8c2b789310ef2 0x214c37486dd0eba)) (q (w 0xe2c24f43b188ce 0x234c42784a7109a 0xc045668ad70826 0x1db43ba87790762) (w 0x7e41838101035e 0x3e41878969185a 0xd0c4fe430780e6 0x10445668467035e)))) (q (q (q (w 0x1845f988a907de 0x210c2b38c2d0346 0x404543434392d2 0xd0c4b58417053a) (w 0xc3c4218c2d060e 0x25aa183c07301f2 0xc1c1a1c15b02b2 0x1cc07c830f1086)) (q (w 0x3e644484c080e7 0x306a183c1af0ed9 0xc0446243b187f6 0xa2442843fb8c92) (w 0x11b600384de8807 0x309a238c38d13e9 0x238c428447583de 0xa7420a859e893b))) (q (q (w 0x137e21781328973 0x2bea27dc15d162d 0x12644af45078122 0x2de4486451986a6) (w 0xc2e185899e8a7b 0x26f22c2c27704d5 0x6822c8c3310816 0x1aec40e45c38122)) (q (w 0x44c58345fb8f6e 0x199e0f18a328ca3 0x2aba31fc63f106d 0x2cf4582466b8a4a) (w 0x143c10b85468cdf 0x3722a3cb350a4a 0x1b6e09981390572 0x200a379c32314bd))))) (q (q (q (q (w 0x1c0641487e11486 0x1c36013802308b5 0x1da43b2867d0ee1 0x1ac0a584908e87) (w 0x1c2e0df870a8ebf 0x1c4a3b6c1bf0e1d 0x6bc2ce4713837e 0x1e7e0d787688b3b)) (q (w 0x20ba3e0c1af0ee1 0x9dc31747dd87ba 0x504182864c8fd3 0xbb44c4464d80d6) (w 0x1a4c37485431486 0x1bec44088530d7a 0x1cd23f8c06b0aaa 0x14cc3514861837a))) (q (q (w 0x30aa461c06b09d2 0x1ac42c48d387ba 0x1dca47ec59d11e7 0x2b62486c7fd1286) (w 0x5044a1c06b17aa 0x25ce180894292df 0x266c5c2808703c5 0x78e2bf83b9124a)) (q (w 0x2496195832d0981 0xdfc4288a47091d 0x260e03588ab0c8e 0x1944492857b03c5) (w 0x214c329831483c7 0x16dc505457b84de 0x26f61f7867c9337 0x15fa4e0c6510d61)))) (q (q (q (w 0x10ac26083b90af6 0x1ac180830f1382 0xfbc4db873c8af7 0x78c137867d04f2) (w 0x129c414898b0386 0x15ec3f08803098a 0xee454041e380d6 0xc3c4e0842b0982)) (q (w 0x18cc13641e383c6 0x10022bdc06b03fe 0x115a200c3db0aae 0x30b4188810f137a) (w 0x2a9c45184a70ee2 0x1e7c55381af03c6 0x3e22abc1e3154e 0x1b5a07cca810772))) (q (q (w 0x10941ec83db16b2 0x17a426589e30cba 0x3e42ab442580d6 0xf161e2877e8aaf) (w 0x5342d584010bcd 0x1d0c4a184cb119a 0x1dc43b5858313be 0xee44c9440180d6)) (q (w 0x235c1e28c228daf 0x200c2f489df10ea 0xb7a1e2c06b0ef2 0x6bc1e242df8a62) (w 0x78c3bc87e1094e 0xc0460541e38aae 0x155e1bf87f0878b 0x293a3a1c7550ea6)))))) (q (q (q (q (q (w 0x29242f247f180d6 0x26dc61549bd85e6 0x270633e855507de 0x209c2adc3db0ab5) (w 0x179c27b8795104a 0x1dcc4db8c4e938f 0x271c33e855507de 0xf1454583010bce)) (q (w 0x25cc32e88cd0296 0x129c03585e913be 0x25ba4e8c1e312c6 0x155c486496f860a) (w 0x243607c89d08aaf 0x277c32e88cd0ab5 0x1fd43e184a70bd2 0x1ac18087d10f12))) (q (q (w 0x10922adc8010ffa 0x179c2c188251382 0x109603589df119a 0x2a0c0d080870dc9) (w 0x176c0de87350212 0x19440e184250aaa 0x277c46683010bce 0x155c3b8442580d6)) (q (w 0x2a2c3a18959084a 0x52c46b88cd078a 0x25cc4ef896f027a 0x24342e081e3094e) (w 0x267a212c0f900d6 0x277c46685e50b42 0x1304199830100d6 0x249425389f90856)))) (q (q (q (w 0x10960f1890d084a 0x267a168c0c505a1 0x1924462455789fe 0x1dca3a1c6110bb7) (w 0x10944b1478992fa 0x78e0f18bc703c6 0x117c212cc390af1 0x243603587df118b)) (q (w 0x129c48686eb0789 0x78c21884c10772 0x2df2375c06b01f2 0x4240d0806d1126) (w 0xc04200490d8382 0x4f40a5890d0eee 0x17a44b9865d0c6a 0x2ee2200c06b087e))) (q (q (w 0x129c200496f8dd2 0x249424380f9098a 0x10c4302826f0dd6 0x25d42a2440183c6) (w 0xdfc11b8273105a 0x271c48685550ab2 0x18d409e85e50bce 0xc044b688cd0cba)) (q (w 0x277c2f48a8b12e6 0x100447e806b0a02 0x131422f84a70dd6 0x2494218848701f2) (w 0x2314400440183c6 0x10043e8896100d6 0x78c21884c10772 0xf140de88a08803))))) (q (q (q (q (w 0x30aa2f4c06b0e52 0x2eec46189831852 0x292c2f489610602 0x129c07c840108fe) (w 0x10c4260833308be 0x264c1e240f983c6 0xf1603589df119a 0x10064c9867d1775)) (q (w 0x1664043808b03b5 0x179409e85a10342 0x68c3cf876d137a 0x277c42c8649119a) (w 0x10541e284010602 0x117c45483ef0dce 0x105433343c580d6 0x133c043808b0dae))) (q (q (w 0x216409e870b0342 0xc0419984a71286 0x10060e0810900d6 0x1d9445183fb0d35) (w 0x100603584a70802 0x21c120823d0a9d 0xf6c0d087150d86 0x4f40df85ab0bce)) (q (w 0x216426587c9119a 0x14ec1ee89df1286 0x2f44180845f00d6 0x129c0e081091326) (w 0x1dca120c431090e 0x264c1ee89df07f6 0x117c200824100d6 0xecc1dc83a70666)))) (q (q (q (w 0x156a120c431090e 0x129c1e282411326 0xee41998925098a 0x3e40f184310982) (w 0x16642ff84028483 0x29e427485a10d46 0x1f64199c301037a 0x19f21e2c06b0e52)) (q (w 0x132c39a85a10cc6 0xf14180806b13e6 0x78c22f824108fe 0xccc3fd43c5894e) (w 0x117c25383c50e5a 0x1ac0f1824108fe 0x13a45c386a28667 0x1ac3948301037a))) (q (q (w 0x8b45b28724878b 0x18142a7830f04de 0x6f4469806b0e66 0xf1423f845f13c6) (w 0xccc253845f08fe 0xee41d980f90482 0x3e60f184310982 0x9bc30282770ff9)) (q (w 0x1cb40de8301114e 0x11fc22f84a701f2 0x3e603581e30482 0x11fc07c8c2d10b1) (w 0x78c22f84a70482 0x6ac3b940f980d6 0x1ac21288348483 0xee422f87e10fba))))))) (q (q (q (q (q (q (w 0x3e40f184310982 0x11fc4f9873c8667 0x78c199845f094e 0x131a07cc06b01f2) (w 0x1ac42941e3869e 0xf160db874c8667 0xfee035887f0fb5 0x115c35880c50b3d)) (q (w 0x34408181328803 0x109608d8a9a8807 0x1652243c2770629 0x1d52262c29f1132) (w 0x19045ba44cf836e 0x1c440ff87088ab7 0x16ae2158c508b2b 0x292a2f4c06b0c65))) (q (q (w 0x156c4c44633967a 0x10ac21889f88ab7 0x20740ff87b68cc7 0x1b5e03586f88d37) (w 0x1dda373c2890b3d 0x6bc3b046eb835e 0x1f7603589b48df3 0x3e44fc86631489)) (q (w 0x1a76035869c90a7 0x6420c6c06b0319 0x1ac222419180d6 0x13a603584e8888b) (w 0x64a0c7c06b031d 0x1ac249419380d6 0x124603584908927 0x1122247c06b091d)))) (q (q (q (w 0x1ac225444980d6 0x111e03584468897 0xf2a24ac06b0929 0x1ac47f43cb80d6) (w 0x21fe03588f490b3 0x26ca300c06b0c01 0x1ac4e548a180d6 0x197e035865e914f)) (q (w 0x277a42bc06b10ad 0x1ac44048c380d6 0x1bee03586fa9103 0x1862462c06b13dd) (w 0x1ac1a2461980d6 0x216e035885a868b 0x2d02469c06b1289 0x1ac16748f580d6))) (q (q (w 0x1636035858c859f 0x21aa13cc06b04f1 0x1ac598486b80d6 0x23fe0358ad691fb) (w 0x1f8a350c06b0d41 0x1ac5d647e380d6 0x24960358baa921b 0x2322468c06b11a1)) (q (w 0x1ac5f048c980d6 0x238603588e09287 0x12324a2c06b17ad 0x1ac5d4448d80d6) (w 0x25ce0358bfa92c3 0x145a490c06b1241 0x1ac376451780d6 0x219603588648ddb))))) (q (q (q (q (w 0x1ca4bac06b1879 0x1ac4d2407380d6 0x7e603581f892fb 0x27722b9c06b0ae5) (w 0x1ac5e5498380d6 0x1b7e03586de933f 0x1122035c06b1159 0x14f43b048ad8d16)) (q (w 0xb3444c453d969e 0x12ce259864c859b 0x112a317c37f0c5d 0x8c23646138c26) (w 0x2f7415d85bc88db 0x1840bd42bb9416 0x11bc23986688b7b 0x6d441d818e88e7))) (q (q (w 0x45447c464d827e 0x23e608d8b449077 0xd5e2eb835705ad 0x63a4d2c7870a69) (w 0x3842fa49b3827e 0x26f620989ce936b 0x81c29482dd0455 0x289412a89c28457)) (q (w 0xd5c10e89a48a53 0x11fc17084570bb2 0x77c17d8314843b 0x7f411782350be6) (w 0x18d4135826903ee 0x240c09949a58cba 0xc3415b83e29207 0x5ec0be8065013a)))) (q (q (q (w 0x129c52949c181a2 0xccc37488331382 0x9bc18982771056 0x6840368b99134a) (w 0x1f2c40880b102a6 0x1c5c18787b90f3a 0x1ce40db8757037e 0x6bc3ba81a3037a)) (q (w 0x22c04386a48f3b 0x5c60b880a68f73 0x15e442485151809 0x195c41881bb0f97) (w 0x2254558884f0aa6 0x29c137806713ca 0x12b44098133015a 0x2b20ddcbe51066))) (q (q (w 0xbe40c1806516fe 0x5c45f28131062a 0x20ac13b8b990cba 0x1a943ff80310376) (w 0x1ee40d0815502ae 0x6fc38b830f0f3a 0x6f439c81b70eae 0x5c60d181af0eea)) (q (w 0x6ee5cc865d0e95 0x21923a5c82b1066 0x20c42bc84670a2a 0x49c19b85d70772) (w 0x204c05380390252 0x195c2a987ca8f3b 0x175c418889513ca 0x2ac053826f024e)))))) (q (q (q (q (q (w 0x1bfc419879d0862 0x2ff40bd8179094e 0x1fbc03081550e96 0x41408487b90d4a) (w 0x1d5c38b817101fe 0x6dc0df87750e72 0x5c60d181af037a 0x124a32bc5fd1101)) (q (w 0x233446146a5932e 0x5ec09680ae8e2f 0x5540bd473980ce 0x7a429c474b80c2) (w 0x1dd61b9803c8eaf 0x26b23cec2371189 0x95c057436b86d6 0x1f2e46b84948f73))) (q (q (w 0x248a3f7c3f70fb9 0xfdc24a47ff8d16 0x1ee612887b89023 0xe7a348c6910929) (w 0x289450848138766 0x1eda415c7e7066e 0x25c0d04831861e 0x2706005839e935b)) (q (w 0x281a20cca450831 0x1a4426b49c78a4a 0xecc4fa46918296 0x273e0d489ae9397) (w 0xf2a4e8c68b0895 0x277633c81930886 0x112a44dc89b1185 0xf2624a81930792)))) (q (q (q (w 0x22924d0c9a10df5 0x13a2019c0330216 0x3440bd48a5895a 0x278615b8a2893bf) (w 0xa1e0f481ed050d 0x2db24f2c6bd0df5 0x27a61e983d50716 0x28e2359c2150d65)) (q (w 0x1ab436b49eb84de 0x26861bf89a093db 0x179a4f7c37f0929 0x11433049f38e2e) (w 0x23d43bf80b50842 0x63c00a86931286 0x4fc30c88810bfa 0x19a2210c8f306ce))) (q (q (w 0x2202330c46108ca 0x27f619f88ad915a 0x233a4f9c30113e5 0x14221f4c3e507d2) (w 0x2072503c4ef0402 0x6943c94a0b89d6 0xb6416e8c0e9423 0x45408d86c685bb)) (q (w 0x15164f285449453 0x1d3639f877f0e99 0x15aa3bfc14b0ff9 0xa44462456b84b2) (w 0x22be45789f693cb 0x230657788c11571 0x20ca415c5631055 0x77a0b8c171154e))))) (q (q (q (q (w 0x195c26b49f785f6 0x28ce32b818e9463 0xc5a521cc250945 0x291610882c505d2) (w 0x4da061c0c30c49 0x71c4e64625806a 0x78e19581e2939b 0x4c409a837310f5)) (q (w 0x291e04183ca90f7 0x184e07a86131119 0x24f6251893d0949 0x190618c86411771) (w 0x1a24479894d088d 0x1e242ba494d8dae 0x4722bac7730ef2 0x25fa3c4caa91562))) (q (q (w 0x10b420f497f837a 0x292e44283189493 0x291a527c277105d 0x190246fc99f11be) (w 0x1f6c3f087d104ee 0x52c000818e8c83 0xb6c2db8b968003 0x294e06481d885b7)) (q (w 0x229a52fc6890dad 0x310c43e48a7915e 0xc14401420f841e 0x235c17984930e9a) (w 0x2ca447e86110c92 0x1d7c2c48bb8860b 0x235c46682f30b13 0x135c0a586110c92)))) (q (q (q (w 0x2ac431244d7895a 0x119c274462585c2 0xcdc55484248e9b 0x2a401881c8884b) (w 0x13f412741c98156 0x41e0858106849f 0x1d2a115c2830455 0x2cf44c9474b8386)) (q (w 0x21f627f8a1e8ebf 0x1932331c32d0cc5 0x13d4359464d834a 0x1ce60e387388d67) (w 0xc2a1d8c3210761 0x6dc36f430b89fe 0x1ce2e0807289ff 0x18920f1c32f03c5))) (q (q (w 0x43c10e432f8216 0x145e2e08516843b 0x1aca06ec16d01b9 0x1b446d416d84e2) (w 0x1b7e03a87148c4b 0x223a168c2d10b35 0x28723a1c3010e86 0x28842bc488f8ada)) (q (w 0x22be43385630afe 0x5a40b1804d0305 0x264e60b817c82c7 0x1ff24f7c14b13dd) (w 0x8f250fc82f0e86 0x14c0b44a219702 0x20a41bf869094c3 0x1a463f087791006)))))))) (q (q (q (q (q (q (q (w 0x210a1f0c3e11005 0x108253cc1a302fe 0x2a44ac4421895e 0x287e50f8772895f) (w 0x1f82540c84f0805 0x20c3ed4a8b895a 0x40c0674a8d8ee6 0x58e0b1817c9527)) (q (w 0x1112545ca8b0fa1 0x1fdc2524a9b867e 0x1b42bd47f78946 0x15241278550955f) (w 0x2afe1cc8ade849f 0x2ac05481c7137d 0x2b5e1878566937f 0xbdc18082911065))) (q (q (w 0x29ec2a742f585ea 0x29ee2188b3a9067 0x111c3d980e90e65 0x139c2244ad99536) (w 0x2bce2b18bce95bf 0x167a235c5b708d5 0x27c41ce84570c96 0x4e22dbca230822)) (q (w 0x42c170803501ba 0x7140994035865e 0x11ac12740dd8062 0x181e30384e895f7) (w 0x117c2338ab31599 0x159c11b8bb49567 0x238c03687070e0a 0x2ad2383c7710972)))) (q (q (q (w 0xd5a57ec52514f6 0xb8422d84570a16 0xf0c247450b821e 0x4e415c8132891f) (w 0x27762fe89dc8573 0xefa582c23711c1 0x6b44224b0780ae 0x1d520d6c9870e2a)) (q (w 0x1bea0d2c773034a 0x27743e54b0f8cee 0x20c1bf88c31102 0xfbc37386a08f97) (w 0x1a4c0a088f505fe 0x6bc4a241419102 0xf5402b85188dcf 0xbfc52a451990da))) (q (q (w 0x23d64c680f885ff 0x25ea4eec1bf0e31 0x160c431497b800e 0x8d403d857a90c7) (w 0x2c5e0778b7694ab 0xcda415c3311055 0x11e422b4b29973e 0x126453e4b31880e)) (q (w 0x2dca24cc34d06e2 0x2cee2038a2d16c6 0x2d0619986531129 0x1ed238ec1b70e39) (w 0x8dc43c49919322 0x2b541b58336968b 0x2b5633c83ca86d7 0x2cd25a7c581130d))))) (q (q (q (q (w 0x274e04a89d3042e 0xcda01dc2290075 0x6821b8cb6306e2 0x5fa5a9c08b020a) (w 0x2c03080db057a 0x2d960a5849496c7 0x10a40994b6d87ee 0x249e011892696e7)) (q (w 0x175a5bbc9871471 0x4e409b81c70876 0x24fe1c5893e96f3 0x200c3bc814b1189) (w 0x722462cba1187e 0x9bc4c3808d0e72 0x1ee63dc830c8393 0x68c2b38a790062))) (q (q (w 0x17342bc81c9118a 0xed41db8bed127e 0xc3c4fa838b071a 0xb8416b82990512) (w 0xe344ad41c98216 0x71c4c388c4927f 0x4dc09c8a790876 0x14d40f38229061a)) (q (w 0x159c46241378512 0x4dc2bf826f179a 0xed41db8bed0512 0x24fc4fa832b0716) (w 0x7242ec85d71412 0x2404002830f0532 0x4de170810b05ae 0x15fc53c826f1189)))) (q (q (q (w 0x14d44fa83b5076e 0x11c45f6832b1412 0x7a415a82b10baa 0x1c09b82a31512) (w 0x42c16b8289061e 0x1b9c382413785c2 0x17f41f58c230e1e 0x1b40d18a1f1102)) (q (w 0xf5409c8b790942 0xd2c1ba852f006a 0xad415185b5066e 0x2ac42ec85d706ae) (w 0x24041878007026e 0xd6170810b05ae 0xdd419781750271 0xb8408583370992))) (q (q (w 0x17642eb84371562 0x240401a89cb1562 0x82c107403585c2 0x273a01ac035040a) (w 0xc3c5ad87730f0a 0x1f24406879916ba 0x17f432e82770e6e 0x4c4408b991472)) (q (w 0x5d6469882e826f 0x2b320e4c785135d 0x2d6a09bc035026e 0x1de439e87cd0392) (w 0x2ae417d88170f46 0x2b340098a511472 0x197444085fd006a 0x30d44d741c99732)))))) (q (q (q (q (q (w 0x19ba107c73d0ef2 0x31240e442a39162 0x1cf20e4c30f006a 0xad64018779091a) (w 0xcbe3b789450ff1 0xa244ae83050e0d 0x2fb406d82d702f6 0x2c7c2bc8a050ba2)) (q (w 0x2b3c1da83b71892 0x940e583790716 0x11ec588806d0126 0x21dc4fa8aa908fe) (w 0xd544ca89191226 0x2cf40e488f90236 0x7265bb80db800e 0x72443b80db026d))) (q (q (w 0xd423f88f881b7 0xf4201ac0db1892 0x2341aa84c714ee 0x68c18783070062) (w 0x4de16c8bf481b7 0xbc06c834b0909 0x241028033158e 0x210c183813717c6)) (q (w 0x23401880db061e 0x42c01a81a315ae 0x9741dc817e805f 0x10bc5b9403380d2) (w 0x36e08d899480d3 0x17a017c02f1891 0x21c41c78063107a 0x15c44f940638112)))) (q (q (q (w 0x89c4d1410b9742 0x8a429c41c98a1e 0x2c542a541cb86ea 0x2dbc0ae88bc840b) (w 0x2c34278859a84bb 0x55404381a085b3 0xd2e04788da860b 0xd5647684530d61)) (q (w 0x143a1abca5d0129 0x236c56643759722 0x115c16885d6871f 0xb4619b84070b6a) (w 0x27e21e8c531147d 0x10ee1968477080e 0x1002182c1c30609 0x2ce2200c5970b9a))) (q (q (w 0x1c43c244718532 0x19f2038c191031a 0x1eaa0c6c4b107e2 0x12a44ec448596ba) (w 0x12361ec847311e6 0x1252258c2731471 0x1a4c0a28619016a 0xbe452840b59102)) (q (w 0xfe407683c88993 0xfe64da84728793 0x2c8a239c3690d65 0x52c0c942238446) (w 0x13c62a9875e8327 0x230a1a9c3530a31 0x25fc39b453591ae 0x301439d85250a73))))) (q (q (q (q (w 0x1ccc2b8c5110a2a 0x1c1e27284928bab 0x1c3e470831311a1 0x12a625484ab119d) (w 0xf2c1bf8a07132d 0x139446786210172 0x1a4c35783db07b2 0xfc41fb88810df6)) (q (w 0x1c844408679067e 0x5c205cc72f0e4e 0xf6c27286b107ea 0x22c18781a1027a) (w 0x1cbc3908007022e 0x25221f8c3ef0346 0xc3c426872501be 0x191428083c107de))) (q (q (w 0x1cac1f88c2d1732 0x30b444086930172 0x193c39e40b98232 0xc4c11687350a9e) (w 0x9b41bc837f0916 0x8041a083cb04d6 0x18d437480b90102 0x22045cc83330cf2)) (q (w 0x8065b1874a8173 0x30b404381a316d1 0xd0638e811900c2 0x29c05582230ee9) (w 0x21c030834108aa 0x2e439983ef000a 0x30b40d181190e3a 0xdfc4ad87348447)))) (q (q (q (w 0x220433c83cb06f2 0x54c0d0806d0683 0x117419c83590e46 0x30b438e82230f9e) (w 0x2e439983ef0346 0x47e08f83048447 0x1cbc3908c190681 0xfc60fa82c88683)) (q (w 0xd0419c84430ae2 0x191405c87330782 0x1c9419986dd1732 0x1c74111811f0e56) (w 0x238205cc119185a 0x8d40a789a50626 0x12a4247422380f6 0x111400e833b0bd6))) (q (q (w 0x1a2c34984e7088e 0x88e5cc88810446 0x1f7219dc2910cbd 0x157a1a0c223029a) (w 0x9dc1fac27104e6 0x153c1168b41032a 0xde41bd87350aa6 0x26e433e89f30bfe)) (q (w 0x1cf425687211732 0x30b418787250172 0xb4655482d08173 0xdee1ea806716d1) (w 0x110e19b8347110d 0x1843e78b330e45 0x23c443887716d2 0x152c5c2856c8917))))))) (q (q (q (q (q (q (w 0x99c5a2822d0e6a 0x23c0d1856f04ee 0x123e39281ff185a 0x1cf42a984ad13e5) (w 0xf4c11e83a30a96 0xe8e1bd84890bc2 0x54c0d080df15bd 0x221c48283390e46)) (q (w 0x1ccc0d18c2d011e 0x47c1d18737091e 0x23c1bd848b0e56 0x22043458b990c6a) (w 0x1c7418780b90e52 0x2e60d18119185a 0x254439a85550e79 0xcdc54b84fa8747))) (q (q (w 0x221c493836d0e46 0x154c1d187370af2 0xde437d86bd0a86 0x1cd41e9837b046e) (w 0x1cc404789510342 0x47c05c872d02ae 0x464616871d061e 0xcfc2ea436d8346)) (q (w 0xfbc5a1844b0672 0x22521bdc0df0e52 0x27cc2a9857f04de 0xdec250873d094e) (w 0x220432e86dd0d16 0x30b40ab8b990666 0xa4412f891e86f7 0xe8e2a989f284bf)))) (q (q (q (w 0x2c74253857f0e7a 0x9bc189825f02e2 0x22c39180b1134a 0x19142ff81a100da) (w 0x1c9c3908b9906f6 0xc3c39281570e5e 0x1cb429c81a3185a 0xc3c395811f0172)) (q (w 0xdb408c8c2d0e3a 0x104c0458722823f 0x1cc43e7893b0342 0x1cdc52d858086db) (w 0x2d041378277014a 0x21c03080050e7a 0x1cb40ab811f06da 0x464616871d0172))) (q (q (w 0x22440b840a58346 0xdb61b885b6823f 0x1eda1bdc5db02e1 0x1652245c73701d2) (w 0x15fa247c69b07d6 0x167c0b844e78ad6 0x14e649482f089f7 0x15ae1f7858b09f5)) (q (w 0x5c20c9c0830325 0x6945cd457192f6 0x1ba452b458b910a 0x167e19986a10fba) (w 0x16de294899b06ad 0x1f422eac0831465 0x17542edc7e1128a 0xf6c0a789b08c9f))))) (q (q (q (q (w 0x1c8e0df80108e3b 0x1de2393c4e513e5 0x168c2c64729912a 0x52c4ea458d87ee) (w 0x5241c084948e57 0xf260a283c88703 0x16e650b85b90b2d 0x1cbe1cc8a971875)) (q (w 0x5c236fc6df0fb5 0xa640b844118822 0xa6e14d81708533 0x5c22ccc59902e1) (w 0x166c0b845978b2e 0x107e2c1841e8b37 0x5c2203c40702e1 0x103c0b8440b8816))) (q (q (w 0x105e20b8170881f 0xa9220ac41502e1 0x160c15042a58b06 0x16d62da81708543) (w 0x5c214ec29d02e1 0x160c4d34731931a 0x1cd64d581708e67 0x5c239dc8a902e1)) (q (w 0x28dc0b847759426 0x1f4644481708f57 0x2ad2444ca2d02e1 0x160c53248918b06) (w 0x20de41b81709153 0x5c23cbc79702e1 0x2cdc0b846fd8dfa 0x24062c18940918b)))) (q (q (q (w 0x5c245ec8bd02e1 0x160c43e483f907e 0x1bfe2c186fe90fb 0x5c244bc89702e1) (w 0x2a8c0b84919928e 0xb5616a81709283 0x5c2358c6b102e1 0x2dbc0b8494795e2)) (q (w 0x25fe502817092f7 0x145a4c6cb3902e1 0x160c40345178b06 0x12e625c8170900f) (w 0x11b24caca9102e1 0xea40b8446d8b06 0x266e2c189e68753 0x5c226ac4d502e1))) (q (q (w 0x16440b840f981f2 0x269e51181708b23 0x5c231fc63f02e1 0x160c18546518ca2) (w 0xaee2c182ba8617 0x10624d5cc1f02e1 0xb6c0b844198b06 0x26be2c18ae285b7)) (q (w 0x5c24d8c583163d 0x160c52448199032 0x272e57f8170936b 0x5c23fbc5830fed) (w 0x11ac0b848f591ea 0xbd62c182f488d7 0x5c24e7cab302e1 0x1d0c0b841418282)))))) (q (q (q (q (q (w 0x275657d81708e87 0x5c22c1c58315f9 0x9740b8447188e2 0xdc61b8817084bb) (w 0x5c216cc2d902e1 0x2cec0b8435586aa 0x279e598817093b3 0x5c221dc43b02e1)) (q (w 0x16ac0b844018802 0xb4616881708b57 0x5c21b6c36d02e1 0x300c0b845b78b6e) (w 0x5c62dc8170940b 0x2eda2dcc1c711e1 0x13ac4aa48f180b2 0xc042f149558df6))) (q (q (w 0x2144156889a940f 0x284e5cc85ff051a 0x2f605e816902fd 0x1eda05cc1bd0171) (w 0xa443ce4a178676 0x288e25388f2943f 0x13fc3a24a2d88be 0x28de0db8a509467)) (q (w 0x217251fc8a10f75 0x117c51f4a4994be 0x63c022881094af 0xd9425485eb0292) (w 0x292407680f311e6 0x11644086930bfa 0x28b20a4c12d014d 0x28e2516c761035e)))) (q (q (q (w 0x294433482fd1482 0xda442b85a50b4e 0x1c960de87249483 0x68405380610dc1) (w 0x297e0db874494b7 0x1be2532c1bf0e11 0x68c0988a898dc2 0x5bc52d86f89523)) (q (w 0x68c05380611522 0x22c3be4a5b94be 0x28b40bd4aa3810e 0x2a44043806100a6) (w 0x296c52f81a30276 0x2a4655186f8945b 0x297c52d8a2d01a2 0x1c7c15b87b8945b))) (q (q (w 0x68c37c812f02a6 0x29a3dcca2d14be 0x68c3dc86f91546 0x226644c8b4c8f73) (w 0x264c0be82b1019d 0x10c4214889902a6 0x4ac0d1812f0f7a 0x9bc3db865914be)) (q (w 0x215c3298315090e 0x1be43dd83010666 0x1ec43dc80671562 0x28b422f8a5f0f7a) (w 0x5bc5a9877c8257 0x68c370813301a2 0x1be452f80610256 0x5be128830c825f))))) (q (q (q (q (w 0x29c54480870df1 0x29a32cc12f0346 0x34454881a3025e 0x4ac0d186590266) (w 0xe4c1df412b94be 0x34412c83370efa 0x5ec0bf87ad01b2 0x68c3d884a7095a)) (q (w 0x5ea097ca5f0f7a 0x2a8c4bd80d101f2 0xbe447f86f90212 0x297c3de81a30f62) (w 0x1df402a80328cb3 0x5e406c80d1066e 0xce52f81a30f62 0x196643d86591611))) (q (q (w 0x344047813502f6 0xb9c37c8aa301fe 0x1ec40f6812f0066 0xce3dd8a5f0346) (w 0x23c07f86590269 0xadc25386f91546 0x2d8406b871f02f6 0x297c0d187b10066)) (q (w 0x2d2c37c40338f76 0xc401c8a5f0066 0x4ac04e80a1006e 0x15541bf87e88067) (w 0x1b2c2bf87b50f6e 0x1fc43da412f84b2 0xee41f787b70a92 0x4d443d80cf0c0a)))) (q (q (q (w 0x4bc5b082e30562 0x129c54b88130f5a 0x1ea438f817b0602 0x23c5a580ff01a2) (w 0xcc37c8aa3010e 0x297c3de81a30f62 0x1b401b80310072 0xce095809d0142)) (q (w 0x2d82050c2b705cd 0x2c342cd82bf17d2 0x2bb4343885c825f 0x1bfc2eb87bb16a2) (w 0x2a5c3d68957025e 0x2b343a58061094e 0x49408486e101fe 0x68406f8129024e))) (q (q (w 0x1ec417c86f91696 0xe452f87bd0346 0xcc09580370062 0x49413d86e0825f) (w 0x297c0d18b4b0342 0x4bc019812b0062 0xce3928a650df2 0xcc095caa70f79)) (q (w 0x9ee03688c8825f 0x175e2e3884b062d 0x2dc2302cb9d0f35 0x119c49042818502) (w 0x1a1e3228b988cb3 0x1152365c30f0065 0xdce0538b6906e6 0x292370c31304bd))))))))) (q (q (q (q (q (q (q (q (w 0x6dc3a846f9837a 0x1354062897a8dff 0x91a392c8bd023e 0x1ba427483dd08de) (w 0x2d9c3be42478d32 0xcac4fa87b1157e 0xe2e1c58a33097e 0x1eec5478b130b89)) (q (w 0x212422f87b11552 0x2d54492446f8dae 0x1ecc2378ad306f2 0x1ec41c5836b0f6a) (w 0x117c2a38a3e88df 0x1edc23787518f6e 0x241455d877c88df 0x10a439783eb0e12))) (q (q (w 0x129c51987b1066e 0x1cbe019845f11e6 0x255429f82390709 0x1cbc11cc7b31322) (w 0xdac3da85550912 0x19c4461896d0f62 0xebc25a83e7119e 0xf0422f803311e6)) (q (w 0x1ed21c2c7a70f5e 0x1edc33885550472 0xd8c556866f119e 0x1ea43d387af065a) (w 0xe1423742398f6a 0xebc3d4836b0472 0x12d43d888c312da 0x117c4f187ad11e6)))) (q (q (q (w 0x27ac4e142398066 0xc642588bea865b 0x1dec3d789c304de 0xccc32980330f4e) (w 0xfbc53a853c870b 0xe143d98ad913fa 0x8e41ee83db0f6e 0x129c51989e30f5a)) (q (w 0x1a2422f803311e6 0x2ac45548acd0dae 0x228211cc7bd0f62 0xfdc1a2438588be) (w 0x1eec54785c88a7b 0x2904432453f8f7a 0x12ac3d3877b0f5e 0x117c47982390f76))) (q (q (w 0x12ea255c7ad0066 0x295c496886506d2 0x28cc0b587a70f5e 0x23cc1d786d71092) (w 0x12243dd803308be 0x1ef20b5c2390956 0xe2c5a4423994ae 0x1ef44f187ad02d6)) (q (w 0x26421c5c45f0066 0x1eb40b586950ea2 0xcc22f87bd13c6 0x1eca255c38b0f6e) (w 0x17043da87510a46 0x1b5c36886ad0472 0x1ad425588c312da 0xf6c194867f1712))))) (q (q (q (q (w 0x1eb41c5846f0f52 0x23cc25a87af13c6 0xe9c3de803308be 0xefa11cc7a702d6) (w 0x19c11c83910ac6 0x11bc3d483df0e12 0x1eb4253838b0f6e 0xcc22f89e311e6)) (q (w 0x5ae3de816b1466 0x1b5a11cc2b10541 0xfdc26643298da2 0x2e6432e83148717) (w 0x271c3358862874f 0x1fbc2ef889a87bf 0x11be14883f712e6 0x1ec2255c7171311))) (q (q (w 0x2e6c1488307061e 0x11d440582770fc6 0x1e941808b3d101e 0xc1e0f781f103d6) (w 0xc0440c82890fc5 0x7bc0f881eb0f4a 0x8b42a54475860e 0x202c40c828911a6)) (q (w 0x1e9427e830708ea 0x7ae0f781f103d6 0x25aa0f7c2e1113d 0x25f20f8c5670112) (w 0x11d63828307837e 0x1a242258339186d 0x11d43b383ef0dae 0x472225c10701be)))) (q (q (q (w 0x476063844b124e 0x1a042298c3708e9 0x31c08e844f11f2 0x37c57a8858823b) (w 0x4740d7811d0897 0x14402d817a823b 0x13364e8888088eb 0x133227ec1c70b79)) (q (w 0x148e56683ef0672 0x148a2aac9870631 0x474291c45301be 0x31c4938120823b) (w 0x1fcc41a4121823a 0x48422983d48b7b 0x2e6432289488cd7 0x4743b080df0ede))) (q (q (w 0x484229844f0a32 0x68c23a8842823b 0x1b5c1488a3a88eb 0x1466372869709d6) (w 0x48408e84530895 0x19ac01181f0823b 0x1dca011c11d018e 0x23b428c411d9746)) (q (w 0xf52090c77d0b32 0x8e011819f0a46 0x35c2df84c50b35 0x5fc0bc8439024a) (w 0x10e620f80f8833f 0x171c2e585a30b79 0xcc425f84388897 0x13160f588ae88a7)))))) (q (q (q (q (q (w 0x213a19bc1eb066d 0x7ac263452383d6 0x3e0f5800e898f 0x22006c1eb0019) (w 0x7ac448400983d6 0x171e0f58aa88b7f 0x2ac2335c1eb152d 0x7ac437467183d6)) (q (w 0x1cbe0f5893a8d6b 0x1e323a8c1eb14d5 0x7ac472477b83d6 0x1ea60f58af68f1b) (w 0x25ea3d8c1eb1589 0x7ac57047b983d6 0x1fc60f58bcc8fd3 0x26aa31fc1eb0c7d))) (q (q (w 0x7ac43d47f383d6 0x203e0f589e89017 0x1e2240cc1eb14b9 0x7ac212478983d6) (w 0x213e0f58b28884b 0x2afa42ec1eb14f5 0x7ac415486f83d6 0x160e0f585829057)) (q (w 0xdc212ec1eb04b9 0x7ac1ab437183d6 0xdae0f5836a86af 0xb421b6c1eb06d9) (w 0x7ac0b842d183d6 0x16de0f585b682e3 0x2a02221c1eb0885 0x7ac392487b83d6)))) (q (q (q (w 0x14de488853683d7 0x265c1e180f70891 0x13941ed87dd0926 0xf0e44086930d16) (w 0xc8c18f82370a89 0x2c0c2e383528e4b 0x19ac0ac817c9123 0xc8419189649133)) (q (w 0x22be5878a46913f 0x22f6190831f16c9 0xdb2194c329113d 0x1a544a08337086e) (w 0xc74457436d94ce 0x12cc3a3489f863e 0x1f4439a81810f86 0xcdc14f80bf0192))) (q (q (w 0x93426289190f9a 0x118c11681ed0496 0xc7c2a5897713a6 0x32639287c70586) (w 0x159448c8b2b0ef5 0x1f0c25686008303 0x5c454e81650816 0xc04169818103d2)) (q (w 0x154c2b187cd06e2 0xb0c190831f0192 0x32619487250f8e 0xc740ff89ed0a11) (w 0x32606487c50646 0x32606483dd0f91 0x2b943e689b90f85 0x3243df8321063e))))) (q (q (q (q (w 0x22f2064c7250f8e 0xc3c3d341658a6a 0x2b943df41718192 0x1d8c392889f0f8e) (w 0x5943b1417182e2 0x1f0c06487a7061e 0x113434240c982e2 0xd241c6833682cb)) (q (w 0x7a414c8a9c82e3 0x93c103829e8303 0x2ada0c0c50f0302 0x2682070c0c901c2) (w 0x211c0c742078aa6 0x17242d386b2849b 0x198c25042d38b96 0x104c397431d880a))) (q (q (w 0xc862028336863f 0x5862518b6702c1 0x105422e83470ae1 0x130421587b08647) (w 0xe3619087b08653 0x17da259c1151379 0x294425882710552 0x6f413c848d0cbe)) (q (w 0x6c43c945098192 0x6e60dc890a8363 0x14d619b837114d9 0x1ae03588651765) (w 0x1ae03588651001 0x68c53b82850afd 0x158c2a4837900d6 0x143428a88670d6a)))) (q (q (q (w 0x1ac2e6883e80d7 0x7c10483ef0822 0x1434289845d0416 0x138424c845f06e2) (w 0x1ae0028a8306b2 0x2c20a89d90e75 0xa1655c882e8413 0x126614f87570301)) (q (w 0x126448c81e917bd 0x101c29a832b076a 0xed603582090d62 0x14d424cc40708ad) (w 0x158c1da44e186e2 0x8a425743b589c2 0x24640068181188a 0x220c47e418192a6))) (q (q (w 0x238c320808304da 0x29fc1608a7911e2 0x268c2cc81f50b42 0x14b40c081e90532) (w 0x23d42b183b5061e 0x8ec2a48ae7009e 0x8240ec805900ba 0x219c116833100d6)) (q (w 0x86c257405d89c2 0x254c0068ac9042e 0x236c2a4856308d6 0x254c02783950476) (w 0x13e02e84e110ce 0xa6c10681e71441 0x12e420084fb0a1e 0x17402781d9082a))))))) (q (q (q (q (q (q (w 0x13e270886700d6 0x251c3dc8a53023d 0x1ac2708867009e 0x20403d85ea809f) (w 0x194c142405d8192 0x70c599407b8666 0x123425885f68303 0x642ae42098192)) (q (w 0x13342328041028a 0xfdc52488590c32 0x16842cc40198192 0x30243c841458512) (w 0x130a106c1cf03aa 0x144a10bc0f900c6 0xa6035802906b2 0x26ca035c88514a1))) (q (q (w 0x162c47085fd04c2 0x22143aa87731102 0x5640ae813d034a 0x8ee0d2806a8453) (w 0x1a721caca290e5d 0x117c23d882d0356 0x91c41741ab894e 0xe8429d82410666)) (q (w 0xd8c0d588c50fb6 0x166c2d08437066e 0x40c06287730e6e 0x203400587b90226) (w 0x8a425084a71332 0x25320d5c0c9082e 0x1fb4114848b08d2 0xdd405642418356)))) (q (q (q (w 0x14ac01c81c500da 0xd844ac835b0796 0x12941bc80070fb6 0x91e19c8229082e) (w 0x7140e088850aa9 0x91c1e681a106c3 0x90407f81ab094a 0x1bec33b84170452)) (q (w 0x5d2123c3330ca6 0x261461084fb0512 0x174476885a82eb 0x5d43ed83d9119e) (w 0x19dc1b38461048e 0x2c400386fb11e6 0x12941bc880d0f32 0x6ac3f684a1094e))) (q (q (w 0x91e06484170452 0x1c6064807107d1 0x4ec10f8253181d 0xe405680a70d1e) (w 0x3440388715038e 0x1184036891b0cd6 0x23cc42c86190bfa 0x129c40687991102)) (q (w 0x1dcc07a87730ce2 0x12844cc8241048e 0x6ac3f684170452 0x107441740718f6e) (w 0x8a425084a70b42 0x273404b413b882e 0x30ac26781750cd6 0x166c05f864b0342))))) (q (q (q (q (w 0x1c46188cd0276 0x8a420b84a10016 0x19c4615413b8346 0x105c11489990276) (w 0x6bc3b9413b80e2 0x1c6038813b02eb 0x133c09dc4bd0e75 0x294411484170942)) (q (w 0x17920d5c82f0602 0x166c18085a10e2e 0x9064178417053a 0x902038c0710355) (w 0x1c411484a1094e 0xf1c4564071882e 0x39c42c84690357 0x9060d787ed0e6e))) (q (q (w 0x202c47f82e11059 0x264c18084a7097e 0x289c3aa81c7105e 0x230c5cc8649035a) (w 0x2fc14482290ee6 0x1c4003800b0c96 0x1d52123c30f052e 0x94e0d181c7114e)) (q (w 0x22643aa81a5114d 0xa2412981310072 0x1c005864b017e 0x1dcc07a882f0ee6) (w 0x4c401c878c834b 0x8a40d281c5026a 0x1c005864b017e 0x6d43aa4131819a)))) (q (q (q (w 0x22343b981c1130e 0x1c5436f89370346 0x220432985fd0262 0xa840f482af0666) (w 0x2fc12387b70472 0x1c4003800b0c96 0x192c39740bf8fda 0x8a406680070016)) (q (w 0x20746108924819b 0x30ca098c985104a 0x177441741a58016 0x18c402481b58a86) (w 0x164c12181f703fa 0x1af43678893126a 0x230c44d8a13116a 0x308450f87e30df6))) (q (q (w 0xf4c03681a5104a 0xa4405883ef092e 0x7d449a424780e2 0x129403683cd0a26) (w 0x261437d88b5104a 0x161c2f242538452 0x12f441788e3093a 0x1ba4324880f094e)) (q (w 0x308419988c30a8a 0x12941bc84a104a6 0x8a44c28071104a 0x1c41148130852f) (w 0x8a42528379052e 0x25c433588848263 0x94e11484a104a6 0x226c25183790369)))))) (q (q (q (q (q (w 0x1af412983ef048e 0x209461087e30df6 0x69403882910452 0x6d62f48892834b) (w 0x3cc3c24247904a 0x1dcc0d78191031e 0x32444085fd0f32 0x24d45d888d084a7)) (q (w 0xa5e06486fb116a 0x28e4131825316b5 0xc3c3b981af052e 0x1fb440687990162) (w 0x20945098c210826 0x164a129c07107de 0x1edc14881a51416 0x209446186cf04a6))) (q (q (w 0x2c619807107de 0x6a426e41318262 0x1fb405f873701ce 0x1dcc09887db019a) (w 0x1dcc12087da817f 0x1fc5e181aa819b 0x32430c8859028e 0x20343cc80b1035e)) (q (w 0x1fb407a81310fb6 0x2b2c16e40e78ee6 0x71c01c83e304de 0x1c04c81ad108a) (w 0x69608087730016 0xcdc0d680670b71 0x344067840d034a 0x4040d78b990476)))) (q (q (q (w 0x8a406680e70f6e 0x33605f87730262 0x104c114800b0729 0x39432f40e7819a) (w 0x1edc14887730e6e 0x2a4c068823a8263 0x1c411480e70262 0x2fe0668413017e)) (q (w 0x68403686e11349 0x1ec066c0c90346 0x2e6440687990162 0x1b5c2fc88c30c92) (w 0x8a405f80ff00e2 0x2fa073c0bf1062 0xc7c3f640bf861e 0x2fc50b80df0916))) (q (q (w 0x1c6038822901ce 0x2fe3aa8885146d 0x232440e863d11d9 0x1c0478987048e) (w 0x39e03687b70016 0x4c63db83f1103d 0x1b5c2fc869b0591 0xce447641a58f6e)) (q (w 0x17e409881a48353 0x7040d080e70dae 0x4c607f8007017e 0x6b60e2808f0341) (w 0x6b40e0c3070e29 0x68c1b041c581fe 0xf6438e83c28453 0x32407b82230882))))) (q (q (q (q (w 0x129c33088f28477 0xbe417d817d0bee 0x34411d831707b2 0x26941388273017e) (w 0x8a40d0806d1732 0x7143ed83330ca6 0x1ff440687990162 0x1edc3f680ff00e2)) (q (w 0x148a098c0c90262 0x133c32880f90e72 0x26941378285019a 0x1b5c5cc86490bf2) (w 0x68403680971186 0x1c19986530452 0x20343cc80b10016 0x4c43db80ff00e2))) (q (q (w 0x17e448f40978192 0x2e4c34d81c58dae 0x8a63db80ff0ca2 0x196c34f88a5105d) (w 0x8a422f81bf1216 0x4c404b81ad0e2a 0xc3c07f80710ffa 0x25c0a980be812f)) (q (w 0x2fe089804e812f 0x6c438a81810ea9 0xccc32980e70372 0x39e04b8737061e) (w 0x25c39b81b10ea9 0x13ea098c3330ca6 0x44406380c5142e 0x1422062c0e701be)))) (q (q (q (w 0x20343cc87ed0916 0x3143ed80710ffa 0x25c39b830f0f6e 0x6040d18b76818f) (w 0x54c06381130342 0x39e5ae8208818f 0x194c4d282711856 0x31c03683331732)) (q (w 0x2c418787b70262 0x25c39b880d0f32 0x3143ed80710ffa 0x1b9c41740978192) (w 0x25c3b980710ffa 0x31e1b48864818b 0x17ca001c0c90005 0x3242fa41118192))) (q (q (w 0x6c606484da8263 0x19a20dcc0c90975 0x3242f542098192 0x8ee06485ee8453) (w 0x2d5a120c0c915f1 0x3241eb42478192 0x77606481dc84a7 0x1ae2131c0c90d85)) (q (w 0x3243f542858192 0x3c606480f08543 0x1e12157c0c91251 0x3244d242dd8192) (w 0xd860648660860f 0x181a1b1c0c90841 0x32424243678192 0xd06064834086eb)))))))) (q (q (q (q (q (q (q (w 0x14e2111c0c90445 0x32425443958192 0xed606483f88743 0x237a022c0c90089) (w 0x10e44ab40c98672 0x69e0d38362878f 0x24221b1c0530bd9 0x1a24324844508ce)) (q (w 0x21bc56686d71186 0xc3c2a886330692 0x20f41f787310946 0xe6425283cf0672) (w 0xf5e32b89b2879b 0xfa61eb897d0e05 0x1c1439f827510d5 0x2e821f4c84307d2))) (q (q (w 0xfc6382877904ea 0x1c6218ccbdb0631 0x9bc13a884f00e6 0xc640c743f9800a) (w 0x2e642fe865d0c6a 0xfc41fc84019102 0x1b41e688b103e2 0x2c002862707a6)) (q (w 0x12942058731061e 0x7c44ed43cd8732 0x210c4378567185a 0xfe600580050346) (w 0x17c0548249047d 0x298c56d806106de 0xf345bb83990112 0xfa202fc30f07f2)))) (q (q (q (w 0x17c2f6808900da 0x156c590405f861e 0x261c3168c21187e 0x128c253806d0112) (w 0xee450683d30732 0x17c437833711c6 0x129420583f9079a 0xd8c18783990946)) (q (w 0x10fc43887f680bf 0x2a602f83990016 0x8fe38282750c51 0x128c47186050719) (w 0x159c0c880df10de 0x2e642fe8635047e 0x1b402980911102 0x2a456689670c4e))) (q (q (w 0x21ba029c5ed0732 0x14a054c39912ce 0xc3c421405395ce 0x238c4b087728323) (w 0x1d5432687148493 0x2444c3824912c2 0x644029806d0112 0x1fda029c5ed11c6)) (q (w 0x17c1cc800b0152 0x4d2029c05302b6 0x10a42178069044a 0x2a64be870880bf) (w 0x7c20c8cab91051 0x17b404880050016 0x292c2ca8584844b 0x18d432e898712fa))))) (q (q (q (q (w 0x17b4044806d1732 0x1e6a124c053044a 0x2e6431a8a9f04de 0xd1c43783370492) (w 0x128c4368ae715ba 0xe642f6806d00a6 0x9261cc84a5080a 0x1b407a848f10fd)) (q (w 0x23ca1c6cb47130e 0xce433786131196 0x1b41c683cf1162 0x2b3411285ed0112) (w 0x10ac25383ef0492 0x14c1cc84a50946 0x232c5128b46871b 0x184c19b83b911e6))) (q (q (w 0xe341e783390692 0x8942f6808900da 0xfbc1248053159a 0x1294251842b094e) (w 0x29a41af40538732 0x1ddc1e785530c66 0x119c42f83e50482 0xccc47986e908ca)) (q (w 0x14c3b587050ef2 0x17b40488089000a 0x2c3fb8acd044a 0xe6425184a70492) (w 0x311a029c36315ce 0x1aca112c053171a 0x28e41ed82ad0486 0x6bc42b886509a2)))) (q (q (q (w 0x90e20884a08483 0x22ca124c1af0ef1 0x3640608337069e 0xd7e14480ce855b) (w 0xd8e1f784110d21 0xe361f08c35145d 0x208c46c83591635 0xe3456185788733)) (q (w 0x1de4124808306c6 0x10ec21287e1061e 0xd42b783990a02 0x17342cb438d8672) (w 0x924041836308ae 0xd43f0830f0ef2 0x21021b1c38d0236 0x1044349880313de))) (q (q (w 0xd8c22e888107de 0xd43f0811b1052 0x17542088c3486c7 0x1de401a87e108ba) (w 0xe3608d830f0492 0x1e9413a85690e35 0x30d437e82df049a 0x1e92126c411089a)) (q (w 0x1dd44c5856915e6 0x924041838d049a 0x10943f0830f0ef2 0x15bc1cc85010876) (w 0x1412126c363006a 0x56c3f4436393da 0x9fe13f85c8871b 0x2c620d5c1ab10b1)))))) (q (q (q (q (q (w 0x11c17943838706 0xe5c112439985e2 0x3fc0c043cd947a 0x344481833687c3) (w 0xf641b043e581fe 0xcfc56a888087d3 0x107629887d487f3 0xcda07ec23b01f9)) (q (w 0xc415c44218ac6 0x8d41574429821a 0x17fc17988e1045e 0x52c2cf422f9732) (w 0x10e608686f6886f 0x110636d84df08ad 0x107a226c3930fd1 0x6fc38d446180d2))) (q (q (w 0x121623f870c88d3 0x122e1398313045d 0x14442bc8563153d 0x122c432851512b2) (w 0x9c012806d0026 0x1b745ec8b990c6a 0x12364ee80330666 0x1b413482ed074d)) (q (w 0x2192176cb990c6a 0xbb41378987120e 0x2774386845f091a 0x24c242830f098e) (w 0x1172049c08b004e 0x11a2176c45b1362 0x117c23f89dd1142 0xbb4010846113e2)))) (q (q (q (w 0x6845ff8157000e 0x11860d181170126 0xb361668bf5053d 0x11fc2d0885713b9) (w 0x12164f8859b08be 0x1d2403a8bd30fb9 0x2447b895880eb 0xcdc48c82e50b9e)) (q (w 0x59415c81390b32 0x68c01082cd090a 0x78c4f38bff000e 0x158c1378a9e82cb) (w 0x25643af858100ea 0x14545cc8635066e 0x1d64ee870b10ca 0x7d4245823711a1))) (q (q (w 0x1d402785110e26 0xcc00988650a2a 0x1b745ec845d07de 0x1c4203ac9dd0666) (w 0x11fc03a4485837e 0x279c0b2845b08be 0xc3c5ff815708c2 0x244c0f181a1027a)) (q (w 0x1d60d181170126 0x1c06e8be50881 0x24c03a80310342 0x1bfa06ec1a3022e) (w 0x3ea0b2c1a31302 0x2cc07dc0030c12 0x7fc21f86bb0592 0x232443c81d10086))))) (q (q (q (q (w 0xcc5cc86450c6a 0x2b4137801302ca 0x61406e85230346 0x1d4018830f0246) (w 0x26040b340dd8126 0x684003800504ba 0x148c03a8031061e 0x68c04980dd1532)) (q (w 0x238c4b94075822e 0x1d4176815702cb 0xcc09e80dd06b2 0x68c049830f0342) (w 0x1d637c8117000e 0x30b442181e30cd5 0x4dc004409380ea 0x5d44ad8283153e))) (q (q (w 0x434002851107ba 0xefc12a8027004a 0x2e6431a86f50936 0x1b4137808d1146) (w 0x19c0578093014e 0xc40d188430a46 0x9e03a8567185a 0xefc0138577167d)) (q (w 0x11fc04986f50936 0x148c03380a7015e 0x30b401881a31086 0x1672013c0750ace) (w 0x35c12880090506 0x228c01385b902fe 0x19c05380af011a 0x210c04981a30a46)))) (q (q (q (w 0x1d461685670062 0x87c1288008804f 0xdda049c0af02fe 0x19419b8009069e) (w 0x1c3405340dd80ce 0x4e406c80dd03c7 0xc401384290266 0x30b44218567021a)) (q (w 0x78a013c0750346 0x1d42b381a30062 0x30b20f1c075185a 0x36406e425d80ea) (w 0xc421481390266 0x78c12e810d0ace 0x1d442180750346 0x10e4050818281bb))) (q (q (w 0xa0c00480d7026e 0x2bc23f810d0502 0x148c03381a30062 0x1d406e85671086) (w 0x219c3f187c08013 0x94416b823d0512 0x5a405e809305f2 0xa1c0128007000a)) (q (w 0x19c0d180a7015e 0x1f02049c5671086 0x9ec4b4804f036a 0x114c00480930066) (w 0x9c00386f508da 0x2bc137806d021a 0x68c01880a7011a 0x159c421852300ce))))))) (q (q (q (q (q (w 0x1d4616807501ba 0x104c0ac849e8013 0x9c4d4896a804f 0x29ca013c8430012) (w 0x2cb446489690a4e 0x29c057806d04de 0x244b580610346 0x159c61680391086)) (q (w 0x1d6451859d0586 0xd34170828103f1 0x2b1c22d8139001a 0x1d4019810f026e) (w 0xe425f85230346 0x14c2b38c2d0cd6 0x210c004896b004e 0x19ac29189cc80eb))) (q (q (w 0x12fc03a810301a2 0x159c4218c2d004e 0x1d65c58336804f 0x13f40bf80d702dd) (w 0x2fcc03a409380c2 0x68c03080570726 0x1d62b38843185a 0x12fc335803910f5)) (q (w 0x5f415889928143 0x3442098a930142 0x240d1807512d6 0xd0c2b38843185a) (w 0x9e0048843004e 0x1d6089815d063d 0x1b1c3a886950241 0xc3c1e583dd0672)))) (q (q (q (w 0x256c53e85188143 0x168405083790fd2 0x75c440889b0cf2 0x1cbc3c1806d07de) (w 0x1f3c14881ad0342 0xcc1528011014a 0xc3c0df81bd03d6 0x9c0d180750012)) (q (w 0x245448b85368023 0xdbc09c895912a6 0x1e1c3a88733069a 0x128c3f484bf08fa) (w 0x1cbc1828057080a 0x42418787b90342 0xcea050c1a300a6 0x46405ec30501be))) (q (q (w 0x284187803303d6 0x622008c0270022 0x2ffc08481a1010e 0x1d400480110df2) (w 0x622008c0270346 0x1d4008815f02ae 0x1352008c009004e 0xc3c019813d02ca)) (q (w 0x1d4a013c01102ce 0xf2c1bf84e50282 0x15c422e80bf0672 0x332050c3c5082a) (w 0x19140db87410e9e 0x2e6433c80a10bfe 0x1b40c480b11102 0x6b40d080331822))))) (w 0x240d18027061e 0x1be40848bff0022 0x4f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287042299224645646),(1,1805962143481282566),(4,14429511713),(6,98967590600843),(7,98967590600851),(8,14698602529),(11,50180425894264476946820392258879422498),(12,2332729671694228797331117286088726),(17,14161666199),(19,968361341529178145),(20,1058472920454586482),(21,1040418382992457758),(23,113811735502881),(25,12214255649),(26,136903090692231),(29,128102769434758),(34,2332724719934108589850902854369311),(39,1058472920454709362),(41,14698537099),(46,1751943688038268943),(47,527426234951974958342899630214),(49,113813211979915),(52,7859263322892843270280),(53,131951865233440),(56,131956093378672),(57,126456119214201),(58,120410952949907),(61,16107044896),(73,544747118156750521697813274763),(74,136905372786854),(75,131952066846832),(81,71334740848004539675189385),(82,10200817688),(84,100065222246432),(90,409868250168680467),(92,10201292833),(93,916177787583101432530488442964),(94,5866771760305056669751),(95,8671010164365583343730),(97,120960977133715),(98,16107331696),(99,8120893513),(100,7342159966391041777686),(102,4828538781645542729975934756489436183503577106),(109,968389382498607239),(112,15089589791725851959306),(115,792311851645796971642045595673),(120,14351814606019314769930),(124,995415378846400626),(125,212935963733464875089856118790),(126,212942008510136900825406062598),(131,824242854582894622),(133,68727060791328),(136,1823976541990764550),(140,10201727009),(142,131951998795806),(143,120410953105522),(149,12214255648),(151,1490998),(152,1841990940500246534),(155,55315034689386229911437448),(157,9150580476488203870322),(162,7852671027),(164,65590129361329886120231052),(176,8117553791811875733642),(177,544759510679432752772762730642),(181,119309226369078),(182,33853797224871843798065186),(183,12685050033),(184,8671010162719537586375),(186,131951999451169),(187,6973661979718022447240),(192,5866771763054372855950),(198,4612167953621134778447),(199,1288047087694594062),(200,175937564786720),(201,1288079526508879894),(202,1414199006162493482),(203,8043496572600890507354),(204,108208048433055081740124230),(205,1040449725315596422),(206,1049465171377447046),(207,22655684144978865302740391730119787565342503567474),(210,1080990366620844054),(211,450409992798068765),(212,127005807919175),(213,3247018813573319352342),(214,7637668203529170501777),(216,1012721393541430119660534218762),(217,981896329801457810),(220,307039356319764441765379637276),(221,1024113),(224,16107307120),(226,7717969958),(228,1117024664486879398),(229,136355549880457),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,34458333921648856288067618),(239,14905419600110310195234),(240,8486430074260350001227),(242,99515601338502),(245,120410953138290),(247,1121523864993980569),(248,7637663695530825400353),(249,194621209362531),(252,136355549855927),(253,13208413748962376736809),(256,4462655047742924050855373231497355),(257,10847144912192706764806),(258,131957167464618),(259,1067411941666447402),(260,1837523629186318408),(262,1612415116274950179),(263,86446239594514435686457376),(267,547235391754361879383183024242),(270,9187559539076192723097),(273,2028466291749479180065639099539474),(274,8670960626971927199878),(276,1751918947952836614),(277,8892371075658583056529),(279,3689619060958806884358),(284,103916064104563),(285,1769933346462318598),(287,11142887349704456388622),(288,36574138573430589279715359),(289,990912328974418034),(291,1841990941372801030),(292,10604216353),(294,75264524570028728388649074),(295,129206173728936),(297,31133529438102815655477258),(301,16108069005),(303,11585951457400028848177),(305,33853944816845430664527916),(307,166033839439910),(316,393241),(317,78621994049584),(318,175924612169745),(319,931024605758256128664122351638),(322,563012083009749024),(330,11289920813158069854226),(331,264949393471212300300926050322),(332,100617462112370),(333,99517816004722),(334,100617327632498),(335,100067639189650),(336,1823976542863245327),(337,616566985978863333128791556303),(342,4361240537144246883261354905518204),(343,30225174861921610354475014),(346,8043492068449694965792),(348,7969808679346279465096),(349,9187564043225643245683),(358,450664279633971427570110054536),(359,517972787932479526),(360,1121514518407086194),(361,62476170258213150600719049683936575522),(362,14430150770),(364,74961555222847426265235570),(365,9187564043223428407410),(366,1751918948825391110),(367,1121528812863414441),(374,8043748798918967836787),(378,1414193508604264474),(383,19260506141),(386,716158662482206859),(387,130869909569822720138559502),(388,569517102945257196904988704902),(389,75264487744115471537471603),(396,11807276320652005695502),(397,1855615545748684832),(398,8486488680436583743642),(400,986406530055766216),(401,8486470658337264525426),(404,995415378846384278),(406,136905372786720),(407,8486484145494968549408),(409,413),(410,175933739737120),(411,14228750536),(413,7717969942),(416,2028468768838668051405549598949409),(418,846849518089030855946956030024),(421,1040449725315408017),(424,15053101674829869383732),(425,127008090284239),(426,69823399002434685054795890),(427,9187564043223227007144),(431,7748326147773932134451),(432,1837523629521952844),(433,517972787999858726),(435,123323420671525002253295648),(437,1058466323519627468),(438,8892389116448727556210),(440,127008157302898),(441,532377692914555063382530179212),(442,6490618674476051520144899519504390),(445,15385147570105457541151),(446,132506587553926),(448,12765556771658379026443),(449,1630361895557521419),(450,119305401213043),(451,262473514573395310948597170186),(452,12175328519691929477130),(453,12618090910408098897945),(454,986399382491603083),(455,127007485706326),(458,6368924221690398223423438432845830),(460,172627352502283),(464,1747451637243011144),(465,15905824860),(467,491568),(468,1116972981198831730),(472,2332724718724998253256490438705158),(474,2028461336663004930983957629059078),(481,2028466292051895102410033488732186),(483,8154442781860782784658),(484,856757880895007686586643243027),(486,129207382008015),(488,136905372663977),(491,17594266656782),(495,9187564043225508986995),(496,5866771764703640297614),(497,55616380669045303061651592),(498,40047293748989299493529522600487837832),(500,1837523629521952847),(504,86871082532894),(506,33853944816841031007215650),(508,463918595677175822),(509,131955220398112),(510,4243215057748501389391),(511,12470404365078758055954),(512,26390426804238),(513,65289927079803932852248712),(515,118211795902578),(517,120410819158130),(519,117112149532786),(520,120410953375858),(522,118211661160562),(523,120410684416114),(524,569518312498392242719450267763),(526,75264524651106169085329486),(527,981901281160478835),(528,1085497818096500936),(530,9187446939189165613191),(538,66498926925102680015872140),(539,4612203982968177786911),(541,9187514494833447780466),(542,73752592536779443454320793),(545,7933054828629254725777),(546,1540279456911474758),(547,1540279456911474710),(548,1540279456911376406),(549,13873068553793035985000),(550,8080597252170094690443),(552,73752592532275843088703636),(553,66801084584032741841150098),(556,968389381894357081),(561,15839617196),(564,9664692257),(565,136904969724018),(567,4612203982418153496602),(568,8043744287075083632754),(569,33853797224860848480419874),(570,8117481710027910766625),(577,1121523314298642585),(578,126453501706273),(579,21475762236),(584,1558296054712647706),(585,1558296054712582170),(586,1558295504352788506),(588,972895731307430002),(597,563012083009683516),(601,8523382168583600005267),(610,132506923409588),(612,1548320),(613,68727262109756),(614,47834259308566),(615,131951865233441),(617,124829228345221518832894039),(618,10403078258),(619,37783175023954668493725710),(620,12322888959833657655327),(622,43432857034774),(627,1085496167889346736),(628,193520221224992),(630,194620672491619),(631,194621209395299),(632,1117025214175707245),(637,14094319730),(638,66496713050082214595928203),(639,29),(643,129206509101195),(645,75264229494199290384801945),(651,1080990362527227992),(656,13282160193960348811304),(657,119311441690777),(660,136905372786861),(662,1058472916629209118),(665,29059162144),(670,6937391256114866212516770131591240),(671,13873068536200447066166),(674,58830449360938),(675,136905372786870),(683,9187577558973267247304),(687,277331515939561726010775109666),(688,13429788193594314162220),(691,10604380193),(692,1121528812594897041),(693,97863179329587),(694,131957301805228),(696,8486470661086043594866),(697,66528037503008),(698,111230030895630445860749342),(701,56628540162062),(705,9187564043225978699891),(708,7708172341677995272725498113187871),(710,4612231017210795745367),(712,8634067138824910782578),(715,16376283250),(717,134154512908402),(725,121510330515570),(727,36272091640008663909163026),(728,13724936101522781667380),(729,921139219441970303187357696050),(730,136905641074802),(731,9187564043225642893426),(734,136353804157017),(735,9187564043225978830963),(737,7637672709877644050571),(739,136903762043084),(746,43432857034778),(747,544999333566054432),(749,981897973699182623),(752,8892109854235006476430),(760,14315123789751604543522),(763,15089887040847405711394),(764,3449143),(765,11438062316066542846002),(766,3514655),(767,3547451),(773,3186971),(775,3383583),(779,1121530462063755417),(780,17594266632214),(781,14499591230488700059682),(782,170427993702441),(783,14794739135668052885538),(784,3187043),(785,3187015),(786,127008023109647),(788,11142887349698013937678),(791,3984978655114472849422),(794,3547439),(795,282280554095039643588122443794),(797,136901546647641),(799,69823546729544850863652978),(801,2810167),(802,3547447),(803,3383611),(804,3416379),(807,981897970612166682),(812,66528037625943),(814,3547457),(815,3691397142),(818,3318091),(819,1080993112984207494),(821,121510733349021),(823,1121528814071611596),(824,136903761952921),(825,80273610948709),(826,262466865186225991416331493382),(827,3481935),(828,3514703),(830,481935743771099215),(832,711649014735487006),(835,311),(836,3449175),(837,3514711),(841,3514715),(842,132506923524301),(843,1035908187906162790),(845,1080990366620844071),(847,3514721),(848,4026941466),(850,470967413034733159802024464445375066095622),(851,549957784193497929607120731413282958934050),(853,175930249314321),(854,3449191),(855,3481959),(856,115460935925874),(857,277330306866150144393750085666),(861,170431214968882),(864,132506654941382),(867,1080944184179867760),(869,10670751777),(870,486447588594647066),(871,3416435),(872,3449203),(875,420),(881,129204025663563),(882,1053922586415644778),(883,8389353503),(885,136350046027809),(886,563013732679901276),(889,32040297801453765893636102),(892,1245217),(893,424),(894,1121515066753458290),(895,126454307012641),(896,104580717454789896468922394),(899,1558295503815581722),(903,23092294590490),(905,128652524994593),(907,381),(911,56825306493165181198278796),(913,657604719695413281),(915,8389492769),(916,175932464037918),(917,1414199008578387999),(920,986406529451376754),(922,120410818691186),(924,544759209075239204665674637457),(925,136353670643826),(929,563012631691255822),(933,8117283551094550700171),(934,1585333595462623264),(936,968386083359547545),(950,119856431841313),(954,1121511768218574962),(958,819735405792378934),(959,1080983764852793371),(961,927821796849270862),(963,128107534688406),(964,75263639076759851607670918),(965,981864992377716826),(967,1035947225669755014),(969,21475098653),(971,1098998170208862322),(973,132505983885488),(974,7181058074),(975,119857371365409),(978,98967590600828),(980,121510599155912),(981,9187564043225643262066),(988,986406526230118514),(992,128653464518689),(997,3948013107173992423450),(1000,14832803954),(1009,7181140018),(1010,4125806661722910743014263376384913609589063714),(1011,136905372827849),(1015,517964540790104090),(1016,1085466478256726161),(1017,8043744285425212391538),(1023,15827824379233628250182),(1027,9150666051478529630323),(1032,12765664862997775466522),(1033,995415378242396298),(1036,98967590600871),(1045,9187564045424532250829),(1049,1062978718233239690),(1051,986407080079966322),(1052,136355549659256),(1053,972895731307700371),(1055,1121530463405916274),(1057,10604478497),(1060,3449209),(1061,3088705),(1062,8486470663288824971398),(1063,1121528812595151024),(1064,172630506700850),(1065,69521389070625237620080840),(1066,3088695),(1067,8121122904),(1068,17594266599438),(1070,1085495068377948360),(1072,128653061865505),(1073,1121528812863561843),(1074,8121024600),(1075,15772262570),(1076,1058466873409683663),(1078,127008023109834),(1081,129206509478030),(1082,3547423),(1083,118211392708743),(1084,1360143716006101034),(1085,64987289796530653948436616),(1086,1121523865396904051),(1088,428),(1091,113812742332561),(1092,14295646322),(1093,12618090908207934595091),(1095,8855495621153610367148),(1096,1121528813870309583),(1097,166033436835854),(1098,21475860528),(1099,136351858442354),(1102,3506207),(1104,68727597850712),(1105,113260301500449),(1106,1585335794418778144),(1108,8523377665534265466995),(1109,3383643),(1113,80273610948732),(1115,119856968712225),(1116,108207753172554966517997666),(1117,7563957791726800871560),(1119,563016481593032736),(1120,563013179031158806),(1121,416),(1123,3088727),(1124,56628540211214),(1125,1117010367546597430),(1126,3416445),(1128,3221569574),(1129,8389017642),(1130,270242368471695374),(1131,3416411),(1133,127008023109774),(1134,118211393167502),(1136,4026875930),(1137,1278013),(1139,8633787858466026315806),(1140,8043748777478558138458),(1141,119857371389982),(1142,127006882054278),(1143,131956832059494),(1145,6174736416),(1148,972895730905047175),(1149,118211795427475),(1151,563016481593065532),(1152,9187460451637516640371),(1154,127007485730951),(1157,21475098641),(1158,8389533728),(1159,132502963200105),(1161,118211392684167),(1162,136351858475181),(1164,136351522898034),(1165,1080950782457413659),(1166,132506923147434),(1167,170432020275238),(1168,66528037625944),(1169,12618090910408166268998),(1170,517972787932512298),(1173,131955221053470),(1175,127007485845639),(1176,1116979576859156510),(1177,16174129201),(1178,166033436753934),(1180,202317723697256),(1182,986400482137440410),(1183,129206509478026),(1185,6107537434),(1186,68725583904799),(1189,1612345298024710199),(1190,8080367507011749019670),(1191,15771852939),(1192,129207314800782),(1193,15771754635),(1194,517973337956999210),(1196,16107815056),(1197,15772237962),(1198,14631010397),(1199,127008023109798),(1200,7583793184),(1201,131956026753114),(1204,126454441230369),(1205,711649014735487009),(1206,3416427),(1207,1855551773738754108),(1209,63225945579546),(1210,10552519508132475691030),(1212,136905372786737),(1214,262161),(1215,136901480063090),(1217,50029926801430),(1219,16107307057),(1221,13825605756),(1222,981902378457514098),(1223,118211594494102),(1225,8117378128336596975764),(1226,120408805367922),(1228,120410617782426),(1229,569518312461471699435135221875),(1230,1024031),(1231,1288072926284996630),(1235,990912328974811250),(1238,510079659085119510680716787846),(1239,1121523862913581171),(1241,1288047087694618638),(1242,1103501769634365555),(1243,972895731106177177),(1244,68725584314442),(1245,8486430102296889712670),(1247,60150553536432805996773516),(1248,981897982156300435),(1249,136905372786864),(1250,16174096433),(1252,8892141388778314014750),(1253,136903493566578),(1254,65289410557456870878118033),(1255,986362543550120025),(1258,1121525513388884082),(1259,132506654793897),(1262,136349106503713),(1263,66496823744058005826723980),(1264,136904768463029),(1265,68725584363552),(1266,63225609928730),(1267,968391028141899890),(1271,12765628834200420999199),(1273,8389492828),(1274,13893189767),(1275,14905419605058112520226),(1276,8486475169637500305608),(1277,1035945575932575944),(1278,463919145969901590),(1279,13208413754460270772294),(1280,1117019159747502185),(1281,136904701305001),(1282,1121515066619011186),(1283,208915598835820),(1284,127007486042247),(1287,1414189112973738015),(1288,21475090461),(1290,113812943659143),(1292,1121530461929537689),(1293,1396163716932059167),(1294,1062978719307120844),(1295,63229099696154),(1297,14831779872),(1298,136905372827879),(1300,8855405529915917942896),(1301,238047958810646),(1304,50029926801422),(1306,13892698187),(1308,393248),(1310,129207314800775),(1313,8892321555856307388570),(1314,96725502798220954324770848),(1315,1504245711217672223),(1318,1040449725516931207),(1319,16107143217),(1320,491552),(1322,56630150881291),(1324,131957167726794),(1328,981871590588432527),(1329,129206508986507),(1335,127008022913159),(1336,972895730301067417),(1340,8117414156033902870561),(1342,15503794342),(1346,199018853261410),(1347,63475173277808086433841299),(1349,119860592615502),(1350,1080977170870697999),(1354,120960977158219),(1357,12618036865563303231567),(1358,127558852460712),(1359,11142887389289425272846),(1360,132506923630797),(1362,132506923425997),(1363,1024032),(1365,129206375235739),(1366,136904701501641),(1367,78621994049578),(1372,21475860512),(1374,175930249445408),(1376,1612416766616059942),(1382,1753174),(1383,129206509478086),(1384,127558852731087),(1394,15772377295),(1395,15772278923),(1396,127007486197961),(1397,1058472920723677391),(1398,14020088512500852293692),(1399,170432020275222),(1401,1121528814138663081),(1408,132506856521931),(1410,7181139994),(1411,8707854107418469433483),(1412,136354006221005),(1413,10551947485560401297439),(1414,103916064104594),(1419,1396163716931960851),(1426,1117024663345430617),(1427,1121523315305160857),(1431,113812943519879),(1434,1121528813870039208),(1440,1024048),(1442,1360145918250639408),(1445,6715331001493094449206),(1447,127555161161777),(1448,9150404803113427607606),(1449,5903674260600472608903),(1450,128655074705451),(1452,175930249486368),(1453,1747451634491203618),(1454,21475270688),(1455,1819509228529131554),(1461,1117019163639873575),(1462,12765664862997775466527),(1466,175929444237344),(1469,539805937133561809179447034001),(1473,8855211862487154671756),(1474,1067448230181216398),(1477,7416311777693990502540),(1479,1040449175492542607),(1483,1121530463808970936),(1484,432),(1488,8389001248),(1489,925728),(1490,113652751979878864227467316),(1491,901329760961728956335556755498),(1497,136354072559709),(1500,1711436585662898236),(1502,13208332681419566997559),(1503,136905372278929),(1504,1121528813870096557),(1506,13825441905),(1512,136355548954703),(1513,119856431865872),(1516,206716307021912),(1518,1121528813870317752),(1523,7637672708777528352904),(1527,66498483964537087903039633),(1528,4787193425973100968204719336169612),(1531,8080601732130087682126),(1532,136355146301483),(1534,48362678168397189192204428),(1535,10470162465),(1538,206716307046487),(1539,8154420235271450837128),(1542,75263491412736369298186390),(1545,13651108582384393183287),(1546,128657491050589),(1553,10552519481750370648078),(1558,10604445729),(1559,1117005967486820430),(1560,136349643407449),(1562,119855089180699),(1567,15704490027),(1568,9150553451042148909206),(1573,27649876000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2392705 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c0db894f0ea5 0x179c38040a1827a 0x238c4ae86e90d26 0x2e0c2b183331102) (w 0xcdc1df8553170a 0x85c1e980a70072 0xcc00880a113ce 0x13402d813d061e)) (q (w 0x2ffc01380870342 0x9e0d186f90212 0x22da026c45f06a5 0x115c23c805b8172) (w 0x287c0a680cc8143 0x1e2c33981cd0dca 0x17fc0508409080e 0x440048b990c8a))) (q (q (w 0x1b9450f82d48143 0x24050813d02a6 0x286013830f0066 0x37608480b911d1) (w 0x145436386c91271 0x266c2e98b350666 0x7942a682e70aa6 0xdc204842d03b2)) (q (w 0x3640998135136e 0x240d189e708f2 0x374198839f061e 0x4406e80a100b6) (w 0x42402d40a1804e 0x440508305021b 0x4408640a1804e 0x7fc0e282d4821b)))) (q (q (q (w 0xc141a581810d2e 0x24050808f021a 0x286013830f0066 0x110c11b88730dc9) (w 0x1a5c09e81ff0e1e 0xc141a581a10302 0xc3c01980090346 0x18c2214121811e)) (q (w 0x376008812101ba 0x29c05582210079 0x4860aa8200807b 0x277a02dc01100b5) (w 0x8dc103413382a6 0x219c1d286e5077e 0x4cc3c581d90f06 0x37400880090346))) (q (q (w 0x1b920a0c067060a 0x153414883010fc6 0x3320b2c1d91166 0x20245cc86450bfe) (w 0x59e14887e30f2a 0x34438f82f91066 0xee40b280b102a6 0x16c0a0881301f2)) (q (w 0xc1418780330012 0x4405080dd021a 0x59a02dc02700ce 0x3040be82f912b6) (w 0x54c19b898f082a 0xc3c01981a30162 0x5061828011073e 0xfd20b2c98f066d))))) (q (q (q (q (w 0x225433e8487075a 0x12b418089f31372 0x1914162828b055a 0x7fc1998b990ca6) (w 0xd341f789cd0d2e 0x1d440b283370a46 0x1e2c0e687830172 0xcc00880090282)) (q (w 0x43418280dd061e 0x130402d80270142 0x16e050801100b6 0x1212050c1550b85) (w 0x2416188c90336 0x1e6c01d83e481bb 0x37413789870b02 0x54c0d088fb00da))) (q (q (w 0x28418780330e46 0x46408480090346 0x68c0a989ac8077 0x42400487230012) (w 0xe144ee40dd8232 0x114c4ac8a25136e 0x266c23483290772 0xec07c80dd0016)) (q (w 0xee08c81090012 0x5fc15e82590619 0x4240d0804b02f6 0x554008803b0232) (w 0x9c0d1805b01ba 0x6840258057077e 0x4401d81190212 0x68c02d80dd02aa)))) (q (q (q (w 0x9bc5a7410d804e 0x1e1c1a684851192 0x36408683370ea2 0xcc036804b02f6) (w 0x3740aa830f0342 0xec08c81090346 0x12e008802700b6 0x115c1a3805f066d)) (q (w 0x42400481a30ea2 0x15fc4c3405f8a46 0x9ec1e940dd84de 0xef4436848501ba) (w 0x17c3918133076e 0x12c050830f0066 0x16c08c81090076 0x4400481a3004e))) (q (q (w 0xee18088fe804f 0x1152025c1bb1069 0x1cc188405b880e 0x115a02fc0270012) (w 0x17c37540a1882a 0x168c503405f804e 0x4361ee88a281bb 0x2bc053826f04f5)) (q (w 0x1bb20a0c061024a 0x9242ab81750b42 0xdc01c800d0bc2 0x2245318be70f82) (w 0x159c4218c2d0346 0x40c0504089894e 0x3e4502808912d6 0x286616847f0012)))))) (q (q (q (q (q (w 0x4d42b482e3001d 0x11fc08180d111f6 0x16ec171861682cf 0x298c04480630cde) (w 0xc2c5df816712d6 0x159c42180091202 0x2840d18c2d08fe 0x43c19d80328113)) (q (w 0x21ec0b3c99b01be 0x224429832b0072 0x159c42180090142 0x2260d18c2d08fe) (w 0x1062050c00902cd 0x34447d884d139a 0x210c00480a10206 0x286616847f0ace))) (q (q (w 0x115c19b80cb17dd 0x59e08180d111f6 0x116c4da83390331 0xafc0b7416988ae) (w 0x49c092861702c6 0x13ac36b86ad02d2 0x298c5f380ab0f82 0x59c4b581f100c2)) (q (w 0x210c00480a11202 0x30b423f89690ace 0x9c02f81a30112 0x28c19b40a18022) (w 0x60c0d9825501b2 0xe40b78093001a 0x1845f380ab006e 0x30b40d1896b03e2)))) (q (q (q (w 0x59a051c5671086 0x2aa093c1030646 0x58c27e816f14c2 0x504019416980c2) (w 0x24a0a0c1a3021e 0x5fe05780a714c2 0x50422d835d06de 0x25ac051806102d2)) (q (w 0x2240508a05024e 0x159c42180110012 0x68c616847f12d2 0x5fa02fc05f004e) (w 0x153c3e0408980c2 0xadc007824b0cfa 0xdc1f780cb02f2 0x68c2018457026a))) (q (q (w 0x443cf80d10206 0x1baa050c0271146 0x3e4050847f0076 0x19c1dc83b310da) (w 0x9c00883370492 0x286253805f11f6 0x922051c47d1399 0x154c46188cd01ba)) (q (w 0x220434987068197 0x5064b98032824f 0x32c1df8379024d 0x4f43cf86eb09aa) (w 0x19c0b3817b08fe 0x68c05183370142 0x23ec08180270022 0x210c013856701a2))))) (q (q (q (q (w 0x142c0a040a1804e 0x23fc37540a390fa 0x129c3cf814b0146 0xd4c07c82490602) (w 0x28e013805f0022 0x23fc37585831255 0x92425383010146 0x441a980f91152)) (q (w 0x107a051c02700be 0x37c0c1845701b2 0x68c4b9833b05f2 0x73c00d80fa8197) (w 0xb14577814b029a 0x10fc01982910196 0x25ac030803f0246 0x159c42180090142))) (q (q (w 0x1e7c5cc86450146 0x5a2065c0270022 0x36409a8163056e 0x68c0878457083e) (w 0x25ac2b388430022 0x28c00480270142 0x114402d40cb8196 0x3ee2a986cc80b7)) (q (w 0x4d402d8337077e 0x341bf82bf056e 0xdc01c82510f82 0xbe405380ab0aa2) (w 0x58c09e8a6100b2 0x1e7c0d1817b08ea 0x17c1a988a30022 0x24050896b00c2)))) (q (q (q (w 0x28c01385671086 0x49404440598196 0x2844b580110346 0x16405185670012) (w 0x4e202dc0271086 0x22601b80af043e 0x5bc12c8b070155 0xd3419b8089001a)) (q (w 0x17c0d1805b08b6 0x24050896b00c2 0x36406b80a30ace 0x16e013884300b2) (w 0x3419b825517e1 0x29c05580370072 0x36402d8a7914c2 0x184051805901ae))) (q (q (w 0x68c421856712d6 0x28401380110012 0x60c5308148801b 0x159c42181a314f2) (w 0x92401d80f8806f 0xdc25387a910da 0x1bac008847d00be 0x2844b5806108fe)) (q (w 0x342b388430012 0x2bb41244037804e 0x24c39c403b894e 0x68c46188cd0076) (w 0x18ba01dc5671086 0x1ce43e0855304de 0xec07c8551077e 0x15c02a8a611146))))))) (q (q (q (q (q (q (w 0x443cf806d03e2 0x1bac23c847d066e 0x2844b5806108fe 0x342b388430012) (w 0x15601b82f9004e 0x4f41df837f01f5 0x13c27e84750f82 0x210c030879f01f2)) (q (w 0x37202bc8a30ace 0xefa02cc5530e2e 0x159c421806108ea 0x16c0b9803a80b7) (w 0x4b4124805700b2 0x15446d80a70252 0x1bac030803705f2 0x210c2b3896b066e))) (q (q (w 0x3423c847d08fe 0x4400481a30142 0x9c616805f004e 0xccc32980e68013) (w 0x2455c88b2801b 0x17c2008c3330ca6 0x1f8440b857b00ba 0xc0417e82e904e6)) (q (w 0xa2c0e98a511472 0x7fc00482c5051e 0x4404589130d0e 0x9e18780090256) (w 0x125460a837f1515 0x2204349813d0922 0x70c0d081571226 0xd6422e83ef0116)))) (q (q (q (w 0xc044014037822e 0x4f401b87fb160a 0x70c08b81a102ae 0x2a9c41140378116) (w 0xde00480370077 0x13a01dc0090075 0xdc01d835905da 0x70c0d08157004e)) (q (w 0x4600881170116 0x9e1cf881317dd 0xcdc03383b902f5 0xde2bf85810f0e) (w 0x9bc01b8277012d 0x18d4013895b153e 0x213420480c11732 0x70c03a8007061e))) (q (q (w 0x604047806d02a6 0xbe45bd40278226 0x1d4004809712c2 0x30420481530386) (w 0x27c26481788077 0x1024060803b006e 0x6040a981c30012 0x5e201dc0110226)) (q (w 0xdc03387f10562 0xa0c1ab403782ca 0x35462089c30ad2 0x165a02ac0d101a6) (w 0x10c4219817d0472 0x70c02a80cf006e 0x44c22b8153061e 0xdc5d18096806f))))) (q (q (q (q (w 0x4400480270076 0x9e1b9803c8023 0x4201bc30f025d 0x48201bc037017a) (w 0xee0e1874b085e 0x10ac01b8411078d 0x42400580230076 0x70c0138011060a)) (q (w 0x4240308087000a 0x106a002c011060a 0x4600481a300d2 0x1ed440487950785) (w 0x2b3418787d90ff6 0xd02013c0090f82 0x9c23284e30d4a 0x1e543ec88810d26))) (q (q (w 0x2b3418787b51012 0x9e3fd87c10012 0x55c18782cd1319 0x1d4c0d1800916a6) (w 0x4143898031036e 0x71201bc8610f82 0x88a01dc81b03fe 0x24143ec833b01de)) (q (w 0x1fec01b83f70076 0x20243ca8b5302ae 0x6dc3a9830f0f6a 0x2456688610e26) (w 0xaba01bc7c10346 0x7dc0fe831504e2 0x194c32f82c905d6 0xee5cc86450666)))) (q (q (q (w 0x191416481fd004d 0x1f0418787b51732 0xf614782c6804f 0x1ed4404803b004d) (w 0xc1406f803f061e 0x1f0438981b70ea6 0x2e64322803c804f 0xa7c159871e8077)) (q (w 0x1794414403d961a 0x15617c84a70b42 0x1c7c02a833b0b35 0x230c4668bfd09fa) (w 0x21c3da80270046 0x18401e830501be 0xc3c01b86e502aa 0x6dc3a987c10346))) (q (q (w 0x19aa011c8610e26 0x2ff427e40279716 0x5540308305010e 0x6dc3a980370dca) (w 0x1f040d188610e26 0x1840438023004e 0x6dc3a980370dca 0x1f040d188610e26)) (q (w 0x27460383e48047 0x3fc38f817d0776 0x3a013c15301a2 0xf8c2c082b7044e) (w 0x4ca01bc257013a 0x2094013803709ce 0x2e64183826f04ee 0x2c407f83e100da)))))) (q (q (q (q (q (w 0x1d4c18787b50046 0x1f044308713036e 0x8e0d188090f2a 0x260a013c3e7070d) (w 0x1242a2403781ea 0xa242b5403d808e 0x11e0ff8bbd0596 0x294202ac875133d)) (q (w 0x15e47988570bbe 0x17e4344827f088d 0x1143ff40599092 0x102c4e54045913a) (w 0x14f431183a080b7 0x23cc345892306ca 0xff43b4405f9102 0x1a63b3876f0eca))) (q (q (w 0x2f043d584310869 0xfe2032c0650ad2 0xec403c818f0092 0x1a241d783db1536) (w 0x1b5c47980f310ea 0x18aa024c9fd1732 0x215448f40758222 0x1b1a043c5150b96)) (q (w 0x1e8c022407180e2 0x4c2022c467114a 0x250c1b080ed01e6 0x1ef200cc05f0032) (w 0x9b202fc8031616 0x12aa044c1d1039e 0x22e12488eb0602 0x24e3bc88eb0215)))) (q (q (q (w 0x2a1a04ec32b06b5 0x105c14e810102b2 0x28607a812e813f 0x1aa2051caa70ef1) (w 0x2d6a053c4ef0262 0x2f6440a40af96b2 0x3060418a30817b 0x1aa4276858d0491)) (q (w 0x27bc1c080f30262 0x1bac1fb83c90326 0x14040608009159a 0x17f40c288c311ae) (w 0x20c04488810d16 0x175a065cb990c6a 0x2d6c29085a505f6 0x4c411486b70412))) (q (q (w 0x291a067c2730036 0x19940888389003a 0x7613682ef0d4e 0x9cc13880cf126a) (w 0x25d418c81470286 0x20041ed83d90baa 0x22406587f50f3e 0x19e432e86350106)) (q (w 0x22045cc86cf0bfa 0x15bc28081851186 0x219c4e040cb8782 0xa24116898d0aa2) (w 0x1f04180872b11c2 0x230c32482490f96 0x3040048acd0296 0x32e06583c1030a))))) (q (q (q (q (w 0x32e065899d1005 0x236c5668a351021 0x230c51888d700da 0x32c2ed40d38296) (w 0x1360268acc81ab 0x1f82069c0d301a9 0x189451840d59572 0x9f417e89f681b3)) (q (w 0x20a206ec111062e 0xa8431c40e7928a 0xaa407dc29501f3 0xaa405980fa81ff) (w 0x61418840fb9306 0x32c4a287e08217 0xe6c238824e8197 0xd2436041138016))) (q (q (w 0xea414e8889066e 0x2a941b883530226 0x2c1208bc9d71412 0x1e8c3ce80b501fe) (w 0xf4c1bc89450296 0x1404161800100da 0x34c065811701ce 0x1b449a40b58216)) (q (w 0x32e28983d503ea 0x145455e884b0b89 0x168c2bf857904de 0x2af44e285c481a7) (w 0x1bc4377865d1092 0xc0406985530bc6 0x2a9c40140d38b46 0x21a05ac0b501cf)))) (q (q (q (w 0x257c568845f03ea 0xda4169408786a6 0x45e0c288a281ff 0x264a05ac1af0169) (w 0x5c43e888890536 0x23b44ad84d501a2 0x4864828a630752 0x2d44b180c107f5)) (q (w 0x3c607885f08183 0x1dc46d80191599 0xf042808a3100da 0x1e6440680198296) (w 0x119c1a98acc80ef 0x2e8c03b412388be 0x1ff203bc0c1016a 0x1dc05a81259746))) (q (q (w 0x3d41c74077835e 0x49e518898300da 0x3145048ae70d8d 0x2c1407d8000818b) (w 0x1dfc06288250f3a 0x2e8c16185010f32 0x4940608077016a 0x232c2b94001816a)) (q (w 0x31605a807a80ef 0x1da07dc1270f75 0x3ec06c8acd006e 0x49400080c1018a) (w 0x72000c1af016a 0x19e40a38143019e 0x18d404488591102 0x175413882731732)))))))) (q (q (q (q (q (q (q (w 0xd9a00ec3db07b2 0x196c34f83d9076a 0xde07180e11572 0x197405acab91069) (w 0x98447040c19732 0x1f8440b801c818b 0x178c25b855e803b 0xc042d18b5911fe)) (q (w 0xc641398271003a 0x2e6431a865d0112 0x2e8200ec3330dd2 0x1e043f082dd015e) (w 0x2be041807d0fa6 0x765cc865d003a 0x1f8418080c51741 0x30400e85d5031e))) (q (q (w 0x2e6446188750d9e 0x14ec00084890a02 0x1b3c00e40c58ade 0xf7400ec5d51186) (w 0x20d206cc50117a2 0x362070c82d121a 0x314000853b0912 0x26fa062c0c507f6)) (q (w 0x254c38c893d00c2 0xea41378275073a 0x14340fa820b11aa 0x1cd419b852714fa) (w 0x1864eb89950d2a 0x20c030813d0ba9 0x902030c8350602 0x20c5cc86350112)))) (q (q (q (w 0x140403080d988ce 0x41b68acd0ade 0x91c1f44061818a 0x21640d5861900fe) (w 0x49640a87a101f7 0x28409284670355 0x41b68acd00c2 0xf7406c4061818a)) (q (w 0x1cea06ccacd0143 0x2f4406c841105aa 0x18406280010a02 0x3164ce87e080c3) (w 0x19ac3ac406180c2 0xf3403683491366 0x194c3078951079e 0x3661cb88351572))) (q (q (w 0x582092c66b0799 0x2b3423381251446 0x2ba4029818515d6 0x18400080d9072e) (w 0x36625383cc80c3 0x1ac202cc0f500b1 0x49e39a840b09aa 0x129c124830115d9)) (q (w 0x1860d780608253 0x4961cb8ae90249 0x6142ea83dd1235 0x12842268320825b) (w 0x6c07e413382b6 0x20c26e8935006e 0x20d42ea81470286 0x20543d087df104e))))) (q (q (q (q (w 0x10fc5cc86350586 0x6c03a820281fb 0x50c44980890422 0x20c26e8935028e) (w 0xb0c280801d0baa 0x216200ecb990c6a 0xb7414b80758036 0x23845ad8293015e)) (q (w 0xc045d08b5911a6 0x1e043ec87e1046e 0xccc329801d0fa6 0x15bc24480fd003b) (w 0xd9a057c0610002 0x62c0d880fd86c2 0x175407d83d9028e 0x20543d087df106a))) (q (q (w 0x22042fe83330d32 0x12240578acd003a 0x7600080610ade 0x1f8a057c8e314a1) (w 0x1eec41a82910602 0x18419986530322 0xc9c05d401d803a 0x33c33f84f909e6)) (q (w 0x6c0a381430006 0x24d42ea808907b2 0x1b441ed808309ba 0x10fc5cc86350dae) (w 0x3540c8801d1472 0x15bc00084890a02 0x6e03083330ca6 0x2b3406a80a10039)))) (q (q (q (w 0x140419986530036 0x209406789348037 0x51c0a18277101a 0xf6c200808907b2) (w 0x140404185d509ba 0x20e41fd8b990c6a 0x98a00dc01b00c2 0x2ee25a801d848a)) (q (w 0x75a00dc1af0035 0x2824029895f0966 0x178c1b4801c819f 0x168c5d084b50b8a) (w 0x1ba436e88290602 0x6e200ec3af0666 0x1e4c225813586d2 0x11141f983af1572))) (q (q (w 0x2f400e80cb0672 0x15bc24484670e9a 0x1a645cc86350cba 0x220434583330dba) (w 0x6c0678acd0182 0x5aa00ec00100c2 0x14fa043c353010e 0x1b7436b846700b2)) (q (w 0x740438acd0666 0x1c200ec01b0182 0x14c50480879746 0x50600d801d0002) (w 0x1eda025c04b1059 0x1b5c233805900ee 0x201c56681410096 0xd7a00dc01b003a)))))) (q (q (q (q (q (w 0x19c19b87e3081a 0x5f40bd834905f2 0x1ba431a81290196 0x68c08083331732) (w 0x56461680d10f82 0x14c2b3890512d6 0x6bc00d401d9086 0x61437580c08037)) (q (w 0xccc3298a1080b3 0x13a402a86a280ef 0x4a62c8873a80ab 0x18fc06f845f00a9) (w 0x19ac25e84bf131e 0x1562088129094e 0x43c2538c2f09d1 0xccc3dc82430d32))) (q (q (w 0x184057805517ee 0x6c0008411149a 0x140405080c480ab 0x15602c8055159a) (w 0x47a050c3d70ea9 0x6bc02a40af83b6 0x316359886480ab 0x4d202ac0550215)) (q (w 0x21945088ab9084e 0x1b741d780bd10ae 0x122419988f30ca6 0x40678acd08ce) (w 0x1e6202cc05900aa 0x25aa05ec1cf04ce 0x210c017809f813e 0x6c0c28059185a)))) (q (q (q (w 0x42c000805500a6 0x6e17782ca8003 0x22402ac2dd16b5 0x283a02cc18f0632) (w 0x33e5cc85ff0522 0x1eda087c91300e5 0xeac33a411f9746 0x543f78b6d01da)) (q (w 0x4d65ae80588253 0x4d20a0c29304a5 0x22042fe88170106 0x2e6403980130c6a) (w 0x178a09ac3330ca6 0xc045d085e50176 0xf6c09a85a307b2 0xccc374856f0a76))) (q (q (w 0xccc32980c101aa 0x4d614886ba8177 0x2ec55c88230f7a 0x1b5c2fc83330ca6) (w 0x2ecc21b40bb8002 0xc0457288351002 0x29140784149906a 0xbd417d82fd0086)) (q (w 0x43c51c87bd062e 0x260c022806d159a 0x30d440b87a31846 0x1a6432981851006) (w 0x17e444085fd0666 0x10e5cc85ff0dae 0x2b9419986531572 0x11605d80010292))))) (q (q (q (q (w 0x22ac46685890e55 0xc0432986550c8e 0x1f8457280428177 0x10e41a882f07ba) (w 0x3c64a2890d0ff9 0x114000899d0085 0x1afc13885608087 0x175404182dd0802)) (q (w 0x1144fa87e0808b 0x2a142a283ad06f2 0x15bc0398013187e 0x208c41484eb0f46) (w 0xffa022c8c312da 0x108c2fb80cf0d06 0x163c17d82fd01d6 0x7ec32f8a1b0b26))) (q (q (w 0x1143de8291062e 0x197432286ad0da2 0x20a45cc84eb0dae 0x208c41a88170f46) (w 0x1502022c0010086 0x112067c2330ab2 0x29c46184045933a 0x20d42e5845f0b7a)) (q (w 0xfbc22c41499402 0x164c2b9844b01be 0x5243de82910cbe 0x13ac50089ff0672) (w 0x208c41a8829105e 0x1b4435683330dba 0xccc3298ab90dae 0x10e0218001008a)))) (q (q (q (w 0x1b642d982e9174d 0xbec17e85f70d8a 0xd8a022c6d70da2 0x28e402282150422) (w 0x1ca022c4eb14a2 0x4ec121414991f2 0x25f41f6413b8822 0x19ec54d8445067a)) (q (w 0x62c25081b107de 0x1d344a684a7075e 0x4f409d8acd0b7a 0x1a2c2fe83330d32) (w 0x1e8c411856f1102 0x20d40a3813f0eb6 0x4ee0008043186a 0x71c16c8051033d))) (q (q (w 0x1cc408181f91166 0x1c6c20882430f72 0x117c2de8c31139e 0x20bc411892107d6) (w 0x4fc41a813b0eb6 0x4f40218001186a 0x248422f814880a3 0x4ee32c8acc8207)) (q (w 0x37209fc8dd066d 0x43c327406f80de 0x4dc14187a481bb 0x71c01885e1015a) (w 0x3b43a6806f17a6 0x1d6c06e8acd041e 0x205c0c28073034e 0x28c400a806d0f46))))))) (q (q (q (q (q (q (w 0xccc34c86531006 0x186406f88810bfa 0x208c081864e81bb 0x14441a80dd105e) (w 0x374417813b0002 0x14441a80011046 0x19c01c83368003 0x279c0e380ab015a)) (q (w 0x1d6c037873d0e36 0x3ac072826f159a 0x1ef451c805f00ee 0x194c2fe80df0002) (w 0x220430c806d002a 0x1e8c4018a310666 0x60288043102e 0x14c20880db015d))) (q (q (w 0x225c16b405f932a 0x1e744598289005a 0x25441ea8829132a 0x1b404187e100a6) (w 0x18642fe80df031e 0x402880431102 0x3d40f58acc80df 0x10c03786190f7a)) (q (w 0x1d32000c00100a2 0x183c625404381b2 0xa5407c818e80a3 0x13e427b85e280df) (w 0x2be064883680ef 0x63a000caa70001 0xdec32a40c985fe 0x124c37185e681b3)))) (q (q (q (w 0x206dc4ab0f82 0x3761968001835e 0x135a072c3d10b6d 0xf7441783010106) (w 0xc0405d8b7481d7 0x3ac3ed87e11516 0x1d0a05dc0dd12c6 0x3ae0c2882f151a)) (q (w 0x1f8418080d916e9 0x2ec4b180eb07ba 0x1bf43d240bb81ba 0x113c16b40d985be) (w 0x1e942e887750532 0x3642e38af31542 0x262c2b4824d06fa 0x52c32740d98876))) (q (q (w 0x14bc16840dd81ce 0x39e2bf85810ac6 0x3ae0a3814304a5 0x15c2076c26f01cd) (w 0x11ec2df40f9822a 0xe442e341038b06 0x40c25084a30576 0x20c4bc8400822b)) (q (w 0x25e455e41378002 0x4dc19986530fc2 0x3243aa41378002 0x296425140c99236) (w 0x61433580c88287 0x52653780708193 0x14ac06480a10266 0x37409b80830002))))) (q (q (q (q (w 0x1444cf40a187ba 0x52439b803f006e 0xf743cc880d105e 0x37400080a103de) (w 0x91c07e4037826e 0x20bc07d83d901e6 0x1a641ee8799101a 0xdc56685d50666)) (q (w 0xde09b83fb026e 0xcda028c15b0899 0x1a5418e85c710c6 0x101423b89f88143) (w 0x3ee23d88628193 0x4f4137879b1485 0xcdc04185d50802 0xdc00080fb0192))) (q (q (w 0x2ae440b40c981ba 0xccc32988f306c2 0x201407e88228267 0x1261b0804881fb) (w 0x3f42538a9507f1 0x51c0d880fd8266 0x20c2ea83d9027a 0x1a642fe86ad041a)) (q (w 0x2b3419988810dae 0x32601b80dd0192 0x203439b80e306e9 0x100413b827304e2) (w 0x20c2ea84dd0112 0x2e643298635043a 0xdc06480010666 0x91c40680488113)))) (q (q (q (w 0x21640c783dd01e6 0x38e44085fd07b2 0xf7440683d90091 0x38c03f80790262) (w 0x2204345833f1116 0x1b5c356820d11de 0xdc0648089159a 0x24d414680ea8093)) (q (w 0x28418087d90fc6 0x63c138813d0fc2 0x18d444085fd0802 0x43e987d71732) (w 0x2384146805480f3 0xc045d0826111a6 0x1e402ac07d0fc2 0x160203cc7810fa6))) (q (q (w 0x1f64116891d083a 0xa3417d885105e2 0x3cc1378059054e 0x22042fe88590802) (w 0x1f4c5cc85ff0c6a 0x1e456680550002 0x194c3c087d301ba 0xdc02483fb0666)) (q (w 0x46c3c480ae8093 0x1ee44cc837901be 0x1562088185094a 0x166073833501b1) (w 0xbcc17b8301187d 0x104402c84fb0512 0x269c1bc8a4680b3 0x109422e84bf0672)))))) (q (q (q (q (q (w 0x4b40ad80711452 0x192433b865300b2 0x63c30886150c1e 0x10ec1ee8055027a) (w 0x156041841101f2 0x3cc106824701f9 0xf6434c86ad027a 0xccc36b85d509ba)) (q (w 0x40418055159a 0xde06e8049006e 0xdc5cc85330fc1 0x1264bc8ba0806f) (w 0x208a01bc0370215 0x16d450c405591a6 0x1e6584837080b3 0x160c1b582bb10d1))) (q (q (w 0xe5c5758ae91056 0x1fe449802280fb 0x2260938695066d 0x15ea050c1d5014d) (w 0x3d40c381ff0036 0x4ea053c009159a 0xc0c3f140af8012 0xaa403740c9851a)) (q (w 0x2c1430c85fd0166 0x1082037c8810f3a 0x2ce2c0857f0a5e 0x216042823b0c05) (w 0x1bcc6094015802a 0x1d3402640d981ee 0x136440869f11e6 0x30e20980c308ad)))) (q (q (q (w 0x28407b80470999 0xcfc5de8a55162e 0x2e64322853b03fe 0x2572023c6d70d5a) (w 0x1a7c27484a7079a 0xe2c40140dd9102 0x3dc05040e38e7a 0x39e0048acc8143)) (q (w 0x672079c52f066d 0x282010c0ad0042 0xe7a050cbbd14aa 0x2764ad88ed013a) (w 0x1de418080af14a1 0x13941d1857c815b 0x39c1378c050a2a 0xccc52883a70dba))) (q (q (w 0x1de418080ad0ee6 0x2b600087770ede 0x19b42d884230689 0xbec30f861b0daa) (w 0x147c243879105fa 0x13d423386590a3a 0x166c0ab8010815f 0x37c144803116a6)) (q (w 0x69438a85fb0d8e 0x16840578097099e 0x215c34586530c8a 0x22041998b9910ca) (w 0x119c0df81a30782 0x460de80a501ce 0x2ba07ac2af0589 0x2c5c05040af87ba))))) (q (q (q (q (w 0x207434d87db034a 0x194c32286ad015e 0x1b5c43288570d16 0xb0c44083331732) (w 0x2e8c03d40a188ce 0x2d4c09e822e80f7 0x25c0d2866701ee 0x2254243898704e6)) (q (w 0x145c5ec80110602 0xb0c0de8467014a 0x194c28380e70346 0x2b403d83330dba) (w 0x295407b81108023 0x1f6c0d281df162e 0x9cc3cc881d0d36 0x22542d6848704e2))) (q (q (w 0x215c5ec80a10602 0x14ec16184670a2e 0x1b74329807b01ce 0x445cc86450666) (w 0x13bc4a540118096 0x17dc48f83390d52 0x191435682fb07aa 0x2944047827104e6)) (q (w 0x1c6c51c8b990dae 0x205c411897d03fe 0x2b429d8aa70f46 0x2b3407b82ae8143) (w 0x7fc00282c9058a 0x205c411871b14aa 0x1914471830101aa 0x294413882730ca6)))) (q (q (q (w 0x25f451c83331732 0x682050c0a1015a 0x2be09e82ef155e 0x2bc38782e9045d) (w 0xb1416480df01ee 0x2e6443286450a36 0x68c40b882303fe 0x2bc11740d581ce)) (q (w 0xb2406f80f7015f 0x2e6432281ff058a 0x11ca07cc3a704e6 0x16b413880f90f22) (w 0x219442b83a709ea 0x15bc06a830108ce 0x28407384670346 0x2a1a008c0ad0022))) (q (q (w 0x9cc05740a1882e 0xe9c16280df01ee 0x39c5cc86450592 0xc045b58aa70346) (w 0x4440a88351042 0xb12008c2c3015a 0x13cc2c740af828a 0x7dc3f240d589f2)) (q (w 0xa4417e891f05f6 0x201424381350f22 0x296411240fd826a 0x6b2085c397147a) (w 0x8b4371411b827a 0x4b646989b913e6 0xfdc237814b11d6 0xa4412480e70f3e))))))))) (q (q (q (q (q (q (q (q (w 0x27cc2538a788263 0x152c102855304b6 0x234c4b9822d027a 0x1ec14882490602) (w 0x194c07e882e8267 0x1b445cc86450666 0x3bc06640fd8dae 0x17fc32280e701be)) (q (w 0x25cc0e8813d0cbe 0x35407e830111a6 0x1b5c36881330522 0x170429d807b1732) (w 0x2e8c41740fd8022 0x5400d80da8267 0x99c464822d046a 0x5d4475875d04ee))) (q (q (w 0x2c5c2b3809b035e 0xc043cf80e703fe 0x11c4518ae50492 0x1ec07380fd12d2) (w 0x191431a83330dd2 0x6e44086931732 0x39c06dc1a301f1 0x208c02387e0826f)) (q (w 0x1dc06d801a808f 0x39c57280470602 0xccc37480fd00f6 0x22ca06dcae511de) (w 0x8d41f080850026 0x23c05c875b162e 0x6fc0ff88791192 0x293c234880309fe)))) (q (q (q (w 0x18d407387a31046 0xf040c28b990c8a 0x4dc243881c8027 0x4c18080770ca6) (w 0x1ec19986e90a0e 0x23ba009c0db0036 0x1ba41808077026e 0x6c00980470666)) (q (w 0x4e03d80e701fa 0x191400dc1351045 0x194c55c80db9732 0x16d441f40fd8666) (w 0x28e4137884f0277 0x440098aa50586 0x3a4515414581fa 0x38e071873d0d1a))) (q (q (w 0x19c402c80f30bb1 0x65c08d897281e7 0x46e45b876d0602 0x39c1fb82910259) (w 0x36c283811b095a 0x36e0a28ae50262 0x93c0478a050231 0xe5c1b5895107a2)) (q (w 0x1f9c09d83368233 0xb9417187f30aca 0x464161800901e6 0x36c55283110df2) (w 0x4400982c3028a 0x3a607488c081b7 0x4665d082790e79 0x3dc0a880030c19))))) (q (q (q (q (w 0x197c350839901de 0x1c9a001cb990bfe 0x234c116854b0aa6 0x2e6432282910036) (w 0xb0c0f5401b81fa 0x15941e887a48237 0x11ac26285c7143a 0x4b40768ba0825b)) (q (w 0x36c00d80130236 0x2ae402340ed8022 0x6c06d83330ca6 0x1f5a076c0ed159a) (w 0x10f208dc7d3026e 0x16d420584810b56 0x9bc00182890166 0xe1d3848901ce))) (q (q (w 0x12b44f98933074d 0x83437f80030ff2 0x6dc052811b026e 0x61436b86ad037a) (w 0x1ba4180807701ce 0x3b407380470666 0x44161801b0622 0x1de2001c0db0026)) (q (w 0x2792008c4671142 0x77c13281110082 0xbec48f861d060e 0x191407b80ef05fa) (w 0x2e6432f80e7074e 0x1dac5d182770522 0x1aa009c7730eba 0x18400981c1000a)))) (q (q (q (w 0x20ba00dcba30006 0x2e8c00d8b25117e 0x994183401b81c2 0x4f435089e50626) (w 0x247c06a81cf019a 0x17fc36880df01de 0x2e6436b865f0c8a 0x4c023c29101ce)) (q (w 0x4e00d800300c2 0x19142ff825f1129 0x112a00dc3010cba 0x1c6c00285bd01fe) (w 0x9c447187790f46 0x28e418b8ab91216 0x1b74329856f0a02 0x2d400180610666))) (q (q (w 0x4e00983330ca6 0x1b4c323839901b1 0x230400d865301de 0x1ae18082911572) (w 0x2ce07380470021 0x18405980470eed 0x1de2009c0130006 0x6e5cc80470036)) (q (w 0xa402780bf06a9 0x4140d484488053 0xbec062404f81be 0x29443cc8b2504e2) (w 0x31a059cba31472 0x14045d180b3164a 0x4c29682c30052 0x2ce070800300c2)))))) (q (q (q (q (q (w 0x2a740f4829f1231 0x22439d8527082e 0x11cc6024089824e 0x9c418082fb0f46) (w 0xccc51c86dd14a2 0x14b40148acd0a02 0x4c059856f00c2 0xa606082c30006)) (q (w 0x2e6442b8645015d 0x7d428a850e815f 0x2a72057c0af10ca 0x2ce0e5850f0436) (w 0xae448a82191031 0x190c16440bf8272 0x7d405f80df009e 0x231c02740bf8586))) (q (q (w 0x72428a8139180a 0x119c05280bf0a1e 0x2cc07381a3037a 0xa400480790586) (w 0xc00980610a5a 0x119c057404b8096 0xc009802901ce 0x28741988796809f)) (q (w 0x1d642a985a10242 0xc0405c89f30996 0x20d44008bb3036e 0x12c044804f13ba) (w 0x68c00180130586 0x118a009c0290012 0x253c0eb40298ada 0x40c2e381150186)))) (q (q (q (w 0x1f428683df005a 0x4c0148525012a 0x2aac0a1402d8006 0xb601686950722) (w 0xb403d80470261 0x2c9c17183568097 0x1aa027c67117ba 0x38c074872d0e42)) (q (w 0x20ac5668291009e 0xb4280853b1122 0x18600180130096 0x11fc08482bb08ad) (w 0x464138800c80d7 0x3640b87a30e7a 0x1de4006806b07bd 0xc3f088030176))) (q (q (w 0x184025802d0026 0x12c00980030092 0xb60d7801a801b 0x14a403d400d801a) (w 0xb400680030026 0xb620789ca801b 0x2c016893f066d 0x7b41988028805b)) (q (w 0x1ac44c6829f0836 0x1260858aad005a 0x12e1ce815f0285 0x14ac54e81e70051) (w 0x12c4ad8391066e 0x7b44474029824e 0x263420d829f0662 0x2c04e404b8d62))))) (q (q (q (q (w 0xc42003c04b000e 0x2402480070052 0xb0c001801300f6 0xdc40724007801a) (w 0x34003846b098a 0x24c2001c0030026 0x4d402a40078002 0x2f2005c291046e)) (q (w 0x2434414400d83a2 0xc4c5a24013904a 0x1394255402981f2 0x37c01d40498602) (w 0x22cc01f8305010a 0x1b41f083c1120a 0x2d140fe8823178a 0x11a43ad826700fe))) (q (q (w 0x8dc4178249149e 0x2e6431a800d0046 0x6dc0d781bf0006 0xee03d81bd014a) (w 0x37c025c1fd0591 0x1b1c01f8305072a 0x5d409e809716a6 0x261c1388273099e)) (q (w 0x2d040248b0500ee 0x6f4052803b0602 0x1ba401182370346 0x2e642ff86450666) (w 0x12a01dc07b0006 0x84443403f81ee 0x2e3a010c08f0b02 0x21e2024c1a1011e)))) (q (q (q (w 0x2a025c23104e2 0x3f40118b990c8a 0x2b04580400b8006 0x1561ea83d30672) (w 0x3d2030c0010145 0x1543f08a550102 0xec36b86ad0c8a 0x9cc02581ff102e)) (q (w 0x2e6431a8829168a 0x30fc411857b00da 0xccc3298ab90006 0xb2402e80148097) (w 0xa3c5ad80a70082 0x7fc2bd8b0503a6 0x1dc5a088d3032a 0x9244b4809b0602))) (q (q (w 0x191419986e90ace 0x5611b8b990bfe 0x68c40b80291045 0x7840a8402981ce) (w 0x6dc010803d0a8a 0x1884305871103e6 0x74c1478b5b026e 0x654582826f04ea)) (q (w 0xc0403b8b4111a6 0x8dc00a81850052 0x1ba4005803b0046 0x2e642ff86350666) (w 0x12c00481a30006 0x5602d82a28017 0x37c00281c30091 0xb14577871b03ea))))))) (q (q (q (q (q (q (w 0xc04471813d1216 0x2c5288a1f0522 0x194c0c88b990c8a 0xa603080030666) (w 0x17dc36c84731749 0x205c17e82fb04e6 0x2ae418b8a390f46 0x2c280803b0ade)) (q (w 0x2d419986dd0ca6 0xa619986530052 0x7dc432821511a1 0x17dc19283508083) (w 0xe9c145827102da 0xc942d840498fc6 0x17dc35b86d90a42 0x10402482fd05f6))) (q (q (w 0x205c2de8c050b92 0x8dc19986dd0f46 0xf401f83948083 0x17dc354803d83e6) (w 0x9cc582807703a6 0xc04469819504e2 0x8dc00d80411682 0x400585010ade)) (q (w 0x17fc32283330dd2 0x39c004803b1732 0x6e01480030046 0x9cc58286210079) (w 0x6540238b5b04e2 0x1e845fc8b410602 0x6c40a88350eee 0x400585010046)))) (q (q (q (w 0xc5cc85ff0c8a 0x151a001c02901ce 0xc005803b0586 0x2e04987728007) (w 0x3ec2e3883b066d 0x8e01780728037 0xa60018033023d 0xa418780010239)) (q (w 0x401187768077 0xc3c014803b0047 0x10c47540298052 0x1ddc0878acd0e9a) (w 0xc3b088810d3e 0x2341f8403b8002 0x1d843bb80730076 0x150a01dc0010006))) (q (q (w 0xf64fa837909e2 0x1cc461896d165e 0xc3b087770052 0x401d8771046e) (w 0x1b4046823e807f 0x18d4039803b007e 0xc3b087771732 0x70c054403b8002)) (q (w 0xfe0018b4b0342 0xc01f87930e89 0xc6a01fc3330ca6 0xfc19987bb16a2) (w 0xfe001803b0052 0x9a4135823504a5 0x9d417d82fd0162 0x24438483170efa))))) (q (q (q (q (w 0x18d401f806d011e 0xec1998b990ca6 0xfe00187b30f5e 0x70c51c826f0041) (w 0x1aac3de4005800a 0x232c06e40218e12 0x194c0108877000a 0xf43da40058666)) (q (w 0x25b450a800516aa 0xa400188c3007e 0x1601d830f0076 0xc00280230065) (w 0x8e00186ca8043 0x1de2002c0050042 0x1ddc002812300ae 0x134c4b740218002))) (q (q (w 0x1de447580070602 0x210c09281230ed2 0x14b401080e70eee 0x32a003c001000a) (w 0x743b489230672 0x18d4440868b01ce 0x1d8400387711732 0x1409180210006)) (q (w 0x28200ec0010eee 0xa60298681020e 0x156431b82730e51 0x23ac26589f30556) (w 0x2dc00e80290ed2 0x234c5828289027a 0x210c01787790602 0x194c11b876b185a)))) (q (q (q (w 0x8400387710666 0x1e00080030ec2 0x763d689e30f79 0x2e8c3db80d30f79) (w 0xc3dd80050246 0x105c0ae84a08043 0x24bc00e80530efa 0x48c003804d094e)) (q (w 0x1401080030f76 0x1c3658007061e 0x3c409940058006 0x1e572800b15ca) (w 0x762e38499027d 0xcda00cc0190ff9 0x303401c8309159e 0x25ac08083e301a2))) (q (q (w 0x240d1803514c6 0x30b417085671086 0xa60d780068043 0x16a41d6814f004d) (w 0x132c4dc89f30fde 0xa43b5877311d6 0xf041fb82490602 0x2b943cf80e70a76)) (q (w 0x44c4b54027800e 0x9c5018aad005a 0xc4401a802115ca 0x1e0038009000a) (w 0x9e0298035010d 0x2092014c0050622 0x2e8c406881d008a 0x2e644b68635001a)))))) (q (q (q (q (q (w 0x1c00285c11186 0x2e014800b01e2 0x234417d82fd01d5 0x9dc4b0823700de) (w 0x1b9434b81cd0ce6 0xc029899500e2 0x4a014c005006a 0x340788c3500de)) (q (w 0xc5cc86350052 0x2e00580070622 0x1dcc3b882850ef1 0x2e003800b0ed6) (w 0x62009c0270009 0x340098ba3101a 0x1c2009cb990c6a 0x2094037877f00a6))) (q (q (w 0x18d400680131746 0x1401a80031732 0x47418880070016 0x3661a806e8017) (w 0x27a009c1af0015 0x249200ccc2d00a6 0x1dc411b8969146a 0x2e6431a862900da)) (q (w 0x1dcc13b80070016 0x14542ba40278026 0x1b240fa80270a1e 0x1dcc13b833311a2) (w 0x4c0038771046e 0x1dc40458772804f 0x9c01a88430032 0x1c00580050622)))) (q (q (q (w 0x6c45940078026 0x4a45318873159a 0x28c446b871b00da 0x200c4c188c312fa) (w 0xd41e087a3186a 0x1c572853b0622 0x642005caa7000a 0x2552009c3330ca6)) (q (w 0x1a5c00ccba11266 0x100200dc2371166 0x154c036857f04de 0x1ab427589551172) (w 0xb72013c2370dae 0x2d6c58282a100ea 0x2e841808b5f052e 0x208c3c888050192))) (q (q (w 0x8dc00d80b1004e 0x1c18880350026 0x6e029800b000a 0x1e8c40b80451045) (w 0xcba013c0050b82 0x4c11b80270032 0x1c2b788c312da 0x12005c00b0036)) (q (w 0x2e003800b065a 0x1e3c15a82e10bb1 0x741ea8acd033a 0x308c30c806d01be) (w 0x17f41888035186a 0x194c55c80051102 0x1c5528ae50666 0x17c00a40198016))))) (q (q (q (q (w 0xc3d1800c802b 0x545cc80130a66 0xc44003800b0032 0x14003832d000a) (w 0x1f9c4fd400b8146 0x2554492855306f2 0x15a4007896a801b 0x3cc02c897f00c6)) (q (w 0x843e08237001a 0xb84004803512d2 0x362b38bbf185a 0xb0403389e10305) (w 0x2e5c42e804f06ae 0x1494294848317ba 0x159c1708bbf001a 0x1c1888c2d1086))) (q (q (w 0x1600581a3000a 0x1418780030255 0x1600180050d96 0xfbc27d4007821a) (w 0xcfc16b80df099a 0x5d4003807a8017 0x1e03d802300f6 0x43bb801101cd)) (q (w 0x9c41398636801b 0x2c140ee82ab016e 0x84c468400f8fc6 0xbf417d8313002e) (w 0x18d442b8865001e 0x3401582371732 0x1d743bb800308ce 0x428080e70ed6)))) (q (q (q (w 0xda000c0ad00c2 0xe0c0a0400d800a 0x3600680a2801f 0x2a14137890f0a05) (w 0x1c3e0807f09d6 0x19c4431838c8023 0x1c000869512b6 0x4c373879e8027)) (q (w 0xcfc1bc80110492 0x30b4421896909b2 0x230c4b688810cf2 0x2e6431a86fb0d5e) (w 0x3408b808301ce 0x303419b4011800a 0x19c41ce8863020e 0xb840d186950026))) (q (q (w 0x210c0018033185a 0x1c0008011001a 0x1a431d8bb88027 0xccc37480090f3e) (w 0xcc61682e1000a 0x1f8a004c3010006 0xb3c06480cf001e 0x2400987c111ce)) (q (w 0x1d943b587790602 0x230c4b689bb0ede 0x3407380050022 0x19c0c140098002) (w 0x160c33889e101ae 0xb842418bdd135e 0xcc0d18c2d1086 0x242928003001a)))))))) (q (q (q (q (w 0x2752004c001000e 0xc404c400f95e6 0x1e7c45d80ab071a 0x1f0403f837f04de) (w 0x20c26c8379001e 0x2e6437d86350cee 0x1445180e712d2 0xb8407980670656)) (q (w 0xcc0d18843185a 0x159c00380090006 0xd5a007c001001a 0x4616d80650456) (w 0x3cc2b1856908c5 0xcc61682e100b2 0x42b380090006 0x5da009c00d000e))) (q (q (w 0x25ac4e4801f004a 0x26544bf800b14f2 0xb840738051097e 0xcac0018033185a) (w 0x159c003884300ce 0x16ba005c0051146 0x2c3cf8bb9031a 0x1f8c09e8289016e)) (q (w 0x1ba400987c1160a 0x25a400783330602 0xb8407982490022 0x2442188a3185a) (w 0x68c07380330ace 0xc00085c1001a 0x4ba000c007000a 0x830f0006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h29 h32 h40 h48 h55 h59 h61 h95 h97 h112 h113 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2392705 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z936 23),Z2088,Z3341⟩,⟨(R u23 Z319 23),Z1224,Z2265,Z3704⟩,⟨Z541,(R u32 (R u29 Z1504 29) 32),Z2594,Z3895⟩,⟨Z722,Z1867,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),(R u34 Z2119 34),Z3493⟩,⟨Z385,(R Z1283 u93 93),(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z564,(R u34 (R u1 Z1668 1) 34),Z2670,Z3920⟩,⟨(R Z772 u111 111),(R Z1901 u97 97),Z2965,Z4013⟩⟩,⟨⟨(R u1 Z205 1),Z1076,Z2174,Z3575⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),(R (R Z2376 u112 112) u126 126),Z3813⟩,⟨(R u29 Z628 29),Z1765,(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z804,Z1958,Z3071,Z4081⟩⟩,⟨⟨Z275,(R u23 Z1132 23),(R u48 Z2224 48),Z3632⟩,⟨Z513,Z1430,(R u48 (R u40 Z2444 40) 48),Z3861⟩,⟨(R Z665 u93 93),(R Z1798 u97 97),Z2779,Z3964⟩,⟨(R u82 Z901 82),(R u40 Z2021 40),(R (R Z3198 u61 61) u64 64),(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z2094,Z3427⟩,⟨Z330,Z1235,Z2276,Z3719⟩,⟨Z545,(R u32 Z1515 32),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z729,Z1877,Z2922,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4161 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),(R u98 Z2145 98),Z3500⟩,⟨(R Z402 u104 104),(R u18 Z1293 18),(R u48 Z2330 48),Z3774⟩,⟨Z600,(R u34 (R Z1729 u2 2) 34),Z2680,Z3928⟩,⟨(R u32 Z783 32),(R u40 (R u34 Z1906 34) 40),Z2971,Z4038⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1103 82),(R Z2195 u59 59),Z3591⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2381 u112 112) u126 126),Z3826⟩,⟨Z633,Z1778,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3949⟩,⟨(R (R Z826 u96 96) u112 112),Z1971,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4095⟩⟩,⟨⟨Z293,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2230 48),Z3641⟩,⟨Z522,(R u29 Z1452 29),(R (R u48 Z2458 48) u64 64),Z3873⟩,⟨(R Z670 u93 93),(R u40 (R u34 Z1811 34) 40),Z2795,Z3971⟩,⟨(R u82 Z907 82),(R u48 (R u40 Z2029 40) 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4147,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),Z2102,Z3462⟩,⟨Z341,(R u29 Z1248 29),(R Z2299 u61 61),Z3735⟩,⟨Z550,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨(R Z749 u31 31),Z1886,(R (R Z2935 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,(R u23 Z1027 23),(R u98 Z2154 98),Z3539⟩,⟨Z406,(R u82 Z1319 82),Z2335,Z3792⟩,⟨Z612,(R u98 Z1739 98),Z2691,Z3933⟩,⟨(R u32 Z789 32),(R u40 (R u34 Z1917 34) 40),Z2990,Z4043⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1113 82),Z2205,Z3613⟩,⟨Z486,Z1370,(R u63 (R u48 Z2392 48) 63),Z3837⟩,⟨Z640,Z1782,(R (R (R Z2752 u113 113) u119 119) u125 125),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2006 u104 104) u111 111),Z3117,Z4104⟩⟩,⟨⟨Z305,(R u32 (R u23 Z1184 23) 32),(R u48 Z2240 48),Z3661⟩,⟨Z529,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2513,Z3879⟩,⟨Z706,(R u98 Z1839 98),(R u40 Z2875 40),Z3976⟩,⟨(R u82 Z914 82),Z2065,Z3323,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4152 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R Z2111 u97 97),Z3467⟩,⟨(R Z352 u87 87),Z1265,Z2311,Z3758⟩,⟨Z557,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2655,Z3916⟩,⟨(R u95 Z758 95),Z1893,(R (R (R Z2960 u113 113) u123 123) u125 125),Z4009⟩⟩,⟨⟨Z185,(R u29 Z1043 29),(R u98 Z2161 98),Z3560⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),(R u48 Z2345 48),Z3801⟩,⟨Z616,Z1746,Z2699,Z3937⟩,⟨(R u32 Z794 32),(R u98 Z1948 98),Z3001,Z4047⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1120 82),(R Z2220 u123 123),Z3617⟩,⟨Z498,Z1423,(R u63 Z2399 63),Z3849⟩,⟨Z651,Z1792,Z2762,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 (R u40 Z2013 40) 48),(R (R Z3122 u123 123) u128 128),Z4109⟩⟩,⟨⟨Z315,(R u23 Z1192 23),Z2253,Z3686⟩,⟨Z533,Z1500,(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z718,Z1852,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3980 u126 126)⟩,⟨(R u23 Z924 23),Z2077,Z3333,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4132 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z941,Z2089,Z3384⟩,⟨(R u23 Z320 23),Z1227,Z2269,Z3706⟩,⟨Z542,(R u29 Z1507 29),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z723,Z1868,Z2912,Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4157 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u34 Z2125 34),Z3495⟩,⟨Z391,(R Z1286 u93 93),(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z2673,Z3921⟩,⟨Z777,(R Z1903 u97 97),Z2966,(R Z4015 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1087 18),Z2185,Z3578⟩,⟨(R u65 Z443 65),Z1341,(R Z2377 u112 112),Z3816⟩,⟨(R u29 Z630 29),Z1766,(R (R Z2724 u55 55) u61 61),Z3942⟩,⟨Z805,(R u40 Z1959 40),Z3085,Z4083⟩⟩,⟨⟨Z277,(R u23 Z1135 23),Z2226,Z3635⟩,⟨Z517,Z1436,(R u48 Z2448 48),Z3864⟩,⟨(R Z667 u93 93),Z1799,Z2782,Z3967⟩,⟨(R u82 Z902 82),(R u48 (R u40 Z2025 40) 48),(R (R Z3199 u61 61) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z2096,Z3441⟩,⟨Z331,(R u29 Z1236 29),Z2281,Z3722⟩,⟨Z546,(R u32 Z1516 32),Z2630,Z3906⟩,⟨Z735,Z1880,Z2932,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u98 Z2148 98),Z3505⟩,⟨(R Z403 u104 104),(R u18 Z1297 18),(R u48 Z2331 48),Z3784⟩,⟨Z601,(R u98 Z1735 98),Z2681,Z3929⟩,⟨(R u48 Z784 48),(R u34 Z1910 34),Z2977,Z4039⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1107 82),(R Z2196 u59 59),Z3594⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R u63 (R u48 Z2385 48) 63),Z3829⟩,⟨(R u29 Z634 29),Z1779,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3950⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1984 u55 55),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4097⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2231,Z3642⟩,⟨Z524,(R u29 Z1453 29),Z2499,Z3874⟩,⟨Z671,(R u98 Z1827 98),(R Z2804 u126 126),Z3973⟩,⟨(R u82 Z909 82),(R u48 (R u40 Z2031 40) 48),Z3317,Z4119⟩⟩⟩,⟨⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u18 Z974 18),Z2103,Z3463⟩,⟨Z344,(R u29 Z1254 29),(R Z2300 u61 61),Z3739⟩,⟨Z551,(R u32 Z1620 32),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3913⟩,⟨(R Z750 u31 31),Z1887,(R (R Z2938 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨Z175,(R Z4166 u126 126),Z175,Z175⟩,(R u29 Z1032 29),(R u98 Z2157 98),Z3540⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2339,Z3794⟩,⟨Z613,(R u98 Z1740 98),Z2692,Z3934⟩,⟨(R u48 Z790 48),(R u98 Z1936 98),Z2991,Z4044⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1114 82),Z2211,Z3614⟩,⟨Z491,(R u95 Z1372 95),(R u63 Z2394 63),Z3841⟩,⟨Z645,Z1789,Z2753,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4106⟩⟩,⟨⟨(R u23 Z308 23),(R u32 (R u23 Z1187 23) 32),(R u48 Z2241 48),Z3668⟩,⟨Z530,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z707,(R u98 Z1840 98),(R u40 Z2878 40),Z3977⟩,⟨(R u82 (R Z916 u66 66) 82),Z2067,Z3325,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R Z2112 u97 97),Z3488⟩,⟨Z353,Z1271,Z2320,Z3759⟩,⟨Z558,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2656,(R Z3917 u126 126)⟩,⟨(R u95 Z762 95),Z1894,(R (R Z2961 u123 123) u125 125),Z4010⟩⟩,⟨⟨(R Z190 u66 66),Z1059,(R u98 Z2163 98),Z3561⟩,⟨(R u1 Z426 1),(R u82 Z1329 82),Z2354,Z3803⟩,⟨Z617,Z1751,Z2700,Z3938⟩,⟨(R u48 Z795 48),(R u98 Z1949 98),Z3007,Z4048⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨(R Z509 u66 66),Z1424,(R u63 Z2401 63),Z3854⟩,⟨Z653,(R Z1794 u97 97),Z2767,(R Z3960 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 (R u40 Z2016 40) 48),Z3194,Z4110⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1197 32),Z2257,Z3696⟩,⟨Z534,(R u32 (R u29 Z1501 29) 32),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨Z719,Z1854,(R (R Z2907 u119 119) u128 128),Z3983⟩,⟨Z926,Z2080,Z3335,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4141,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,Z2091,Z3422⟩,⟨Z322,(R (R Z1229 u87 87) u96 96),(R Z2270 u112 112),Z3716⟩,⟨Z543,(R u29 Z1510 29),(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨Z724,Z1874,Z2920,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1010 82),(R u34 Z2131 34),Z3496⟩,⟨Z400,(R Z1287 u93 93),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z593,(R u34 Z1720 34),Z2678,Z3923⟩,⟨(R u32 Z780 32),(R Z1904 u97 97),Z2968,(R Z4016 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1089 18),(R Z2191 u59 59),Z3579⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2378 u112 112) u126 126),Z3817⟩,⟨Z631,Z1769,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨Z808,(R u40 Z1962 40),(R (R Z3092 u59 59) u64 64),Z4091⟩⟩,⟨⟨Z287,(R u23 Z1141 23),(R u48 Z2228 48),Z3637⟩,⟨Z518,Z1440,(R u48 (R u40 Z2450 40) 48),Z3866⟩,⟨(R Z668 u93 93),(R u40 (R u34 Z1800 34) 40),Z2783,Z3969⟩,⟨(R u82 Z903 82),(R u48 (R u40 Z2026 40) 48),(R (R Z3200 u61 61) u64 64),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4145,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z964 u87 87),Z2097,Z3446⟩,⟨Z333,(R u29 Z1242 29),Z2283,Z3724⟩,⟨Z547,(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3907⟩,⟨(R Z747 u31 31),Z1881,(R (R Z2933 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u98 Z2151 98),Z3536⟩,⟨(R Z404 u104 104),(R u18 Z1306 18),(R u48 Z2332 48),Z3787⟩,⟨Z606,(R u98 Z1736 98),Z2682,Z3930⟩,⟨(R u32 Z785 32),(R u34 Z1911 34),Z2978,Z4040⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1108 82),Z2198,Z3595⟩,⟨(R u65 Z452 65),(R u95 Z1368 95),(R u63 (R u48 Z2388 48) 63),Z3830⟩,⟨(R u29 Z637 29),Z1780,(R (R Z2749 u113 113) u119 119),Z3951⟩,⟨Z830,Z1997,Z3111,(R Z4101 u126 126)⟩⟩,⟨⟨Z300,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2235 48),Z3644⟩,⟨Z525,(R u29 Z1455 29),Z2511,Z3875⟩,⟨Z698,(R u98 Z1828 98),(R Z2805 u126 126),Z3974⟩,⟨(R u82 Z910 82),(R u40 Z2034 40),Z3318,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4149,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z2106,Z3464⟩,⟨(R Z347 u87 87),Z1259,(R Z2302 u61 61),Z3745⟩,⟨Z554,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2647,Z3914⟩,⟨(R u95 Z753 95),Z1888,Z2948,Z4007⟩⟩,⟨⟨⟨Z176,(R Z4167 u126 126),Z176,Z176⟩,(R u29 (R u23 Z1037 23) 29),(R u98 Z2158 98),Z3543⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),(R u48 Z2341 48),Z3799⟩,⟨Z614,(R u98 Z1742 98),Z2696,Z3935⟩,⟨(R u32 Z791 32),(R u98 Z1937 98),Z2994,Z4045⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z492,(R u95 Z1379 95),(R u63 Z2396 63),Z3847⟩,⟨Z646,Z1790,Z2755,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4107⟩⟩,⟨⟨(R u23 Z310 23),(R u32 (R u23 Z1190 23) 32),(R u48 Z2242 48),Z3670⟩,⟨Z531,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z710,(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),Z3978⟩,⟨Z917,Z2070,Z3327,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R Z2114 u97 97),Z3489⟩,⟨Z380,Z1277,(R (R Z2323 u111 111) u125 125),Z3760⟩,⟨Z560,(R u34 (R u1 Z1663 1) 34),Z2664,Z3918⟩,⟨(R u95 Z764 95),Z1898,(R (R Z2963 u113 113) u125 125),Z4011⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1070 u87 87) u93 93),Z2166,Z3572⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2362,Z3806⟩,⟨Z618,Z1754,Z2706,(R Z3939 u126 126)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1950 98),(R Z3016 u126 126),(R Z4049 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1126,(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨(R Z510 u66 66),Z1428,(R u63 Z2402 63),Z3858⟩,⟨Z657,(R Z1795 u97 97),Z2768,Z3961⟩,⟨(R u18 Z891 18),(R u48 (R u40 Z2019 40) 48),Z3195,Z4111⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1199 32),Z2258,Z3697⟩,⟨Z536,(R u32 (R u29 Z1502 29) 32),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z720,Z1860,(R (R Z2908 u104 104) u119 119),Z3984⟩,⟨(R u23 Z934 23),Z2083,Z3337,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2093,Z3424⟩,⟨Z328,(R (R Z1230 u87 87) u96 96),(R Z2275 u112 112),Z3718⟩,⟨Z544,(R u32 Z1513 32),(R (R Z2619 u55 55) u59 59),Z3899⟩,⟨Z726,Z1875,Z2921,Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u34 Z2134 34),Z3498⟩,⟨(R Z401 u104 104),Z1288,Z2329,Z3773⟩,⟨Z599,(R u34 Z1726 34),Z2679,Z3926⟩,⟨(R u48 Z781 48),Z1905,Z2969,Z4036⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1094 18),(R Z2193 u59 59),Z3589⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2379 u112 112) u126 126),Z3823⟩,⟨(R u29 Z632 29),Z1777,Z2736,Z3947⟩,⟨Z814,(R u40 Z1965 40),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4093⟩⟩,⟨⟨Z288,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u48 Z2229 48),Z3639⟩,⟨Z519,(R Z1442 u96 96),(R u48 (R u40 Z2453 40) 48),Z3868⟩,⟨(R Z669 u93 93),(R u40 (R u34 Z1810 34) 40),Z2789,Z3970⟩,⟨(R u82 Z906 82),(R u48 (R u40 Z2028 40) 48),(R (R Z3201 u61 61) u64 64),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u87 87),Z2100,Z3460⟩,⟨Z335,(R u29 Z1247 29),(R Z2297 u61 61),Z3733⟩,⟨Z548,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3908⟩,⟨(R Z748 u31 31),Z1882,(R (R Z2934 u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨Z139,(R Z4164 u126 126),Z139,Z139⟩,(R u29 (R u23 Z1025 23) 29),(R u98 Z2152 98),Z3538⟩,⟨(R Z405 u104 104),(R u82 Z1316 82),(R u48 Z2333 48),Z3789⟩,⟨Z607,(R u98 Z1737 98),Z2690,Z3932⟩,⟨(R u48 (R u32 Z787 32) 48),(R u40 (R u34 Z1916 34) 40),Z2989,Z4042⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1109 82),Z2200,Z3596⟩,⟨Z455,Z1369,(R u63 (R u48 Z2390 48) 63),Z3835⟩,⟨(R u29 Z638 29),Z1781,(R (R Z2750 u119 119) u125 125),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3112,Z4103⟩⟩,⟨⟨Z302,Z1182,(R u48 Z2236 48),Z3651⟩,⟨Z528,(R u29 Z1464 29),Z2512,Z3876⟩,⟨Z702,(R u98 Z1829 98),Z2859,Z3975⟩,⟨(R u82 Z912 82),Z2064,Z3319,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4151 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),Z2109,Z3465⟩,⟨(R Z349 u87 87),Z1264,Z2307,Z3756⟩,⟨Z556,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2652,Z3915⟩,⟨(R u95 Z756 95),Z1892,(R (R (R Z2959 u113 113) u123 123) u125 125),Z4008⟩⟩,⟨⟨Z184,(R u29 (R u23 Z1038 23) 29),(R u98 Z2160 98),Z3553⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),(R u48 Z2343 48),Z3800⟩,⟨Z615,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3936⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1938 98),Z2995,Z4046⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨Z497,(R Z1391 u123 123),(R u63 Z2398 63),Z3848⟩,⟨Z648,Z1791,Z2761,Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2010 u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z4108⟩⟩,⟨⟨(R u23 Z314 23),(R u32 (R u23 Z1191 23) 32),Z2252,Z3684⟩,⟨Z532,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z711,(R Z1850 u104 104),Z2898,Z3979⟩,⟨(R u23 Z922 23),Z2076,Z3328,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R Z2115 u97 97),Z3491⟩,⟨Z382,(R Z1282 u93 93),(R Z2324 u111 111),Z3762⟩,⟨Z562,(R u34 (R u1 Z1666 1) 34),Z2665,Z3919⟩,⟨(R u95 Z767 95),(R Z1900 u97 97),(R (R (R Z2964 u113 113) u123 123) u125 125),Z4012⟩⟩,⟨⟨Z194,(R (R Z1071 u87 87) u93 93),Z2170,Z3574⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),Z2364,Z3810⟩,⟨(R u29 Z621 29),Z1763,(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1955 u104 104),(R Z3017 u126 126),Z4079⟩⟩,⟨⟨Z244,(R u23 Z1130 23),Z2223,Z3620⟩,⟨Z512,Z1429,(R u48 (R u40 Z2440 40) 48),Z3860⟩,⟨Z659,(R Z1796 u97 97),Z2776,Z3962⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 (R u40 Z2020 40) 48),Z3196,Z4112⟩⟩,⟨⟨Z318,(R u32 Z1200 32),Z2259,Z3703⟩,⟨Z539,(R u32 (R u29 Z1503 29) 32),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨Z721,Z1866,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3991⟩,⟨(R u23 Z935 23),Z2086,Z3339,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
