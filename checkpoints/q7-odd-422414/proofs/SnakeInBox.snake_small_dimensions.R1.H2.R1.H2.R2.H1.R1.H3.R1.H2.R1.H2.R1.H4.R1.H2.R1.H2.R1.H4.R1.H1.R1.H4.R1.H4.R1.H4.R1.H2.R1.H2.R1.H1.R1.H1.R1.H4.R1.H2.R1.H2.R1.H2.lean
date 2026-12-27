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
private def s2400002 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136353804124246) (lf 155655) (lf 155655)) (lf 1876149) (lf 925773) (lf 16376496348)) (node (lf 5301723147) (lf 401453) (lf 1777753) (lf 3522881)) (node (lf 47832446984199) (lf 136901614182553) (lf 6241853473) (lf 3424633)) (node (lf 121506572230805) (lf 729161) (lf 16175177963) (lf 10604027934))) (node (node (node (lf 11208302727) (lf 16643981413) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 120410953392339) (lf 3482023)) (node (lf 927828394321764486) (lf 3691421747) (lf 136903762043033) (lf 3244369)) (node (lf 118208171532423) (lf 4094009373) (lf 1892455) (lf 10939924496)) (node (lf 10551960966121102950414) (lf 99740291179273090748661770) (lf 132506990739632) (lf 1335397))) (node (node (lf 1138699) (lf 368683) (lf 6241820755) (lf 3178789)) (node (lf 5570256915) (lf 7852236853) (lf 121510733373595) (lf 3440993)) (node (lf 1269787) (lf 827477) (lf 66527500755017) (lf 10201096216)) (node (lf 2214830105) (lf 1053962173398212746) (lf 16309174450) (lf 12214640694))) (node (node (lf 7453250302387237781643) (lf 15906218155) (lf 48934106587159) (lf 3408183)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 14832853149) (lf 3391851)) (node (lf 120407194837147) (lf 118211393167559) (lf 9150634525732254580904) (lf 117658213859356)) (node (lf 319523) (lf 5302214727) (lf 2039929) (lf 117661569302606)))) (node (node (node (node (lf 1335431) (lf 128657491050586) (lf 1335431) (lf 1335431)) (lf 6912548903) (lf 12396716463577138528272) (lf 134156258083004)) (node (lf 5301854223) (lf 401425) (lf 5973401625) (lf 3293509)) (node (lf 87421443301523) (lf 4094058523) (lf 63229100089443) (lf 3219847)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 15906726061) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 133056342933606) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 120410819158163) (lf 3162383)) (node (lf 97317584773261) (lf 7717937171) (lf 977398781112287384) (lf 3359063)) (node (lf 7895918115861830975622) (lf 1499295) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 10805829775) (lf 113813212455051) (lf 1990771) (lf 15704342563))) (node (node (lf 2885902347) (lf 7181000715) (lf 14564368595) (lf 3326245)) (node (lf 10403111059) (lf 16443154611) (lf 120960977617050) (lf 3162467)) (node (lf 50029725442067) (lf 1876169) (lf 108807456308923179341512744) (lf 10201374744)) (node (lf 2214797329) (lf 7315497035) (lf 66528305913909) (lf 131953610063926))) (node (node (lf 95118293049483) (lf 12684992653) (lf 12617996333166656798742) (lf 3522871)) (node (lf 1237015) (lf 12416639143) (lf 778331) (lf 3285391)) (node (lf 120407194820747) (lf 118210990497927) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 1368227) (lf 12322848423038629232654) (lf 206716307144792) (lf 126457662455886)))) (node (node (node (node (lf 89070240874630) (lf 15435874405) (lf 89070240874630) (lf 89070240874630)) (lf 6912532487) (lf 63228026200147) (lf 3187075)) (node (lf 87420906365063) (lf 7583703081) (lf 66526426865689) (lf 3342663)) (node (lf 100615985504407) (lf 172627352502298) (lf 1876069) (lf 3408255)) (node (lf 8117414155484147122316) (lf 1044953874296258696) (lf 15906480301) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 136355146301546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 133605092909203) (lf 3293463)) (node (lf 792721505079378060) (lf 133602945163411) (lf 51133398278171) (lf 3359067)) (node (lf 84122774184073) (lf 21475328032) (lf 15571148998) (lf 131951059927056)) (node (lf 720663361889681550) (lf 129207314800843) (lf 1666395641519816754) (lf 16241279011))) (node (node (lf 11476770955) (lf 1417261) (lf 14832836821) (lf 3408175)) (node (lf 14161240211) (lf 12685058197) (lf 6241869909) (lf 3359079)) (node (lf 50029859659795) (lf 125358554317000) (lf 132506789404841) (lf 131951596797976)) (node (lf 88521357631641) (lf 14832738507) (lf 136905641320661) (lf 14362001475))) (node (node (lf 918828891648401546) (lf 3288686607) (lf 119311441649815) (lf 3506491)) (node (lf 47830836387863) (lf 12282290327) (lf 6376087639) (lf 3391859)) (node (lf 981870491076804746) (lf 127007486173319) (lf 15839617226) (lf 136349911810076)) (node (lf 1384611) (lf 13893189774) (lf 136905641107641) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 16107044965) (lf 4764852231) (lf 4764852231)) (lf 127005875314855) (lf 63228026183699) (lf 3293443)) (node (lf 113810124955783) (lf 131953275011240) (lf 136903762043093) (lf 3342667)) (node (lf 118209782161559) (lf 499765) (lf 958565) (lf 3539327)) (node (lf 18144022421519) (lf 50033081278475) (lf 7584161841) (lf 14362632278))) (node (node (lf 92919001391241) (lf 15637881001) (lf 1089988771796639890) (lf 3440927)) (node (lf 1812127763) (lf 1089971177395601554) (lf 12765570287955624935450) (lf 3244381)) (node (lf 7969822190145161576596) (lf 614467) (lf 127558852591782) (lf 86871619387416)) (node (lf 2214846489) (lf 1053962173398221003) (lf 16376553682) (lf 12214362166))) (node (node (lf 13624270987) (lf 90673421238059478307651596) (lf 14832803989) (lf 3522863)) (node (lf 46731190542357) (lf 1499191) (lf 14832853205) (lf 3178857)) (node (lf 6107127827) (lf 56630687948871) (lf 136905372803241) (lf 10469269532)) (node (lf 88521290514584) (lf 14832738445) (lf 16712114389) (lf 15704342595))) (node (node (lf 2080514063) (lf 166029477363726) (lf 118761685926038) (lf 3408193)) (node (lf 47832446984211) (lf 101717107875993) (lf 6376054815) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 1035945575462789254) (lf 15772237994) (lf 10603749406)) (node (lf 1482921) (lf 647241) (lf 136904768684216) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630559834) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 925769) (lf 16376496316)) (node (lf 2080497671) (lf 7583703085) (lf 5973401685) (lf 3547567)) (node (lf 84022336846697872777953286) (lf 833265998702641304) (lf 761889) (lf 3449251)) (node (lf 103914386186381) (lf 860233) (lf 132507057873101) (lf 15369224222))) (node (node (node (lf 13355786375) (lf 16644874360) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 133605092925651) (lf 3514795)) (node (lf 927828394254614662) (lf 7717953587) (lf 136903762026649) (lf 3162451)) (node (lf 118209782210711) (lf 12685058205) (lf 57731273482279) (lf 100065222246416)) (node (lf 10551960965571011592206) (lf 99740291233316286277107722) (lf 16175169712) (lf 1876131))) (node (node (lf 1812062219) (lf 7181017131) (lf 7852433491) (lf 3195173)) (node (lf 10403094675) (lf 12416622771) (lf 120410684874907) (lf 3490145)) (node (lf 2080612379) (lf 11953940565911115726914) (lf 66527500754985) (lf 113259898847256)) (node (lf 2214830105) (lf 1679437) (lf 2007157) (lf 15369420854))) (node (node (lf 1155085) (lf 12685025453) (lf 47834326425623) (lf 3424567)) (node (lf 117108525703317) (lf 12416639155) (lf 14832803997) (lf 3457387)) (node (lf 120407060603027) (lf 127007486189767) (lf 9150666052578913616040) (lf 119857237147676)) (node (lf 352291) (lf 5302214671) (lf 66528306077785) (lf 119860592590926)))) (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 56628540153895) (lf 1728595) (lf 134156258083004)) (node (lf 81605370651179753903570950) (lf 925745) (lf 66526426882073) (lf 3342661)) (node (lf 100615582834835) (lf 4093992987) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 16175177933) (lf 133051511095326))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 133604958691475) (lf 3162391)) (node (lf 6493974569610265067656) (lf 92487031301390908245950482) (lf 1117012018828214424) (lf 3408215)) (node (lf 7896026202252887867526) (lf 1491102) (lf 1612345848116068390) (lf 9664503824)) (node (lf 10671579287) (lf 129207314784459) (lf 64329148555315) (lf 15704809578))) (node (node (lf 5033385995) (lf 129204227498123) (lf 14832804051) (lf 3211559)) (node (lf 12013723795) (lf 12685090997) (lf 120960977551514) (lf 3260771)) (node (lf 1946378251) (lf 1745101) (lf 108807751488355205353373736) (lf 15369175064)) (node (lf 2214797329) (lf 761933) (lf 13724904574675183108148) (lf 133053121708086))) (node (node (lf 95118293082253) (lf 15906349229) (lf 12617996332616565440534) (lf 3359035)) (node (lf 17044108140563) (lf 12416639127) (lf 778327) (lf 3375473)) (node (lf 711654513434574986) (lf 127007083520135) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 1400995) (lf 113813078204559) (lf 206716307046488) (lf 128656685744206)))) (node (node (node (node (lf 1105927) (lf 15436914790) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 63228026216531) (lf 3195139)) (node (lf 113809185431687) (lf 132503030833297) (lf 8120901705) (lf 3162443)) (node (lf 118208171548823) (lf 172627352436762) (lf 827491) (lf 3441023)) (node (lf 8117414157133615890572) (lf 1663051) (lf 8855504637150434525356) (lf 13825064995))) (node (node (node (lf 84122371432583) (lf 133057014022256) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 133605361344659) (lf 3391773)) (node (lf 792721505079378056) (lf 819754100241744018) (lf 51133398212635) (lf 3391835)) (node (lf 119307280490633) (lf 175925887369248) (lf 15571148966) (lf 133050571571216)) (node (lf 1318945) (lf 120410416439435) (lf 1666395641519685682) (lf 16241680498))) (node (node (lf 13624254603) (lf 7315234859) (lf 16443449557) (lf 3440943)) (node (lf 14161436819) (lf 16443220149) (lf 6241869901) (lf 3408231)) (node (lf 2080595979) (lf 1630279) (lf 136904835915977) (lf 133051108442136)) (node (lf 88521357631633) (lf 15906480331) (lf 136905641320629) (lf 14630469699))) (node (node (lf 918828892453707914) (lf 3288653839) (lf 118211661586583) (lf 3522875)) (node (lf 47832447000599) (lf 828762948696850582) (lf 6376087631) (lf 3424627)) (node (lf 981871590588432522) (lf 127008023044231) (lf 15839617194) (lf 10603487262)) (node (lf 1417379) (lf 13893157006) (lf 136905574121688) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 16108003440) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 102157552558725185994768402) (lf 3326211)) (node (lf 711647915559436422) (lf 131953275011216) (lf 119311441764505) (lf 3457359)) (node (lf 100615985488019) (lf 499757) (lf 1908965) (lf 83572547584016)) (node (lf 17044242358287) (lf 58829174300683) (lf 1657386792527921200) (lf 14630469667))) (node (node (lf 110511187435657) (lf 15637749897) (lf 1089990970819895442) (lf 3473695)) (node (lf 3422740499) (lf 1482805) (lf 12765570287405265141786) (lf 3342685)) (node (lf 7969822186296669536392) (lf 680003) (lf 15503769766) (lf 10200834072)) (node (lf 2214846489) (lf 981897982156300426) (lf 16376553650) (lf 113261912113206))) (node (node (lf 11476885643) (lf 11879686315) (lf 16443416725) (lf 3162419)) (node (lf 86321931657363) (lf 170427993702438) (lf 121510733455517) (lf 3211625)) (node (lf 6107127819) (lf 56630151012359) (lf 132506789159081) (lf 10940022812)) (node (lf 88521290514576) (lf 15906480269) (lf 16712114357) (lf 16107044931))) (node (node (lf 5301739535) (lf 166029477330958) (lf 972895731106496662) (lf 3440961)) (node (lf 30238650327047) (lf 136901614297257) (lf 6375989279) (lf 3252619)) (node (lf 121506840682651) (lf 1646665) (lf 1941613) (lf 113260301500446)) (node (lf 1876137) (lf 925775) (lf 16443613405) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 15369715802) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 598033) (lf 16376365244)) (node (lf 43432789794823) (lf 401449) (lf 5973401673) (lf 3178821)) (node (lf 84023517438318590189256710) (lf 1116994424628740264) (lf 729121) (lf 3539321)) (node (lf 121506572230797) (lf 14564270279) (lf 132507057873069) (lf 126454441230366))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 118211795902611) (lf 3547567)) (node (lf 79724190736521) (lf 3691405331) (lf 136903761928345) (lf 3293523)) (node (lf 118209782145159) (lf 12684992669) (lf 56631493189671) (lf 113259361976336)) (node (lf 10805829787) (lf 120410416455883) (lf 16175136944) (lf 15435874339))) (node (node (lf 2885804043) (lf 352267) (lf 7852466261) (lf 3260709)) (node (lf 12013707411) (lf 12685058227) (lf 120960977617098) (lf 3514795)) (node (lf 50029859676187) (lf 1679561) (lf 66528037642313) (lf 117657945423896)) (node (lf 2214830097) (lf 630859) (lf 66528306159701) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 11879686285) (lf 12617996333166656897094) (lf 3473719)) (node (lf 954862087250813074) (lf 101717107957927) (lf 14832738461) (lf 3178861)) (node (lf 120407060603019) (lf 113812943986823) (lf 1925227) (lf 10469810204)) (node (lf 417827) (lf 5302181903) (lf 1693419988130267224) (lf 13825253454)))) (node (node (node (node (lf 1335435) (lf 133055537627226) (lf 1335435) (lf 1335435)) (lf 3691307015) (lf 50033618231379) (lf 3129438)) (node (lf 87420906365067) (lf 7583703057) (lf 8120901717) (lf 3162439)) (node (lf 118207768879251) (lf 3422904347) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 16175177901) (lf 136350046027806))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 133605361377491) (lf 3211543)) (node (lf 720655664502898824) (lf 133602945179827) (lf 1794139) (lf 3424599)) (node (lf 7896026205551422750854) (lf 4094042145) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 10671579279) (lf 120410282221707) (lf 64329148424243) (lf 16107044899))) (node (node (lf 9597722763) (lf 94569476931722) (lf 16443416787) (lf 3457325)) (node (lf 14161207443) (lf 12416622741) (lf 120410617757850) (lf 3309923)) (node (lf 6107144219) (lf 1876173) (lf 136905372803303) (lf 126454038577176)) (node (lf 270361) (lf 893005) (lf 13724918087123332661300) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 15906218125) (lf 119311441748167) (lf 3391803)) (node (lf 17044108140551) (lf 101717107859607) (lf 778319) (lf 3457393)) (node (lf 981871590655615122) (lf 127008023109831) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 1466531) (lf 13893189830) (lf 136905641238745) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 88859811120682653817520134) (lf 50033618214931) (lf 3227907)) (node (lf 113810124972175) (lf 132503030800529) (lf 5973286937) (lf 3244363)) (node (lf 100615582834823) (lf 172626681348122) (lf 860261) (lf 3473791)) (node (lf 1302559) (lf 50033081294923) (lf 1974385) (lf 13825761358))) (node (node (node (lf 92918464454791) (lf 136355548954736) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 1089990970954121427) (lf 3359007)) (node (lf 792721505079361672) (lf 1089971177462849698) (lf 12765570287955625001034) (lf 3490139)) (node (lf 6789122479188201341064) (lf 21475229728) (lf 127558852591782) (lf 136349106503696)) (node (lf 2214846493) (lf 129206509461643) (lf 1666395090623021106) (lf 16643981347))) (node (node (lf 10403045515) (lf 4094042157) (lf 14564368533) (lf 3457327)) (node (lf 7748434236364146507923) (lf 16443154581) (lf 6241869853) (lf 3424615)) (node (lf 50029859659787) (lf 47834058006599) (lf 136904835915945) (lf 136349643374616)) (node (lf 88521357598865) (lf 13758980237) (lf 16443662549) (lf 1876035))) (node (node (lf 1171471) (lf 2886000655) (lf 118761685926086) (lf 3350935)) (node (lf 30238650327059) (lf 101717107974297) (lf 6376087583) (lf 3277173)) (node (lf 1286173) (lf 963883583378350214) (lf 129758144315562) (lf 10940039198)) (node (lf 1482915) (lf 113813011087502) (lf 136905574121656) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 819747502366670982) (lf 102158438002440724053245970) (lf 3350935)) (node (lf 927820697673220230) (lf 131953274978448) (lf 136903762043081) (lf 3490127)) (node (lf 118208171532435) (lf 499741) (lf 1941733) (lf 85771570872336)) (node (lf 10551960966121102983190) (lf 58829979607051) (lf 132507057856689) (lf 14631067738))) (node (node (lf 900812294115631238) (lf 8560118009301034123400) (lf 1744981) (lf 3490079)) (node (lf 5570224147) (lf 4094074931) (lf 121510733439179) (lf 3318163)) (node (lf 7969822190145161576584) (lf 811075) (lf 1908841) (lf 10939990040)) (node (lf 2214846481) (lf 1053955576194228362) (lf 134156727763122) (lf 117659958689846))) (node (node (lf 13624369291) (lf 12684992683) (lf 9003002018649834406036) (lf 3309875)) (node (lf 99516339626131) (lf 170427993702422) (lf 14832853197) (lf 3342697)) (node (lf 87421711769747) (lf 56630687883271) (lf 136904835670185) (lf 100066027552796)) (node (lf 88521156264080) (lf 1062970472097464460) (lf 16443416757) (lf 16241279043))) (node (node (lf 2080497675) (lf 166029074677774) (lf 118761685827734) (lf 3473729)) (node (lf 47830836371463) (lf 136901614297241) (lf 778273) (lf 3375481)) (node (lf 86322065875085) (lf 598087) (lf 62129722712109) (lf 117658348077086)) (node (lf 1482925) (lf 647185) (lf 16443482301) (lf 131955757547606))))) (node (node (node (node (node (lf 1204359) (lf 126458467762266) (lf 1204359) (lf 1204359)) (lf 3691323431) (lf 925713) (lf 15839494332)) (node (lf 5301723143) (lf 7583703081) (lf 8120901719) (lf 3227973)) (node (lf 84023517546404981246148614) (lf 4094058539) (lf 1585318752055656480) (lf 3187075)) (node (lf 121506572181645) (lf 15638012103) (lf 15906726093) (lf 128653464518686))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 133605361361107) (lf 3383707)) (node (lf 97316511015053) (lf 7717969971) (lf 1117012018962530504) (lf 3342675)) (node (lf 6715326495144419672198) (lf 103915929829532) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 10805829783) (lf 129206509478091) (lf 132506990739632) (lf 15436374118))) (node (node (lf 5033287691) (lf 876587) (lf 7852499029) (lf 3309861)) (node (lf 14161191059) (lf 12148170901) (lf 990912328639266970) (lf 3539297)) (node (lf 1946378259) (lf 1745097) (lf 66528037642281) (lf 119856968712216)) (node (lf 270365) (lf 6241755211) (lf 66528306159669) (lf 128655075131446))) (node (node (lf 112709673787531) (lf 15906250925) (lf 12617996333166656897046) (lf 3506487)) (node (lf 954862087519248530) (lf 101717107957911) (lf 995415378645057692) (lf 3342701)) (node (lf 120407194820755) (lf 127008023060679) (lf 1630362445917470794) (lf 15369207836)) (node (lf 811043) (lf 43435743043599) (lf 206716307144808) (lf 15369617486)))) (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 6912663591) (lf 63227757764691) (lf 3162371)) (node (lf 113809185431691) (lf 7583703085) (lf 5973385241) (lf 3211591)) (node (lf 87421443301511) (lf 172627352502314) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 132507057627309) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 120410953375891) (lf 3277079)) (node (lf 792713258540826760) (lf 133602810945683) (lf 51133398278219) (lf 3490135)) (node (lf 1253401) (lf 21475328048) (lf 128108608413863) (lf 128652524994576)) (node (lf 10671546511) (lf 129206375243915) (lf 1666395641519816786) (lf 16107462768))) (node (node (lf 10403029131) (lf 128654404575394) (lf 14295916693) (lf 3359023)) (node (lf 12013756563) (lf 16443187381) (lf 1810525) (lf 3342691)) (node (lf 2080595987) (lf 1876181) (lf 132506789404873) (lf 128653061865496)) (node (lf 270353) (lf 630797) (lf 16712114419) (lf 13825065027))) (node (node (lf 112711552868493) (lf 3288686631) (lf 119311441748119) (lf 3473723)) (node (lf 30238650343447) (lf 12282388631) (lf 778271) (lf 3482023)) (node (lf 981871590655615114) (lf 118211393151111) (lf 130307900137643) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 136905641238713) (lf 133054732320846)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 100616656707719) (lf 63227757748243) (lf 3260675)) (node (lf 113810124955787) (lf 97318323159184) (lf 8120901657) (lf 3293515)) (node (lf 118207768879239) (lf 1548349) (lf 893029) (lf 3506559)) (node (lf 18144022454287) (lf 58829979639883) (lf 7584194665) (lf 14362001443))) (node (node (node (lf 92919001325703) (lf 136355683172466) (lf 92919001325703) (lf 92919001325703)) (lf 12416524425) (lf 981902380739747986) (lf 3408159)) (node (lf 1204243) (lf 1089970077883973778) (lf 12765570287955625000986) (lf 3539291)) (node (lf 7969714099905612644488) (lf 581699) (lf 127558852591782) (lf 85772107743256)) (node (lf 2214846493) (lf 129207314768011) (lf 134706483585203) (lf 16644333688))) (node (node (lf 11476787339) (lf 7315267629) (lf 16443482325) (lf 3506479)) (node (lf 15944596496403) (lf 9002857885867424759956) (lf 12839352759550854397980) (lf 3457383)) (node (lf 6107160603) (lf 56630687899719) (lf 136905372803273) (lf 86871887822876)) (node (lf 88521223381137) (lf 15906611405) (lf 16443662517) (lf 15435874371))) (node (node (lf 17043571204107) (lf 166029477363750) (lf 972895731106496662) (lf 3375425)) (node (lf 47830836371475) (lf 136901614297269) (lf 6376054863) (lf 3309941)) (node (lf 85837127663781805736280084) (lf 1035941177416278150) (lf 129758144315562) (lf 100066161770526)) (node (lf 1417385) (lf 647245) (lf 136905573990584) (lf 15369683030)))) (node (node (node (node (lf 9597689991) (lf 16242221170) (lf 9597689991) (lf 9597689991)) (lf 1035920284480454790) (lf 102158438020455122562727954) (lf 3449251)) (node (lf 927828394321764490) (lf 1466419) (lf 119311441666201) (lf 3178833)) (node (lf 118209782145171) (lf 4094074909) (lf 2007269) (lf 86871082516496)) (node (lf 10551960966121102983182) (lf 99739700883462732043010058) (lf 16175169768) (lf 1876003))) (node (node (lf 900812294652502150) (lf 1400875) (lf 5973385299) (lf 3522847)) (node (lf 3422773267) (lf 7852171315) (lf 121510733439131) (lf 3375457)) (node (lf 7969822190145161560200) (lf 630857) (lf 66528037642343) (lf 100065759117336)) (node (lf 270367) (lf 1053962173263995018) (lf 134156727763122) (lf 119858981978166))) (node (node (lf 13624500363) (lf 11611234445) (lf 1761367) (lf 3359031)) (node (lf 117108525670547) (lf 170427993604118) (lf 121510733389981) (lf 3359083)) (node (lf 87421711769739) (lf 98531217785703672605851654) (lf 8855486620552901755048) (lf 113260167282716)) (node (lf 1335331) (lf 1695823) (lf 9150688575524852891828) (lf 16643981379))) (node (node (lf 43432789794827) (lf 1450033) (lf 118211594469526) (lf 3506497)) (node (lf 47832447049751) (lf 136901614280857) (lf 761945) (lf 3408249)) (node (lf 103914386186389) (lf 7047028807) (lf 13429734148748914294828) (lf 119857371365406)) (node (lf 1876141) (lf 7583948817) (lf 15906611389) (lf 133055269191766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fc241cc42d08e9 0x1b4241dc83507f6 0x1c3c31a46d18e1e 0x67441ec6770c6b) (w 0x1b543818652907f 0x210e02b83f09083 0x1d42422c70f0ced 0x672423c835092e)) (q (w 0x13a40df884982ae 0x1a02425c80f0f1a 0x213619a86818c4a 0x18f419a86230cfd) (w 0x21463818700909f 0x941f948538cf6 0x215e24f835090ab 0x1b0242cc70f0c9d))) (q (q (w 0x1832380c7010e06 0x1bf2313c6270e1a 0x1c3c386485b8e1e 0x217e30686bf10bb) (w 0x19aa430c6d10df9 0x101c38f466b8e1e 0x1af432348638f12 0x21961a181ef0d12)) (q (w 0x1bf236bc6210dad 0x219e306885d90ba 0xcd4327c8450c9d 0x216e42d865e90d3) (w 0xfb2435c3b10989 0xdb41f6486d86a6 0x21c6117856290df 0x132c439c05507e1)))) (q (q (q (w 0x21de1d383f090eb 0xfca43cc6250c7d 0x83c13b487b8126 0x21fe01383f290fb) (w 0x1db2440c28b0669 0x1832441c80b09aa 0x189438c48858e2e 0x18ea31fc63f0c1a)) (q (w 0x9da443c6550dde 0xc743b6486990d2 0x222e04a83f29113 0x1fca446c11708f9) (w 0x67a447c4e909d6 0x224e0df889182ae 0x225627484ef0efd 0x196a44bc24704f1))) (q (q (w 0x7bc15586410e0e 0xa1c2a3859a8cb7 0x226616182b2850f 0x226e12e82610c05) (w 0xc3c44ec66b0ced 0x16042cf489f8662 0x228e2c085769143 0x16f2452c4a10bf1)) (q (w 0x155c2f948a78b9e 0x22ae3cc80109153 0x22b6089849f026d 0x1b0a457c2f90269) (w 0x22c633f86c38d8a 0x1a7234dc6ef0d35 0x195e32b869d8d8a 0x1dfa30fc61f0cc5))))) (q (q (q (q (w 0x1c3c358466389e2 0x22ce31186708d63 0x1ad2336c70b0cd9 0x1e7400848b39166) (w 0x1c4e389860c8f3b 0x22d626e83a50995 0x195242bc49b10ad 0x19f413d88b78c42)) (q (w 0x147c19386029173 0x22ee0ff82010a3a 0x1e643f080970021 0x5b245ec4ed09d6) (w 0x1f820b6c16f0016 0x1df20b7c77b09f2 0x5be0b784fb09ee 0xd443d1c7a30021))) (q (q (w 0x23062748804917f 0x19dc32fc70f0cbd 0x1802462c2df1187 0x1ab2463c51d0a3e) (w 0x11a431c86ad8e06 0x1aa638786a89193 0x42465c61f0c71 0x1bbc38a47918f22)) (q (w 0x9ec32ac60d0caa 0x19663128658919b 0x1f32467c4dd06a1 0x18f2468c7bd090e) (w 0x1e6410146238c46 0x1a141a1463d8fee 0x147428f86028f33 0x7bc30e864891a7)))) (q (q (q (w 0x19262e785f68c3b 0xfd246ac51f0b75 0x22c419948d788e6 0x236e217847891b3) (w 0x1aca46ec5cf0b75 0xdb41f946b38e16 0x23862e785f291bf 0x168a471c69b0c75)) (q (w 0x16404d48e58b16 0x1df2473c3f307da 0x13d43f946638cc6 0x1312331c66309f2) (w 0x211438648e98766 0x1da2386c60d0666 0xc743b74845863a 0x1e563ca801091d7))) (q (q (w 0x23b627584ef0ef9 0x1e2c477c5090f0d 0x1e0a479c4ef11e3 0x13bc3ba48f589de) (w 0x23e626f818a91ef 0x11e247dc51f0b71 0x87a47ec49b084a 0x8bc2d2421f83d2)) (q (w 0x50c3b448ff8452 0x1b1438b49018f0a 0x240e31f81a08e2f 0x241628d851f0be9) (w 0x1bb2483c38b0b49 0x153c1c849098c42 0x97413585769217 0x1b7e38786de921b)))))) (q (q (q (q (q (w 0x1692387c37107e5 0xa2419a490f8a7a 0xa2445c83349223 0x1bce38186f29173) (w 0xfca489c57b0b41 0x7f4182491586de 0x8c414b491783ee 0x83c45c87289233)) (q (w 0x13b427487e3012a 0x83c45c491b80ea 0x247e11c8390923b 0xfca490c6fd0bd5) (w 0x22741884923805a 0x73c45c49258662 0x249e383860e9173 0x24a60f780030c82))) (q (q (w 0x17a2495c53d0bcd 0x125c2f4492d8b8a 0x1bc638586f0925f 0x9f2498c27f0b45) (w 0x193c1994933848e 0x183c001464f84f2 0xecc1f8460f8c22 0x227644e83128c23)) (q (w 0x13b43f749358662 0x24e627687ba926f 0x24ee27484ed0fc5 0x11da49ec20f05bd) (w 0x1894339493f86a6 0x19ce107852c8c4b 0x250602d805d0af1 0x15e24a1c3b107e1)))) (q (q (q (w 0x1f824a2c05700b2 0x223c1d8894789d6 0x101c3f6494989da 0x253629f89209297) (w 0x19f24a7c5810ae5 0x13bc3bd46218c42 0x22541d8867d89da 0x254e2e1860092a3)) (q (w 0x1bb2492c31d1249 0xc5c30246218c42 0x18024aac5c30ddb 0xa9c49249578b02) (w 0x25662778738924b 0x16d24adc4ef0eed 0x1364467495d854e 0x251a4afc4c5119f))) (q (q (w 0x23dc008494789da 0x25861b083ec91ef 0xb724b1c4530bbd 0x254a4b2c3311186) (w 0x18124a9c5af0af6 0x13bc3c349678b86 0x1b8e37786e292d3 0xb4c300466f8cde)) (q (w 0xa9c188496b8c0e 0x25be123856a92db 0x25c62b5866f0625 0x1984370c70b0dc1) (w 0x13b43ca46618ada 0xc4c337856892e7 0x25d622684388cdf 0x15b24bbc36307e5))))) (q (q (q (q (w 0x15ec30349798a12 0xc3a4bec31712f7 0x153c2cf497f8c4a 0x260e10782da9303) (w 0x201a4c2c27f0b49 0x13a4404498789d2 0x262e22b86069313 0x1a8a4c6c4ed0fd1)) (q (w 0x1a4a351c6850e0e 0xec426646938e0e 0x26462ec8604931f 0x264e14582890e61) (w 0x13324cac36108f9 0x1c0c36a4997885a 0x9dc420852a8dab 0x210622883508e07))) (q (q (w 0xddc4ccc38508f1 0x168c11a85609337 0xdbc23f499d8b3e 0xd4422884c8933f) (w 0x268e1c283509343 0xd424d2c3d10991 0x122c2f449a78896 0xa740fb829a9353)) (q (w 0xa764a985668537 0x157a4d5c2c30605 0x26b62f985f70472 0x424d7c6e30ad5) (w 0x249c342473d8e7a 0x24a2342c3430006 0x42493c2a1054a 0x14f42fa41f183e2)))) (q (q (q (w 0x26ce13f85a69363 0x18024dac3170c0d 0x13b43f549b788a6 0x236646c85069373) (w 0x22324ddc42d08f1 0x115c2dc488d90ae 0x26f621384c908af 0x17da4dfc3b107d9)) (q (w 0x11fa4e0c5f30472 0x230c19a49999332 0x19dc19848c385ba 0x26964d284cc9387) (w 0x271627c80f10339 0x2176306885d0bd1 0x1c4242fc85f0a0d 0x183425a89c78d66))) (q (q (w 0xe541cc86849393 0x131402e83bc9397 0xc342da49cd8992 0x11c422e49cf8ada) (w 0x170c2f2447188e6 0xe2401f49d18a7a 0x275611b89d38046 0x1a124ebc54d0b49)) (q (w 0x243a4ecc415081a 0xcd42f589db84fe 0x1ad4362888493bb 0x27860a1819c93bf) (w 0x271407884891191 0xd4421083ba9193 0x2c400f803e93c7 0xdb423f401f816a))))))) (q (q (q (q (q (q (w 0xfcc01388e693cb 0x21ce02e887293cf 0x1a624f4c2370079 0xc1d0861b0cea) (w 0x1a662c385708743 0xe941f849eb874e 0x2a6054806093db 0x27be10c85510a65)) (q (w 0x27c634583f90685 0x2b24f9c4970a0d 0x1aba4fac08d00ca 0x212238bc60d0e2e) (w 0x1c4430649f78c7e 0x1a2e34583428e23 0x11e24fcc0330269 0x23c1f842ef85de))) (q (q (w 0x1abe36286ae93f7 0x1c6238ac7150c19 0x183418a89fd8c4a 0x19a6341866893ff) (w 0x1a0e30682dd0e32 0x280623a802d08f1 0xfb2501c1cd10bd 0x11d2502c3f10052)) (q (w 0xde2503ca0106ee 0x672504c3ed140a 0x1c5c2324a0b81fe 0x1a2435e86f6941b) (w 0x119a507c3430b96 0x17e2360c6c10d5a 0x28462aa85330456 0x14ca509c2e30b75)))) (q (q (q (w 0x16ea50ac5550432 0xd0a50bc5d3055a 0xbc1ba46878d0e 0x14ea50cc5310a66) (w 0x21c429d4a1b86e2 0x15342f948718a62 0x287e2e78600943b 0xc52510c8430aed)) (q (w 0xe9c5044a2382ae 0x289e0ab84b8944b 0x11d423f81190955 0x1a2634483429453) (w 0x152a433c8670bd5 0x896293852d044a 0x17da1a1c6a30685 0x14f42cf454b8946))) (q (q (w 0x1ad636286b48d47 0x149a362c9fd0c19 0x3fc16e49fd8a7a 0x28b603881909457) (w 0xc42517c0e308b9 0x136430046c58d8a 0x15c402f83ba9463 0xed45104a338ae6)) (q (w 0x18344e384b69443 0x28d61b68474938f 0xada51bc54d0b3d 0x7a410e42b783da) (w 0x177e28f85de843b 0x93a126c1eb0499 0x7b415c424f83d6 0xad60f682b48573))))) (q (q (q (q (w 0x164a159c1ed0565 0x146c2af45938a3a 0x158e28d85628abf 0x22622b0c51b0ac1) (w 0x147c4b1489983da 0x152628a854892c7 0xe8a2e5c5190b95 0xce41cf43a38672)) (q (w 0x173628c85cc873f 0x15fa155c1e50555 0xcec20f457f8a2e 0x106e19d841a883f) (w 0x85220ec33b0839 0xcdc1af421583c2 0x14360f3850c86bf 0x143a285c1e70a15))) (q (q (w 0x22f4476450f83ce 0x23f608688fc917b 0x2122485c3631215 0x13bc449484989ea) (w 0x196e0f2865a9127 0x22521d0c3390741 0xce44e5491b9236 0x232627788c89397)) (q (w 0xa4ecc33b13b1 0x186c00146198c32 0x184e30980028c37 0xa30ac6150005) (w 0x19040f740038c2e 0x190632181ee8c2f 0x7ba321c64503dd 0x193412c41ef8c8e)))) (q (q (q (w 0x183638c860c84b3 0x962319c70b0c65 0x1c1c36442598dde 0x191e383868c8c8b) (w 0x18aa314c7070c51 0x1c24309462b8e0e 0x190638486408c27 0x1a1a30ac6fb0c29)) (q (w 0x1ba4365464d8df6 0xe37480028d0f 0x18c2321c6e90c85 0x1af434b46318d7a) (w 0x1a5e35e86a48d1b 0x1a2230cc6bd0c31 0x19d430d46898d7a 0x7a60f480108c37))) (q (q (w 0x420fac1f50021 0x7ac00841df83be 0x7b60f6801083d7 0x420f9c1f30021) (w 0x1dd400846758f42 0x1af63d380108d4b 0x42364c7b30021 0x1d6c00846cb8f5e)) (q (w 0x1bbe3db80108dd3 0x4237dc7ab0021 0x2410140118e42 0x3600682028013) (w 0x1432007c00f0405 0xcf42854203867a 0x143619e850e8a17 0x142a101c5130405)))))) (q (q (q (q (q (w 0x144c286450b8a26 0x143e27c8a0a8a1b 0xaca383c1bb1191 0xb9c44c47098436) (w 0x3400481ec85cf 0x1c661e883f08e17 0x16ea390c31d0661 0x168a3adc43701a6)) (q (w 0x162c4ce477587ae 0x15042a188648f43 0x1eae31386768f4f 0x1ebe18e81430621) (w 0xb723d9c3a51411 0x112c22b47b78cd2 0x16ec22685c088af 0xfa4471819e9193))) (q (q (w 0x28e602c83be9417 0x164a51dc3f307da 0x186a51ec60504d6 0x28fe0d080fd01ee) (w 0xcd2520c39307e1 0x186c3674a438f56 0x291e113861c948b 0x17aa31fc63f0339)) (q (w 0x14f4524c33510a6 0x292e2d1859f04fe 0x16f2353c61b0d4d 0x102c2e04a4d8816) (w 0xa7c2dd4a4f853e 0x1544131829694a3 0x162c2cf85a30c0e 0x29561b9847e94a7)))) (q (q (q (w 0xcc24e5c4191395 0xde41f94a578f56 0xefc52cc059000a 0x20f41984a5b9412) (w 0x297e226860494bb 0x1b6e32086db0a91 0xd7a530c31d14ad 0x1802531c61b0d22)) (q (w 0x29962ec8a3d947a 0x11e2533c5d90c01 0xb4c3034a698816 0x29b616985de94d7) (w 0x181a537c02908fd 0x15c2536c60114da 0x94c2bf4a7187a2 0x71c46c42538ace))) (q (q (w 0xd0e1a1841c94e7 0x11e220ec3971391 0x13941a849c98226 0x98c3034a7589c6) (w 0x108c5174a778b46 0x18743734a2f8baa 0x26de22889b694f3 0x7341984a7b94da)) (q (w 0x11d4066843a94fb 0x2a061b38a7f88fa 0x2a0e1b3854f0a61 0x14c2542c34714d9) (w 0xe1c2cf4a8786ce 0x2a2e089847c9513 0x14ea546c36708f9 0x16e2547c3730436))))) (q (q (q (q (w 0x86429c4a918846 0x2a462ea8a909527 0x16ea54ac3670a71 0xedc2654a978bae) (w 0x135a54dc1651533 0x15c235cc64d0d72 0x2b254ec5830756 0x75c0564a9f87aa)) (q (w 0x29560928a549543 0x14e2551c5fb0b3d 0xd9c2a7899905e2 0x2a9e12e824c954b) (w 0x14ca11ec0390479 0x141a554c53b070e 0xc7453946c18d82 0x2aae13f80b294e7))) (q (q (w 0x2ab62b883d11465 0x2282557c37308f9 0x19dc19a4ab18716 0x2ad606d80d49567) (w 0x2ade26580d10871 0x2ae61dd800b086d 0x2a0255dc35908c9 0x14f44894a81868e)) (q (w 0x2af60748a689227 0x29b255fc3930995 0xef42654a6d8b16 0x10e400580d11583) (w 0x25541984ac3939a 0x2b16306868110ba 0x136e26f84db06a1 0x28da563c121155d)))) (q (q (q (w 0xda423e4ac98b02 0x2b36017821c9597 0xa72567c58b0c01 0x1324265840b0726) (w 0x14cc5668530853b 0x28442fc82e9159b 0x3dc2354ad18a66 0x160c2b84ad3882e)) (q (w 0x2b5e2ab835095ab 0x2b6624e849906a1 0x2a1a56dc5530a61 0x4945574a878aa6) (w 0x14c41c28a1895bb 0x1294251835095bf 0x2ade55b84c495c3 0x24362c4890d0c0d))) (q (q (w 0x1322571c58706a1 0x15345684ae582c6 0x8ac176821c95cf 0xbb623e85370056) (w 0x14de2ed82f70be9 0xbb61b382ed0bf1 0x16ba34cc3ab0d31 0x1692574c7130de6)) (q (w 0xc943034aeb8462 0x17e2577c58915db 0x2bce2aa8af185f6 0x15642d082310bf1) (w 0xe409e4af58b02 0x2be629e88a095ef 0x2aea208c4111395 0x1c5e38b89cb8826)))))))) (q (q (q (q (q (q (q (w 0x170255dc6f30e25 0x233c50f4afb8866 0x2bfe14985a695fb 0x2c061eb83d30989) (w 0x2b62581c4dd143d 0x2b64581842d1602 0x2ae03580aa9603 0x287a581c58d0c05)) (q (w 0x233c582c3510b16 0x1d6c2dc4b07884e 0x2c261d383ec8eb7 0x14c2436c39310d9) (w 0xe145044b0b86da 0x11244354b0d87da 0x2c3e1d28ab690d7 0x11f2588c2610499))) (q (q (w 0x26b2589c36f10aa 0xfd24d6c3470bb2 0xafc2e64b15811e 0xfb258bc5af0b6a) (w 0xa4430e4b198766 0x299653283509637 0xd42587c34b161d 0x132a533c8cf14ce)) (q (w 0x741af4b1d89b6 0x29fa58fc46708ca 0x15e2590c34706c2 0x2c961da8b239086) (w 0xfb2435c45110d5 0xe9c56a4b2786c6 0x1c06380850695ab 0x2c6a594c34709cd)))) (q (q (q (w 0x16b416e4b1b851e 0x2cae07f81a08b5b 0xfca596c0270439 0xf444204b2f80ea) (w 0x2cce06784c89663 0x11e259ac3b507e1 0x16e259bc431023e 0xf4c2cf4b398ba2)) (q (w 0x11e259dc54d10de 0xd145124b3d8862 0x2ac44db8350944b 0x21343634b3f8b02) (w 0x2d0e57585f49683 0xdb44378a3907e5 0xd141a584a69473 0xd141b08a3a968b))) (q (q (w 0x2d2616282b2968f 0x168a5a5c5c30b79 0xf444d34b4d8b02 0x2d3e34486f6934f) (w 0x15b25a8c4290991 0x21544cf4b538492 0x86c50d485586de 0x2d5610d85389437)) (q (w 0x10ea572c43315c9 0x8a429c4b578892 0x34406489e496b3 0x14c41c5887096b7) (w 0x2d7e2e185b296bb 0x17e2536c34b14d9 0x2b6a180c5550602 0x8a410e4adb86c6))))) (q (q (q (q (w 0x2d3e5a78b1696c3 0x2d8e2aa82fb0be9 0x19dc2f585990669 0x2d96389862710a2) (w 0x119a5b3c36507e5 0x215c5454b698826 0x2dae0ae81b09517 0x25325b6c41308c9)) (q (w 0x22cc189494d8c4e 0xe145588a3a9167 0x17ec2f94b6f868a 0x17da5b8c5570b3e) (w 0xf5c3014b738bb6 0x2dde2eb860296eb 0x167a5bcc6250625 0x18025bdc35107ae))) (q (q (w 0x2df62c5859f0bda 0x2dfe1c582350ac5 0x12da5c0c4010d15 0x3340f44b83829a) (w 0xff43dd4b858056 0x2e261b7847c970f 0x1eea5c5c4070e45 0x5743c84b8d87f6)) (q (w 0x2e461fe8722971f 0x13325c5c0951715 0x2e4e217847f07d6 0x1cfa5c5cb8b1719) (w 0x1f3446884970226 0xdbc26183f4972b 0x2e343e44b97933e 0x2e3e0af8b8e971b)))) (q (q (q (w 0x2e660a781530c35 0x2e6e14082850c2d 0x29ca1e6c3cd0afd 0xc641984a7389aa) (w 0x26462718990973b 0x2e7e140828503dd 0x274c4ea823b0bf1 0x3c006879093ab)) (q (w 0x9c5b04ba18f86 0x2e860048ba096c3 0x2e8e22984490b71 0x13125d2c449086d) (w 0x18125d3c4cb01a2 0xf4c1dd4ba98646 0x1f0c5d04bab8ae6 0x2c411989d29743))) (q (q (w 0x14fc52449d3815a 0x21842954a498516 0x64a430c53f0bd6 0x7a061c18f0186) (w 0x2eb605a823b071e 0x2ebe13182670c0d 0x168a5d8c38b06a1 0x9a40384bb384c6)) (q (w 0x67a5dac18b031a 0xd425dbc14509ea 0x2eee45a8bb986c6 0x2ef60a081c31249) (w 0x1d5c0b1885511ed 0x256426183b3177a 0x225433e83a510ae 0x215627788f511da)))))) (q (q (q (q (q (w 0x267c38280e90f6d 0x33c2e188f7125e 0x1e2c2e085b9053e 0x1e3426183b310aa) (w 0xe9442b895915b2 0x23d447688950cfa 0x26c1f8470589de 0x215606488f68f6f)) (q (w 0x258444a88f512bd 0x19f25dec67d11da 0x24c1f74bbf93f6 0xd844af43ef86de) (w 0x22542178bbc9783 0x2efc47b4bbd91da 0x19f447683ef177a 0x21ee1b7887a977b))) (q (q (w 0x9ac03981d913a5 0x2b642298605133a 0x1304064816308f2 0xd4447e836d085e) (w 0x23d41d283f306c2 0xecc476887b11ee 0x130633e8895177a 0x13045dfc8cf0991)) (q (w 0x23dc21783f306c2 0x19f45de83b310f6 0x130647a889511da 0xfac23f811f0655) (w 0x21ec47b842f0982 0x22545de83b311da 0x81413d44c18cfa 0x19dc3c288590a72)))) (q (q (q (w 0x1d414583351492 0x1204260878907e6 0x23b423a8ad90f1a 0x225433e8bbd074a) (w 0x13843ab81c311ea 0x23b423a87050992 0x23da5e1c895177a 0x2f16476811f024a)) (q (w 0x25645e28bc312b5 0x11d423f849f0716 0xd8444a8bbd0766 0xa725e1c8ed0cfa) (w 0x256a5e3c6e10de2 0x21ec47b4bc9978a 0xecc4768bc3085e 0x2f0e5de867d112a))) (q (q (w 0x11d423f87051791 0x19f444a83b311da 0x1b84123856c9793 0x23cc29f85270da6) (w 0x1b4e47689691522 0x1e34369836d0f09 0x23dc06484790932 0x13245e4835306de)) (q (w 0x2f0c1a888cf0842 0x25441c988ed11ea 0x22545de83b3074a 0x130626087890cfa) (w 0x23da369c3a507d9 0x19f4476836f164a 0x26fa5dec42f137e 0x23d44a88bbd1782))))) (q (q (q (q (w 0x254644a867d11da 0x21d25dec3ed0cf9 0xdbc1b088f7119e 0x10bc33e88f5177a) (w 0x1e3243ac89511da 0x2c4c240849d13ba 0x19e437f84070f12 0x22344ac81cb178e)) (q (w 0x12f41a888f706c2 0x21d41d283b30986 0x10b4210878b11e6 0x19f447688f5085e) (w 0x25a444a84c10e3e 0x215423c41cb92a2 0x13245e4870506de 0x19f447688e9098a))) (q (q (w 0x9447346ff912a 0x1c161b0899907e6 0x1d5c2bd831d0cdd 0x11e40b189b7048e) (w 0x2a445e288f711e6 0x2f241a8895b06de 0xe941d986ff0282 0x1c144af88cf177e)) (q (w 0x130433e88ed11ea 0x72c4a88969112a 0xe2c4f385388397 0x2f144ad86ff119e) (w 0x23d44f28a351632 0x72c3c2836d0982 0x130644a88ed0cfa 0x2b641a88a8316b9)))) (q (q (q (w 0x1e141b688f5074a 0x23b4210867d0396 0x19f4476886f112a 0x19be26081cb0f0a) (w 0x19f40e5886f0f09 0x2e1455446ff91da 0x1bfc1d283b306a2 0x1304210866f08fa)) (q (w 0x1e141b6889511ea 0x72e476867d0396 0x130623a8b8508f9 0x9e20e5c4ef0395) (w 0x2274199466f8cb2 0x1bfe18e89648cfb 0x7b2382cb5708f9 0xb2415948558196))) (q (q (w 0xcc243ac5c10b72 0x11fa44ac31d118a 0x10b42e0489d9336 0x16e416485c0918b) (w 0xacc2e048ed885a 0x25ca476c42d11da 0x24ec0e5816902ce 0x23d64d289a091e7)) (q (w 0x23de090811d0f39 0x14c429d822f0439 0x72c1f9809912a3 0xca4447893b06da) (w 0x73c48e49598396 0xfcc03a80950e52 0x1ca24adc3290f7e 0x22e603a80951172))))))) (q (q (q (q (q (q (w 0x26744b4c3d307e1 0x202c27e8a489337 0x128440788b91336 0x12041b0820f10ae) (w 0xa842a1892889fb 0x90412280150176 0x9ec16f82db0a56 0x216432f86d104ee)) (q (w 0x150e10783350cee 0x1ca42b0823b0165 0x9fc14488b98b4a 0x203c430880b0a86) (w 0x83c3e9879b1006 0xfc41ea89d28a87 0x2032430c2890e52 0xb6c14f82a70b82))) (q (q (w 0x218419a86770cbe 0x73448d854315b2 0x120423684fd0e8e 0xd4c19487bf041e) (w 0x143227ec95b06c2 0x5405d82a7148a 0xb6c2968247048a 0x1b4413b827b05be)) (q (w 0xcd433b88590cbe 0x23f43ce4543841e 0xf4c02989d506a2 0xfc42d180b10166) (w 0xa2c144880b0e52 0x1e6c48d854304fe 0xd841b783530fa6 0x3440af879c90c3)))) (q (q (q (w 0x25408989c90362 0x71c39487470ec6 0x202a4cdc1cf039a 0x9fc14582891172) (w 0x1e6c430891b0a86 0x266c1b083530fa6 0x1efc4ad836f09fa 0x24ec46081cb0652)) (q (w 0x13f64ac8987111e 0xcca430c1cd0e8d 0x13f20e2c31d038a 0x112423e44fd89d2) (w 0x150a45cc36f133e 0x1c3a48dc2890392 0x266447a49598132 0x266e217895b88f2))) (q (q (w 0x15c24d0c36712a1 0x193a4dbc5791622 0x72a4eac247063a 0x24744c64a45835a) (w 0xeac4f1838b0a72 0x8fc12389b90af2 0x16cc27089669493 0xc5c18e86f10ebe)) (q (w 0x292413c864f0ca2 0x102c2168937054e 0x11fc23e81cf0512 0x24401380290e4a) (w 0x1f9c03a84fd000a 0xca449c84eb0fc2 0x1d7a328c4ed0396 0xa24327831d09c2))))) (q (q (q (q (w 0x91c2bc89b892cf 0x1c9426581cf12ce 0x1e54046805900ae 0x1f8403a84fd085e) (w 0x13b40e58a4509d6 0x1f9c27e895b0ca2 0x291427584ed0fc2 0x230e14488c28ca3)) (q (w 0x19460e581af0ca1 0x259e3a2811d0e79 0x1af44dcc36d0a75 0x22f400881e9123a) (w 0x26404a809700ea 0x6bc0e548bd8396 0x440e788bc948b 0x72c04b8099012a))) (q (q (w 0x194404c80970f22 0x22f60e583290396 0x1fdc48e8bbb0ff1 0xe2409b491d8f7a) (w 0x1334225891c9493 0x247603a83eb174e 0x2ed43fd89d50ec1 0xa241f684bd0762)) (q (w 0x1d824eac0c70e4e 0x193c18e8bb589c2 0x13241d887fb048e 0x27525dec289099a) (w 0x73c5de891d0da6 0x59c1948b930e4e 0x1d427584fd117a 0x72c3288095012e)))) (q (q (q (w 0x71c4924651948a 0x1e4437488ed0d92 0x22f647689368da7 0x1d7c0e38939124a) (w 0xca427686d3172e 0x6c40b481610282 0x1b4e0e5865109fa 0x91c3fd83b10af1)) (q (w 0x19dc3358313047e 0x1d840e3831d0662 0x5040b086d3128e 0x13ac27e81cb0362) (w 0x194449146d38ca2 0x251c30888ab128e 0x1b4c32884eb09fa 0xb7c2848660923b))) (q (q (w 0x83c47682470d92 0xec435e86fb0f22 0x7a41fa853b0726 0x136c37446618c22) (w 0x6ac26481cd112a 0xd8423986bd041e 0x259c074866106da 0x48c3c884eb0226)) (q (w 0x13320d5c1210c22 0x19861d9816911ae 0x48433087a30355 0x194270818e8357) (w 0x230c3af83170e4a 0xd42330c6ff12ca 0xa9c45e489586ce 0x24e43a181cd0cc2)))))) (q (q (q (q (q (w 0x4840d5879511e6 0x3a448e81230226 0x13b427e81cb0da6 0x1bfc5da41ab8ca2) (w 0x7342e087ff054e 0x3343de87450992 0x3a408e81090196 0x6ac0b383290362)) (q (w 0x13ac27e81cb0ca2 0x13f61b689508357 0x194610882091251 0x19860d581a50395) (w 0x181430183d709cd 0xadc16485f48da7 0x6ac0d381ca8dff 0x14b419e8542917b))) (q (q (w 0x78c36883f306a6 0x19dc42c820f04ee 0xa2c0d581b3066a 0x48430887908da3) (w 0x1b4427487bf023a 0x1e42461c1cb0652 0x24541f8842f0766 0x1f0c3df88c312b6)) (q (w 0x198419484e90da2 0x1bc42d946d18396 0x235e32c82769187 0xb6a479c1a70355) (w 0x7a4554491d854e 0xe941d983510d7a 0x256c1f88421085e 0x2c2c4094925922a)))) (q (q (q (w 0x69c49249658a36 0x72c33081ab12ca 0x13a43df49258da2 0x249446f898693ab) (w 0x11b41f946d18da2 0x2916274880a924b 0x168c123827f10d1 0xfc41d383d31312)) (q (w 0x29140d581b306a2 0x237c4c3820f0da2 0x24944cc832913aa 0x2032434c1cb1182) (w 0xa9c2df8b9389d2 0x83c32f82db053e 0x19dc37683308b7f 0x21a422884530b7e))) (q (q (w 0x27540d581b3124a 0x72c46f89870652 0x6ac0d983308b7f 0xb6c1538b9290d3) (w 0x1bb443486770cbe 0x83c211844d0896 0x9fc29e87028ddb 0x26242d1859f048e)) (q (w 0xd441f883a707a6 0x11f41a983610dda 0x261c10785bf08f2 0xca44ea88c111be) (w 0x16fe3688a450396 0x1bb619e85131251 0x72c0d581a70b7d 0x24944ca88be834f))))) (q (q (q (q (w 0x16fe3d1895b0842 0x146c28e859f1035 0x27b42df470392b6 0x2454381842f0c22) (w 0x198436881a7117a 0x16fe27687e6834f 0x18412d8571049d 0xd441eb83d90b46)) (q (w 0x72c0d581a50b7e 0x2a241c5847c8cc3 0xe1c23e46d18b3e 0x2a40ee48bd8716) (w 0x2a2c55884e1049e 0x1694133834508fa 0x108433086d1117a 0x6ac0d284cb099a))) (q (q (w 0x69c49d85bf0396 0xd9c2a1898c8153 0x169413f80a906a6 0x24e40d98661117a) (w 0x133421084cb0652 0x1f3c49d81ab034a 0x69c0e584ed0f26 0x19dc32f82da8153)) (q (w 0x9fc0188335040a 0x22f423e85a5071a 0x2a44b988cf06d2 0x6cc27687ed054e) (w 0x265c49b83291272 0x72c0d581a50996 0x2a60d3893b0b7e 0xb6c0eec26f061d)))) (q (q (q (w 0xcc433b865f0cd6 0x1c940e9875f063a 0x1e52127c1b30512 0x2a0c1b98351075a) (w 0x814107898d0a76 0x197c16d85bf1276 0x1fb4153824f1566 0x24e40d980a909da)) (q (w 0x10b449b84210652 0x6ac0d285bf12b6 0x2a60d3893b0396 0x132a127c1b31101) (w 0xd443ca83ad119e 0x263429d8aa906e6 0x197c16d8205041e 0x13b4153824f0cee))) (q (q (w 0x24dc21083291272 0x6942df895b085a 0x72c054893b0356 0x59c4cd40a9834e) (w 0x16fc49d81cb0152 0x2a60e588f3034e 0x69e01380290a75 0x11fc23c836711e9)) (q (w 0x13b61f589b6849f 0x2a22a1c90706a1 0x2a60d581cb0352 0x5842dfc4e10995) (w 0x1b464a483f08cc3 0xc7432782470ff6 0x2a44a381ab0366 0x1b444a348c18516))))))))) (q (q (q (q (q (q (q (q (w 0x23043b046d18152 0x101c393809503a6 0x2a44a381ab0396 0x2c09548c189d6) (w 0x2524502412b800a 0x19ac18982470ff6 0x22ac18e83330cee 0x5840b481670ec2)) (q (w 0x223c4a381b30282 0x72c0d584eb0516 0x10a445548f38152 0x246c3fc870f1776) (w 0x13843a287270992 0xc743b081d103a6 0xd4c3e887970fee 0x1bb247ac3290f7a))) (q (q (w 0x10c05f82a10afa 0x15ac2b68017040e 0x1b7c13b8313061e 0xccc33b88590cd6) (w 0xfcc19487bd11ea 0x6cc1f883930766 0x91c3cb888f128e 0x1d447986d10ff6)) (q (w 0x6ac275828b1182 0x15aa2bec0a90396 0x112c21c46df92f6 0x2a427587fc90b3) (w 0x19ac4e1457d8afa 0xa9c0d9889e9183 0x16340638a2c91e7 0x1814264860712ea)))) (q (q (q (w 0xc743b081d309c2 0x23ce3ff88f3062e 0x175c2c680e51459 0x13243038ae5089a) (w 0x7440e984e10c0a 0x23d618b831d0ec2 0x10cc1a88b671155 0xc3c14f85c1137a)) (q (w 0x23cc43486770cd6 0xecc36887fb048e 0x6a43fb83f1074a 0x251c0d283290f7a) (w 0x6ac054888f0afa 0x91c47988f50396 0x1b441d283b30ff6 0x251c2be87bd07e2))) (q (q (w 0x6ac0d281a90652 0x2a6054888f0396 0xd1c26c8a5f177d 0x2a627580a8834b) (w 0x17ca0d4c54d0a65 0xe1c1bc41ab93fa 0x13ae1c283788397 0x35e0a480d702ed)) (q (w 0x167a0a4c5090b61 0x22642fb457d8aae 0x8045d885f48da3 0x34c36882b31132) (w 0x21a62e785bb0b72 0x223e2c38b490c05 0x223c3688ba310d1 0x1b462dd85b901a6))))) (q (q (q (q (w 0xf4c2bc48698b9e 0x7f4126488f8ae6 0x1ec044871e91e7 0x1dec03c872491eb) (w 0x224481491b91ea 0x24de03680b49253 0x209a49cc3fb0ef5 0x1d7a49dc7e907f6)) (q (w 0x1db24a3c77b0286 0x1e224a4c7890286 0xd641f449399272 0x166a4b9c7ed104e) (w 0x25fc30649758516 0x3400486c892ff 0x168c3e44987903e 0x1f9c1fd881a9313))) (q (q (w 0x12fc225843a931b 0x2400686a4932b 0x265e3c1800f0f06 0x17a24cdc3ff0e3d) (w 0xb9418247018e02 0xdd24dec22b0586 0x112c21b49c39552 0x262e4c585de93ab)) (q (w 0x202a4a5c3fd1295 0x27f63f189ed87f6 0x28b63b884970e6d 0x291640784970e8d) (w 0x1cc252fc4311139 0x26941de4ab387f6 0x10941a84b93899a 0x2ec62d287c8972f)))) (q (q (q (w 0x180a5dac3fb0e85 0x14243e24bbd8b9e 0xe641ca89d89783 0x164e1eb8592872b) (w 0x1c925e1c0390165 0x18124a5c94b1566 0x49a2c9c6030b26 0x265a093c4791402)) (q (w 0x5942654ab384c2 0x23c04986a4978b 0x2f2629f859a978f 0x2f2e1498295132d) (w 0x265a5e6c03b026d 0x167c2d2858d0452 0x16045358956979f 0x5ae02e816a94d7))) (q (q (w 0x280a5e8c6f30b69 0x2d042834bd38152 0x12045708739039a 0x176c3c180a90be6) (w 0x15645754b41899e 0x2bac55185f495d7 0x2aec2d84aa38ab2 0x1ddc3c282a711e2)) (q (w 0x17e411582fb0a66 0x1e2c2e1855915ea 0x2aee4e080a90b9e 0xd0a57ac5db0be5) (w 0xf3c06c83810912 0x5e40bb8507054e 0x1b0c1888b8301ae 0x19fc33586b10c66)))))) (q (q (q (q (q (w 0x53419886770cf2 0x29d43bf8757063a 0x73430284cf119e 0xbdc39c87770152) (w 0x1de43c182cb05fe 0x35e2ab85db0f02 0x17da06cc5810c05 0x265c2ed8af501ae)) (q (w 0x70452b40d79576 0x181418b83230eae 0x18042c58ae10e72 0x5de2f680a90f06) (w 0xd442c5893114e5 0x29d4228877f0eae 0x265c0548177119e 0x12043c185590aae))) (q (q (w 0x9fc5a040d781ae 0x5de2cf858b0b4a 0x35c0bb8aa3132d 0x1c44370856882ef) (w 0x1e1405488f1048e 0x167c5e785330af6 0x22843c38b430b9e 0x17d20bcc0d7132e)) (q (w 0x5e42ed86050596 0x12e206bc0d702ee 0x1c1bb4177872e 0x2e920bcc43b14fe) (w 0xb8c2fb834395b2 0xf4c36885bb01a6 0x18ce50986d0879f 0x15a233cc4dd0c01)))) (q (q (q (w 0xe142984931848e 0x2c4db4a138716 0x174c4cb82190566 0x265a53fc5b90b82) (w 0x15542994aa39422 0x64253fca7f132e 0x5341878757062e 0x14438889ff0cda)) (q (w 0xed42bc823f00b6 0x10ac3bf86630d4a 0xa7c22b8427089e 0x158c56644579192) (w 0x17542dc4abb83ee 0x27ac1a8845715eb 0x1e0c1b6837106c6 0x115e02f824c86e3))) (q (q (w 0xdd41278aad0c0d 0x7dc12e8acd070e 0xac406780cb08ae 0xdc43c1800701a6) (w 0x98c4cb424f8ade 0x2d062a886070b46 0x2d042b181f70499 0xeec1a5875b0bae)) (q (w 0xdcc50c856f155a 0x17c12786a506d6 0x109c57a4b4186e2 0xeac5a1c35115eb) (w 0x93c352836b1682 0x10da127c05f0f06 0x1a925a0c375000e 0x2d025e7c3730862))))) (q (q (q (q (w 0x1a925eac3510756 0xd141b58a330866 0x17044648bcf17aa 0x1e0c2b7805f049e) (w 0xedc352424f86e2 0x9ea2b7cab90866 0x23d414583e90cae 0xe4c4a28053015e)) (q (w 0xeec59986a48caf 0x1e244cb82290cae 0xb242c085890bf6 0x8142b785b90b82) (w 0xdac1c48aa902de 0x1dec1a9834706ce 0x93c447857306e2 0x93c4478b430caf))) (q (q (w 0x2a441ba48f58f06 0xd4447a83bb000a 0x1e0c127888f0cae 0xfec3c4424f86e2) (w 0x1e0c5488ae28caf 0x248247ac24f0ae2 0x1ce424584650d52 0x8e4205844f0276)) (q (w 0x16042ea85630b72 0x8c0168ae31746 0x1df450c83750a7a 0x1e0c3bf84f311ea) (w 0x1e341b8877b06a6 0x266a354c24f0ae2 0x1e242b18235015e 0x2bd41a88a9d07b6)))) (q (q (q (w 0x28641ba81a70046 0x15c41b8877b0f06 0xdd647a86a9049e 0x9dc48d827f015d) (w 0x16943c446a984fa 0xffe057871f07fe 0x251402886550d51 0xe241278579047e)) (q (w 0x8141b3837102de 0x93c4db83751552 0x15e41308aa282df 0xe141b5856f0ae2) (w 0x174c2e88371068a 0x1554559424f82de 0x2f5450c888f0ae2 0x1e0c5e7824f06a2))) (q (q (w 0x5bc2e985d106e2 0x15c41308a7e849f 0xac4352437582de 0x1aa62998acd005e) (w 0xdd41e98a371271 0xdc43c18351111e 0xdd60b785d30ba2 0x154c55181f70d51)) (q (w 0x93c2e08375070a 0x1b42127c16f0ba6 0x2f521bac5bb055a 0xb8c2fb89b71746) (w 0x16e42dd80d30566 0x34c352836b06ea 0x93c2dc85bb179e 0x93e0b783710f06))))))) (q (q (q (q (q (q (w 0x265c2c4889b0ae5 0x21a42dd82ad142a 0xf3c2dc436b8b9e 0x15cc2bc83b70f06) (w 0xdd60b7824f0496 0x154c55482e50bf1 0xdd42e88351070a 0x28544cb824b111e)) (q (w 0x5bc1278783055a 0x2c2e982b285cb 0x1b44172816f049e 0xffa172c16f05ca) (w 0x1444cb8229045a 0x15ba028c77b04c2 0x15e4447835106ce 0x93c00283710f06))) (q (q (w 0xdd617288c90b82 0x15c44a2837100a1 0x265c2aa853300be 0x174c12783750496) (w 0x1460b782e50b76 0x265c0b7c2ad152d 0x8bc002824b12a2 0x92e02885310a76)) (q (w 0x92c479424f9622 0xdc642885e685cb 0x25421bac7090d49 0x14ec1ba80070562) (w 0x12d4267860686eb 0x15c41c988850d6a 0x198c205825d049e 0x1704219877f0862)))) (q (q (q (w 0xb944cb824b06ea 0x144298853b045e 0x9dc1b88652879f 0x69c057871f051a) (w 0x158c1e7838f0d4a 0x173c3c685a30f12 0x97c1ba85bb0b86 0x93c172899704b6)) (q (w 0x81429e823f0496 0x144298853b045e 0x124437c85ca8497 0x17ac2f382830c3a) (w 0x242437e859b050e 0x1ce416d86650cbe 0x1dcc4a8802b0276 0x1ddc29d82050f02))) (q (q (w 0xa7c15682c3058e 0xe3c15d85d70b76 0x1e242b18b5d132e 0xdac2c085890f1a) (w 0x8bc29e85a90f06 0x15ec02885310a76 0x5ca028c24b0ae6 0xbc423e424b80ba)) (q (w 0x29d4192860a849f 0xa0e0e68a4284bf 0xa1e24384890ea9 0x1ce2146c4970e89) (w 0x34c15b42e5892e 0x2002178c2c90b6e 0x1f82146c287051a 0x281a1b5c7430912))))) (q (q (q (q (w 0x1d421b8c475070e 0x4643be437587f6 0x1c61ed8070879f 0xfc21ffc0510f15) (w 0x15642d24491877e 0x166e1fd8bb08adf 0xd3c28d84a90be5 0x1c7a2dbc3490a3e)) (q (w 0x1ca329c1bf039e 0x38409f465f80a6 0x19961b189be8cc7 0x1aa6345807d0c35) (w 0x198a384c5dd06a1 0x1e42479cae105fe 0x181a47ac109021e 0x24261ed806d064e))) (q (q (w 0x15841c5838f027d 0x251606889949243 0x23d24cac095178d 0x175451848f58222) (w 0x286627a8a269337 0x2da2385c00f0e15 0x126c5174a2789e2 0x224627a8890945f)) (q (w 0x2b4a4e5c4f31395 0x13e45954a3189f2 0x2a5e277888494ff 0x26b2376c1e70dd9) (w 0x13cc38b49ad869e 0x6961a781a48e2f 0x23ca12fc1ff04bd 0xd143d948f38402)))) (q (q (q (w 0x19460f086508f67 0x28fa3d3c5150f4d 0x1bc48444f989f2 0x27c00280a080df) (w 0x2862718a2e813f 0x2c82278c4f116d9 0x13a45394909893a 0x1076279841c945f)) (q (w 0x1c32037c3d900dd 0x945374a3f863a 0x29ce26784c894df 0x28ca551c5090a51) (w 0x14742d04ab38a3a 0xddc23e45a18a36 0x14cc55485629573 0x15cc22b857095a7))) (q (q (w 0x2b8e04c8b6688af 0x17d257ac35713b1 0x3c3774b1185a6 0x2cae4118009001a) (w 0x15b24e1c9c30a75 0xec45024b33872e 0x2da62c685a29687 0xfa5b6c44d08f1)) (q (w 0xf6c0394bb1871e 0xf3e1e7873880e7 0x2c0a5e3c4130b5d 0x7a24c5c58d1316) (w 0x14fc2f34bcf801e 0x2f5e21685b897ab 0x21025ecc42d1401 0x210623c847f070a)))))) (q (q (q (q (q (w 0x1692539c40b14e5 0xd643bd4bdb8aa2 0x1e2c028878697bb 0x2f7e15382dc80a3) (w 0x2f8622f812112cd 0x1d2c006800f0e79 0x1bea5f1c74b0012 0x205c007800d0012)) (q (w 0x3c00481ea97cb 0x34004879497cf 0x1d8a5f4c7e7001e 0x67c4488beb8286) (w 0x2fbe2a68acc97db 0x2fc628d851d0b3d 0xc4412381430ed5 0x2fb431b866d061e))) (q (q (w 0x2fd62e785f497e7 0x201a4b8c24712e1 0x55c5f54bf78a12 0x2fe62f7860297d7) (w 0x2fee07f80ef0e89 0x1d5a5fec2470f8d 0x1ef25ffc14d02ae 0x2fee5fd873f01e2)) (q (w 0x221e13c88871121 0x3400780090d79 0x3c4c34c019026 0x221e03c8886930f) (w 0x20aa46bc8d70c19 0x256a601c7cd041e 0xe2c41c4c05885a 0x13ec5054c07870e)))) (q (q (q (w 0xd6404483e89417 0x215642a84789813 0x179c16d85c314a1 0xcca528c8510c3e) (w 0x6e41984c0b8516 0x303e15282e0981b 0x13843024c118172 0x17ca609c7f30ec2)) (q (w 0x209260ac51f0a36 0x9ec44b87c7041e 0x30661188298982f 0x2c405682330531) (w 0x22ce45984b89837 0x307613682670161 0x307e0ab8079033d 0x29f2443c247110d))) (q (q (w 0x1d44a14c218d02 0x309655483509847 0x1c3a4fdc3b313f5 0x2c6c5c0470f8126) (w 0x2e0637185689637 0x270a613c3b1174d 0xecc5c24c29834e 0x30b60a9860e9857)) (q (w 0x1832617c54d0be9 0x6fc52b4b7996f2 0xe9c2bb44ef89de 0x170446484369863) (w 0x30d62a785a49867 0x1a0461bc0a90c19 0x183a61dc3331873 0xc9431e4c3d81f6))))) (q (q (q (q (w 0x170c4954c3f8646 0x156e2ad85a49257 0x1732620c4d51705 0xb243024c438886) (w 0x75c0384c45858a 0xb240c681910c16 0x2c06780c503fa 0x1c2623c2b9056a)) (q (w 0x6340c881d704da 0x21d400580cf018a 0x311c302860705e2 0x3162ab85a480e3) (w 0x27fa0c8c5c312ad 0x173c3024c4782b6 0xc8619086169893 0x26da327c0890c9d))) (q (q (w 0x1432591c3b11646 0x7413e852d048e 0x19143158105002a 0x247415082a51736) (w 0x312e10782db05be 0x1b12626c6810661 0x183433482a51822 0x241c1eb83509823)) (q (w 0x81c16d4c4f8b46 0x30b60a78c2c98a3 0x3d461e4c538c2e 0x25fe123897e987b) (w 0x315630b86450a15 0x1b5453e8c4b065d 0x1c4c34086590cd2 0x2d343fe4c578c1a)))) (q (q (q (w 0x3166197827f0516 0x1e5c3fa84ef18ad 0x1fea62bc7bd0152 0x316e11f8247129e) (w 0x18c4082801504fa 0xa0415087fd03de 0xb6c16f828b050a 0x19643348a7d065e)) (q (w 0x18342778c110d02 0x2a43de87970fea 0x31642b687fa94fb 0x2e6c02586450406) (w 0xc3c18982a1124e 0x1a04197828104de 0x1c44306866d0dc2 0x1e5c3fa87d10b52))) (q (q (w 0x1ef4103820d0152 0xc3c137832e9823 0x1c44306866d0d02 0x29f460887ff054e) (w 0x1df253ec0a90f7a 0x315c53e4c11837e 0x315e2c5835094fb 0x310e2d88c430b69)) (q (w 0x187432286f90a16 0x111c2e54c598c2e 0x312c24b892f1406 0x249c30e807d0df2) (w 0x9f413b8015050a 0xb6c16f891d060e 0x196433488510daa 0xc6c107860d0e26)))))))) (q (q (q (q (q (q (q (w 0x125c4ee492f8632 0x1ff4315807d020a 0xa145cd832d124e 0x9f413b80150516) (w 0xb6c16f82a5060e 0xc6c3cb87f50fa2 0x24ac29942a58632 0x1c4146492b8b76)) (q (w 0x2aa429e8a750bd6 0xc5c3fb892b0a66 0x200453e831d0ec2 0x19a442882a5040a) (w 0x183438986810cb2 0x29f4400892f0ff2 0x1fd43cb87bd0152 0x91462340718fa2))) (q (q (w 0x171405e841b0c32 0x1c4437885b10b6a 0xf342b542a58d2e 0x18640e6804b1102) (w 0x27fc61680b9020a 0x1b9c152850b048e 0x185c30e86310c8a 0x2474628820d03de)) (q (w 0x1a0c37086810cd2 0x1ffc15387110c1a 0x1fd43e8892f00e2 0xc6c05487bd0f2e) (w 0x1c64008a7d0632 0x312427184e10eb5 0x24743ff42a58b9e 0x83c3068669054a)))) (q (q (q (w 0xc743b083170152 0x15ac270897a879b 0x106e0ad804b0fe6 0x5640608b5f1825) (w 0x91c4ff841b0c32 0x191437c8c430a16 0x81c0f786170c3a 0x1bc4334891d041a)) (q (w 0xa9c388860d0dc2 0x1f441e682a50ffe 0xc5c05487970fea 0xc743b083190636) (w 0x1ef453e80710bc2 0x142c2e385b080e3 0x16ea152c6cd03de 0x233c30243cd8566))) (q (q (w 0x20c03e86188837 0x1a5e06982b28c63 0x3092366c5d50c09 0x2fec3be47bd8baa) (w 0x24be2288c4e9257 0xc563368c5b0629 0x18f24bdc3290ef9 0x15da53ec2f705f6)) (q (w 0x2b5a5afc25b04ce 0x163e2d185a50b1e 0x2c256bc247061d 0x2a452b4c1380d6) (w 0x311e0df897a984b 0x312e16782cb0c05 0x19dc400828d13b9 0xa3605486270dfa))))) (q (q (q (q (w 0x22aa627c9850669 0xe2c53a48ab8216 0x316e3248bf51892 0x176c2af838b0bed) (w 0x9fc5214c5d8a6e 0x31862c08c5f8b46 0x1ff4631c7ab1101 0x31860548c6118cb)) (q (w 0x290a633c2351141 0x31ae1458c698152 0x161c3de4c6d8ffa 0x31be03c897a8f7b) (w 0x1c9c14a81d71785 0x225c3b0807518de 0x1c43068659147e 0x17ac22285ca98e3))) (q (q (w 0x1be448784458bce 0x31ce19883190c3a 0x884638827f0502 0x19dc3cb87f50c7a) (w 0x31c62d486270dfa 0xa4c44b8c6f0e4d 0x1c42c685a304fe 0x31c2637c60d0cb2)) (q (w 0x15fa638c07102de 0x15ec62f4a7994f2 0x31c43ff85091262 0x1fe4400828d18de) (w 0x317e05487110dc2 0x19dc62f88810ff9 0x317e3fd80a90c4e 0x24c42b683c90afd)))) (q (q (q (w 0x1c2638c6e118df 0x2da45ed863d02de 0x1d840a1897a98eb 0x3840c6497b80e2) (w 0x25ec61f8a7503ae 0x2f6c189863d0282 0x31de61a82470fee 0xd4414f85dd05ad)) (q (w 0x64c0a0806d062a 0x1c417a80e1031a 0xb5e0eb87f714ea 0xc5c61f897b0625) (w 0x29d40eb818e862b 0x31dc0a0897b00d6 0x30d412387f70626 0x64c22d85de8bbb))) (q (q (w 0x18f42c6806b04be 0x1d8453a81d705ae 0x27bc18a85dd063a 0x1834388828d0c4a) (w 0xa243938c3518ea 0x1c43fb8c6904fe 0x317c3fd82470152 0xb5e145870c851b)) (q (w 0x2a4630828d18c9 0x93412d8b68851b 0x16044a7857100be 0x116e13f8b4c862b) (w 0x173c62d8b0314f9 0x82453c45dd8fee 0x24c42b682770792 0x1c4438a86e1116e)))))) (q (q (q (q (q (w 0x1d842ee87ff0a12 0xc5c18d831d0632 0x1c43cb87f50e1a 0x227a393c2470b2a) (w 0x15fa3fbc8dd053e 0x15b430e83c90dce 0x1b84151889f9262 0x1ffc284871112fe)) (q (w 0x16543cb87f50fee 0x1c9c1408285048e 0x142463887108fef 0x18742ee86e70ffe) (w 0xc5c18e83190ec2 0x1c9c14282810fee 0x1fe418a87fb048e 0x165403887970fea))) (q (q (w 0x1c9e2c68a368bbb 0x153429b8a150c7a 0x177603880a90bba 0x18f614583171875) (w 0xa3614685dd18d9 0x17e22c9c5db0b25 0x177617e8553094a 0x142438886e10ad9)) (q (w 0x1c4623828c8ec3 0x240c00d8c2c80e3 0x188c044827d033e 0xa3638a88b7110a) (w 0x2e7a3cbc0891121 0xac457d47f78c62 0x25be1cb896e8ff3 0x198a4bdcadb14c9)))) (q (q (q (w 0x1ec13c4a7d85ea 0x30fe30c8b9e80f7 0x311e5d085590f91 0x317e19b833b08d5) (w 0x19ca337c66f0c19 0xa542b7467386b2 0xfdc241868498c3 0xe3c01e4c6587f2)) (q (w 0x11441c584a898db 0x1ce2638c5f70bea 0x31d622f8bfb01e6 0x2f9a63bc0890341) (w 0xbfc2fb4be7801a 0x173c3ad4c798bb6 0x30c62c38c308eb7 0x31ee35a8461096d))) (q (q (w 0xe8263ec29316d1 0x83c46643c7878e 0xf1404186a8919b 0x12e45db8419087e) (w 0x1acc1c08879096e 0x1354388860d10be 0xa543854145828a 0x31ec31f44198526)) (q (w 0x119a354c85f110a 0x217c31f86af0962 0x207c4c34bb7910a 0x31ee2ac859e930f) (w 0x1b9263fc3fb1069 0x10743ec4c818c1e 0x183a641c33b0fa6 0xf8c25c84b50182))))) (q (q (q (q (w 0x1aa2642c0870102 0xa7c3624c8782ae 0x1f8c0a6875e9913 0x32363118a969917) (w 0x32340cf830b0cdd 0x146428a85e48cdf 0x323e1858278991b 0x19c419982710625)) (q (w 0x15342fc4c918cfe 0x1fcc07f87be9927 0x304e1498c128fe7 0x12e264ac06d0159) (w 0x1c4435983c5878a 0x162c60d4c9789a6 0x326603580ac9837 0x63a64dc17d0159))) (q (q (w 0x23c0564c9d80d6 0x241c2534c9f80ca 0x1b40c54ca181c6 0x32761928c9c9947) (w 0x32961ee80c30495 0x221a653c0e10269 0xc8c0c648878512 0x58c3ca4ca981c2)) (q (w 0x91c4184cab82ca 0x19be0df866e995b 0xa2c40c87db187d 0x2bde17c8af6987f) (w 0x1c72083c62d020d 0xc945de462d863a 0xc2c1464caf8b12 0x19bc3118b9b033e)))) (q (q (q (w 0xc6404481bf152e 0x19be14a8bda851b 0x63a2adc2950ab5 0xa9c3624ca5994a) (w 0x32ce09880ac9963 0x32d60e381cf0e39 0x12da65bc10b0d49 0x17aa208c4b90822)) (q (w 0x116409b4cb9890e 0xd64296445988a2 0x32f603a827c9977 0x4e265fc3fb0ed9) (w 0x1b2a660c4a301c6 0x330e0068009001e 0x28fa662c1c70ebd 0xa4c39a4cc7838e))) (q (q (w 0x332e1318b689993 0x28da666c15b0c31 0x5646664ccf8b16 0xfdc1fc89d8999b) (w 0x1a12668c081010e 0x325c3454cd3881e 0x1f4041819b0c36 0x119c57a846899ab)) (q (w 0x335e2a085ea95eb 0x217c30d84d10d16 0x1f457a819901ee 0x189c37e84870106) (w 0xf120ccc7130d5a 0x664269885f032e 0x66624387110d66 0x12ea1e2c2471445))))))) (q (q (q (q (q (q (w 0x2f9a1cec155073a 0x2bd611a8a2384b6 0x1cba66cc48710b9 0x30ca66dc787183e) (w 0x225c3f54cdd8e16 0x3386123882c99bf 0x2022671c1b713c1 0x14244984cdb99b6)) (q (w 0x1d42673c76919cb 0x73439c4ce9839a 0x1e5c39c4ceb837e 0x2eda676c7430e8e) (w 0x33725dbc48901e2 0x243ce4cdd801e 0x330a677c00f001a 0x125c3f84cc39036))) (q (q (w 0x211c1fd8cf18e86 0x33d63cb880a99e7 0x2dca677c80519dd 0x33cc2834cf785ee) (w 0x33e61d889b699e7 0x12a267dc70b11b9 0x2fd43248ba30aba 0x33f62c084568abb)) (q (w 0x168a671cce31459 0x33fe51c886f07a6 0x11f2680c08f07e5 0xd2c2554d0396ba) (w 0xdb44b28d029a0b 0x2a04615886e9a07 0x25945ae8871146a 0x2596569852106da)))) (q (q (q (w 0x14c251ac5211a05 0xdb423e4c2b8a36 0x340048bce9a07 0x341e29e8866979f) (w 0x1f8a542ca851339 0x6740448d0982ae 0xe142554d0b8342 0x177a255c47908fe)) (q (w 0x28a24b1c96316da 0xbc10f4a2986a6 0x2db64bf8830805f 0x235a686c6310cb9) (w 0x21243b14d0f8ca2 0x142414e49e193c2 0x86411a8532853b 0x344e0f585789a23))) (q (q (w 0x34563a884890ff9 0x1d7a68bc3f31295 0x34663b1876b12de 0x1ca5d8c23b1761) (w 0x44c5f0407384da 0x2f8616c8c7484db 0xe72620c4e91881 0x13dc604439d89ea)) (q (w 0x262e0fe898a89ef 0x29e23dec51f0f79 0x7944934a798a2e 0x163e0ff858e924f) (w 0x321227dc4fb1251 0x13a40a2492989e6 0x5de2798176828b 0x24ba274c4f5183d))))) (q (q (q (q (w 0xa4c2c744f58b42 0x104627984108b1f 0x2b020a2c1b70289 0x2e4c21c844b0696) (w 0x1f7427887d089e7 0xa4382492f866e 0x2f24405470594de 0x9861308be69583)) (q (w 0x2e4e3b78ce70ed5 0x1daa604c57b19c9 0x307e4bf86c5029a 0x26125eecbdd0f09) (w 0x317c3e84c758a9a 0x25fc60f880898bf 0x28d41178964983f 0x13124b2cb0b1372))) (q (q (w 0x12045344c85885a 0x192c000821494d3 0x60f286410cb6 0x428985171261) (w 0x9f412a82bd0446 0x91c44b83c50626 0x19b437088b70003 0x145e0ab86370c76)) (q (w 0x196e4038ac1101d 0x1ff2560c8970f0d 0x1e5a672c835090e 0x2d2673c0890a2e) (w 0x114c2554d1b80d6 0x2cdc158811f0b7a 0x47c46d4d1d8862 0x347e145827691b7)))) (q (q (q (w 0x1e22690c32919d5 0x2cd2691c1bf0652 0x15ec3044d25811e 0x201c0a288288c13) (w 0x1f5c40887850ed2 0x22d41a84d278f4a 0x4644554d2986c2 0x4460888cb69157)) (q (w 0x132c20584cf0d81 0x75c09a46c1899a 0xca43524cb781b6 0x634191800e9a57) (w 0xe401d8a75193a 0x14144a64d2d81b6 0x318c0df83290f0a 0x121c23c80709a5f))) (q (q (w 0x30fc6874d318902 0xc4c15e80bb0636 0x1eb44168ce1078a 0x183431288190fb6) (w 0x1cc46928c3f82ae 0x34ce27487ed0106 0x202c67a89f71126 0x34d644286230082)) (q (w 0x22413e852507d1 0x20b467087ed0ada 0x14961c983b70766 0xc74663827116f1) (w 0x252469bc76d033e 0x34d429284cb09c2 0x196437083290f12 0x183438886230d3a)))))) (q (q (q (q (q (w 0x14966978827110a 0x18fc0cf8cf51a65 0x10440583290f12 0x209c44286230282) (w 0x59469b87889a67 0x22143118d3302d2 0x149669785250282 0x102c66a8d3119ad)) (q (w 0xe8450c84bb09a2 0x1f464b8c3f0aca 0x224c0ab80e90106 0xca43c48cf513ee) (w 0x20643ed87ad1016 0x188c31386fd016e 0x1d821d0c8850d6a 0x1fb44df882d19c2))) (q (q (w 0x20cc23284f706a6 0x102c217843300e2 0x133c26584c90726 0x2214357869d10be) (w 0x22ac2178d3089ef 0x13dc243884719ca 0x1b2c1d083290f12 0x59c0ae88828743)) (q (w 0x10242a0886689ef 0x20c03e860f0d3e 0x1e240cf80790112 0x217c31183cb09ee) (w 0x2dc3ed87ad110a 0x3240688d310282 0x209c29286cb0742 0xe866978d231a5e)))) (q (q (q (w 0x3a408c8ce30e71 0x1ce44248a4489ef 0xf3a292c0e90232 0x16f21e7c0e90c7e) (w 0x75c0c445418846 0x71c0df87568d3f 0x335e0df877a987f 0x1e12671c4e10991)) (q (w 0x6fc6954cf5837e 0x34ae0df86a49a47 0x1022697c03b0159 0x318c41a407780ee) (w 0x13843b844098742 0x217c53484b69a67 0x3a4534c8850d6a 0x1aa44004d358c7e))) (q (q (w 0x34de18c82aa8d53 0x10240df83290f19 0x1eac48843a18742 0xd1c2248ab88813) (w 0x79c2da47ab8876 0x1a2c30d8ab983ca 0x13c407e80f706ae 0x210a69cc413144e)) (q (w 0x664448484380be 0x1dea69dc78b0333 0x1e1269cc9cb1a72 0x28ec69c87e90f2e) (w 0x34ea69ec4f106a6 0x29b469e88290f62 0x133c26884d30652 0x121c42f892f191a))))) (q (q (q (q (w 0x1abc311804100e2 0x1c4c3798851110a 0x21444ee4d3b8742 0x34f631386770e26) (w 0x34fe302831714ad 0x14926a0cd3d0741 0x112c69f45258246 0x1494698843b089a)) (q (w 0x188c69d8d41092e 0x33f269dc00b110a 0x350e3b78d3f95de 0x350c69c8d3f1a4d) (w 0x24bc6468329164a 0x133c26884d509a6 0x217c35788510de6 0x121c02088850e26))) (q (q (w 0x1eac44e492f80e2 0x125c2928b250f57 0xe8444286231a7a 0xe8469d892f0016) (w 0x1f640cc8786925f 0x12cc36f41998f52 0x91c4bf89ff062e 0x22143118199099e)) (q (w 0x214464687110dc2 0xca4243885f0e26 0x20941e287848333 0xca4619829f0332) (w 0x2c038860d0c4a 0x1b7e3d083508333 0x1e0c3bd87a1968e 0x13fc534841d02ae)))) (q (q (q (w 0x224403a80ac9a4f 0x1b7c032803b03ae 0x1dac3a78cdb0f0e 0x102c6208d27102e) (w 0x350424b85251a62 0x188c35a83291522 0xe844978199110a 0x255c4e888a08333)) (q (w 0x1c4c42f8851099e 0x2a245108376925f 0x125c038852508fa 0x24bc3118481090e) (w 0x6641d08581110a 0xdde54486de8333 0x274637e867713b9 0x1e0c39c88fd0dbd))) (q (q (w 0x288613f833493bb 0x1a92627c8bd189d 0x2776534815713ba 0x1bec3648c090c01) (w 0x29b41a88425089a 0x1b844ee84cf118e 0x75c48c4c098e22 0x31c5c981370276)) (q (w 0x33b42bd858d0b4a 0x2a2445e83890876 0x2c8623e83471642 0x204c35e8a6d172d) (w 0x2c844ee8c09099e 0x34c42058c410652 0x121c24b80710a4a 0x1ad43708d410902)))))))))) (q (q (q (q (w 0xe8444287110c46 0x1e5c3ca48138332 0x2a443d187a10d4a 0x121c1948071166e) (w 0x22143118d410902 0x1e8e40981990742 0x33f44a7825d1315 0x27761d087a31027)) (q (w 0x253a590c487125d 0x2c840384b9383d6 0x2672590c7a30742 0x23ec42b849f0b06) (w 0x2c842188b371a3a 0xe843d189dd1726 0xf4c4ce41998332 0x28ec1f68345069a))) (q (q (w 0xfb41ac87e2869b 0x167c29e81cb0a4e 0x15a41c9857b100e 0x1b8412385090ec2) (w 0x1c4c38888090daa 0x121c4068807125e 0x1e8e0cc83a100e2 0x201442f84cf1509)) (q (w 0x1b8412385690af6 0x204c40485090e22 0x24be40688070742 0x1eac34983df073d) (w 0x123424985250f32 0x1e74020892f092e 0x15a41e488850c46 0x142438886e10ada)))) (w 0x20344098809048e 0xe843e98803100e 0x25ac4b186008d27 0x24be08f885f099e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,492781045625923436017268661062685419585550),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,60452784991338113027678348),(23,126457193234599),(40,1040418382992457758),(55,112712022630541),(56,1753174),(57,130302598029450),(59,831929559200759143003972558859),(61,1360130521396756497),(79,113260302041231),(80,1094492921246490777),(84,95),(85,53199119357155448965939336),(97,8117414157133615882380),(98,136905372541104),(107,1121528809910419486),(108,134156593750204),(131,118477903405421912725274630),(136,6752197464743073595422),(147,65289927304997658451706002),(149,963870386017198219),(162,34760307072599182939512861),(164,13651113095330943262770),(181,914317596245057682),(182,119857371906203),(183,16308953269),(187,12765628834750780792858),(188,4908912642396202648349303235002568),(200,132506923532405),(204,5030607100016894820942516463558688),(210,120410818969754),(211,15503319175),(212,136905372786854),(213,108208048433055081740124230),(226,175925081907217),(229,1049465171377447046),(238,1414163271699013671),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194621209362531),(266,10847144912192706764806),(270,100066833784966),(271,126455112851590),(274,7302553858654636807934968194465862),(286,70124486732194071539032209),(293,981896329801457810),(294,11544125578),(295,972895730301067431),(297,901329760518984575619112189995),(300,128452353101016640017219596),(303,1099008064873668765),(304,1067478468093370536),(310,968361341193633816),(321,6308626457),(323,136349643120727),(326,30226613834072245303263263),(333,16107577488),(334,916185044975410292786373419111),(338,549957784193497929607120731413282958934050),(341,11289920813158069854226),(345,100067639189650),(346,133053122248883),(347,133052988022930),(348,133053122240658),(363,62128715694112),(370,711652312129151006),(371,101716839293074),(374,9187523510828996944073),(375,972895731106373811),(376,16443400371),(384,1121523315305160857),(394,1974507),(400,117269494126181939113377821),(417,75264044968212307621019794),(422,74962293200719308108980422),(431,12027736546106405347334),(437,963883580156223566),(440,8597218685024632193230),(442,131951596527640),(443,74962293209726508034851015),(458,2028466291749516073564784185065478),(462,12765628834200420605963),(463,12175256455500821782538),(464,9150666050926625734750),(465,12175328519691929477130),(482,1414189112973738015),(483,262471398731836522570574807046),(486,1099011911956463762),(487,453133812519664054371885465624),(503,968387732895309959),(511,1058472916629209118),(516,6308495377),(520,57491443542417847953778846112267059206),(524,8892357563211104788625),(525,1099003668102447292),(526,481935743771099215),(527,12470512453668838203410),(546,13873626949019069382708),(555,15839617196),(556,8154420235271450837128),(557,16175161393),(568,73752592532275843088703636),(584,8634058125027981770890),(597,9150553451042148909206),(608,972895730300936330),(621,1026942225773822109),(628,1288079523354763281),(629,1035947225669755014),(630,1058459725241376906),(631,491551),(632,12618090910408166268998),(633,599233709255209296722970951818),(634,132505983983792),(635,47524931419261979149410900668232441880),(636,8296213655892576140887563882840074),(637,43432857034774),(638,1040449725315596422),(645,194620672491619),(646,194621209395299),(647,10551929453568162258970),(651,710612040883729943690815463438),(658,5801383230798253383055999871746072),(667,136904768413877),(672,1099011914171326642),(673,8892357583554284716208),(676,13282160193960348811304),(677,1121530461929537689),(685,132504641413265),(686,9187573041076901322904),(687,1080992019110232232),(688,1117020816129196200),(689,1117024664621220008),(695,136905372336297),(702,136905372827849),(703,1639371844329504812),(711,1121528812594897041),(713,9187559541273404022956),(717,1044935180919889974),(720,16175112368),(726,11437508310083813433366),(731,136904567341208),(735,120410080518298),(741,1675403390463148084),(742,1675405039931916340),(750,1121523314298642585),(751,1117027414004367540),(772,134155184078957),(774,3539038),(775,14351864145614343323654),(776,120410415939723),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,3449143),(784,3023169),(785,3514655),(786,3547451),(787,3383390),(788,3186959),(789,3186967),(790,85771571142672),(792,14942159955973921456143),(793,1121530463943221433),(794,3383583),(798,12684501024),(799,423355959239458838),(800,14499591230488700059682),(801,14794739135668052885538),(802,3187043),(803,3187015),(804,136905506881720),(806,14647165200672710262850),(807,2914855806014849286175),(808,255045873673483131460744527882),(809,10604380193),(810,2482270),(811,131951999180830),(812,3547439),(813,911198831170329092483483123760),(815,918845935957803149),(816,120410080534685),(817,65288783476248604570755208),(818,1058472920723611849),(820,3547447),(821,3383611),(822,3416379),(823,132506654679185),(825,13208332681419566997559),(826,80273610948709),(828,134156258074829),(830,270242368740130842),(832,3547457),(833,51680737902614),(834,2028448957264014187361744988487686),(835,3285347),(836,14942313105852063088706),(837,15052993570294320398402),(838,3318091),(841,2765621836168703714462519658578970153595912224),(843,116010692018355),(844,15772377293),(845,3481935),(846,3514703),(847,56825306493165181198278796),(849,16175169641),(850,711649014735487006),(851,12507189738243388162054),(852,5030567456313671398602503425875994),(854,3449175),(855,3514711),(856,3383643),(857,3416411),(858,3514715),(860,247616118703174372530829410332),(862,1035908187906162790),(864,542278793642907660631004151830),(865,3514721),(866,51681073446938),(868,1089951383434608754),(869,1080944184179867760),(870,133605428469948),(872,1121530463943221430),(873,1098998170074448028),(874,3449191),(875,3481959),(877,2271889873848535090615370251567138),(879,9150670554529273643208),(880,3416427),(881,3481963),(884,702641815480746012),(886,29922832695026112912244742),(887,1116972981198831736),(888,3416435),(889,3449203),(893,1053922586415644778),(895,9187568547372878684306),(896,4464634535077707710496),(897,8080642293663725174896),(898,73148055835457595490033799),(899,391851652568793113),(900,1103507266723184821),(901,1026919683100868776),(902,51681073430560),(903,127007485730951),(904,3407966),(905,3440734),(906,3473502),(907,4243215057748501389391),(908,121509928083598),(912,21475098653),(915,136905372786861),(926,684627416971264024),(941,1121529912509513940),(944,4243233078744483184682),(954,132505983885488),(968,819735405792378934),(970,927821796849270862),(971,1288079526508888095),(972,14315123807345938333762),(974,981864992377716826),(976,5030634339535196795101709048905935),(977,41210976781974788188735233802017423392),(979,2454431560583041301546289728946210),(981,599232500292500697545736077446),(983,172626681258013),(985,1035948325181448397),(987,7637861860511566610566),(990,9039999101135031689382),(1017,8043744286519219970071),(1019,247607957051781775102520213519),(1020,133605361115283),(1033,136355684163819),(1052,1094495120471548102),(1053,136355549659256),(1054,2629919),(1055,11843233051280771596310),(1056,8412710711340798935190),(1057,13892935819),(1058,126454307012669),(1059,1117024659184681049),(1060,1288079523354763286),(1061,10552654622726823018518),(1062,29058531360),(1063,19260637216),(1064,3449209),(1065,3088705),(1066,7969961829223145488518),(1067,1026940026482163865),(1068,1089992620221554834),(1069,3088695),(1070,66528238878808),(1071,51683221241888),(1072,119856968712225),(1073,131951999713310),(1074,2028448957264014187371642338213922),(1075,66527433572440),(1076,136905507037366),(1077,1058466323519676623),(1078,13892149319),(1079,127008023109834),(1080,9150666051479401988294),(1081,13892804747),(1082,133604757127314),(1083,129206509478030),(1084,3547423),(1085,118211392708743),(1086,1360143716006101034),(1087,113812742398087),(1088,21475762208),(1089,1080983767806247005),(1090,3506270),(1091,481935190055444497),(1092,131951865233469),(1093,113812742332561),(1094,8412683683694915035271),(1095,15772262570),(1096,1288079523354763278),(1097,157236269932558),(1098,8523422700980582056135),(1099,166033436835854),(1100,101717040849042),(1101,16375980203),(1102,8486470663288824971398),(1103,60149838704092447404342545947379957794),(1104,16175161576),(1105,132506923385002),(1106,1121523864993988761),(1107,136905506832562),(1108,1121530463808848073),(1109,6752197464743073595478),(1110,64987179116067311202762888),(1111,55314591967526261657600136),(1112,2892097),(1113,28413151371721600210911258),(1114,120410416455834),(1115,3481903),(1116,968391031765778567),(1117,1876124),(1118,128107534688406),(1119,7822338331537795268742),(1120,21139783712),(1121,1878064824006098994),(1122,133605361377458),(1123,1876188),(1124,16309199026),(1125,2547999),(1126,463922442357047310),(1127,125359158419656),(1128,1117010367546597430),(1129,1876156),(1130,16309330098),(1131,51680268075046),(1132,3468402265405652336672),(1133,986407080079843475),(1134,16712097970),(1135,127008023109774),(1136,136905507012824),(1137,2744607),(1138,16174915760),(1139,932353985121222790),(1140,990912328639307915),(1141,133051376877629),(1142,1094495120404168850),(1143,8633787858466026315806),(1144,8929278060856559296542),(1145,75263159357832243644145800),(1146,716156463526002742),(1147,8043748777478558138458),(1148,66196252509633430609363084),(1149,16309330130),(1150,118211795427475),(1151,16174620839),(1152,1035914786183626779),(1153,423355959239426062),(1154,16711983288),(1155,132505715417264),(1156,9187568539678377894089),(1157,8892371093803075444872),(1158,129207381868717),(1159,16174678121),(1160,21475098641),(1161,132502963200105),(1162,118211392684167),(1163,136351858475181),(1164,101716705247376),(1165,113260302041103),(1166,170432020275238),(1167,7969898772231695442056),(1168,614088687900872197106937569428),(1169,113809588076679),(1170,977399330801049742),(1171,247607957162471252242194317318),(1172,963221926042033299858917703695),(1173,7896026205551489368087),(1174,1693419988063027285),(1175,5030636816019184670646338132312096),(1176,199018853261410),(1177,166033436753934),(1178,32988167667738),(1179,7563957791726800871560),(1180,131955221053470),(1181,131956832059494),(1182,170431214968854),(1183,972895731106103367),(1184,15771852939),(1185,129207314800782),(1186,133055739748507),(1187,927828395126538267),(1188,1080950782457413659),(1189,16107815056),(1190,544997684231782488),(1191,16175161514),(1192,127006882054278),(1193,13651581469692323971154),(1194,14764908605),(1195,134156593750236),(1196,127007485845639),(1197,8412701704141543784598),(1198,1666395090623021111),(1199,1026941125658230984),(1200,118211393175753),(1201,9150688575523980214422),(1202,9150675063626660503759),(1203,48060409819999336426815512),(1204,130306021105806),(1205,15839494325),(1206,1414193508939915290),(1207,1630362445917413455),(1208,486447588594647066),(1209,6774919088359350094984720541106190),(1210,202317723697256),(1211,127007486189710),(1212,13355960682153647882282),(1213,616566683747412938019330187468),(1214,14764843069),(1215,58830180810802),(1216,132506990731465),(1217,170431214968882),(1218,16175136817),(1219,1089970077414260850),(1220,1062949579429642294),(1221,1117025764669620397),(1222,16108003534),(1223,1058466323049865370),(1224,136903493386397),(1225,16107307057),(1226,932325396946477086),(1227,810742502202261534),(1228,118211594494102),(1229,133606502260949),(1230,9150670557827942875336),(1231,968389382498336903),(1232,1040449724912943238),(1233,1026940026280837319),(1234,120410617782426),(1235,1026942225236975816),(1236,1693419988130127897),(1237,833265998635532440),(1238,1121528264047395029),(1239,1914089222441615402),(1240,136905573728361),(1241,132506990739505),(1242,15839494205),(1243,15772237962),(1244,127008023109798),(1245,1094495120471548054),(1246,136351858450599),(1247,129207314800838),(1248,136905573990569),(1249,1040449175492542598),(1250,10551929440923711389721),(1251,423388948615282714),(1252,972895731106177177),(1253,103367400792108542938767439),(1254,8634067138824709456076),(1255,916185041101089603360561643547),(1256,1855615545748684832),(1257,7342524800849396482188),(1258,995415378779332754),(1259,136905372786864),(1260,2028466291749516060052333485178886),(1261,16174096433),(1263,2842718),(1264,86446239585475344420036630),(1265,564565645462391544464620978314),(1266,1040449725517127830),(1267,932353985725317264),(1268,900821639964467334),(1269,15772278989),(1270,131956025802831),(1271,132506654793897),(1272,15052993570294521757762),(1273,12987052815129656950809),(1274,5903674262249203130504),(1275,423388394899628054),(1276,55616491349509745386070151),(1277,120410415964299),(1278,131956026753114),(1279,51680402292762),(1280,118761685926023),(1281,51683221241881),(1282,13893189767),(1283,8486475169637500305608),(1284,1035945575932575944),(1285,23879015370781403396653070),(1286,423386749323591750),(1287,289712427268365160154757873716),(1288,136904701575337),(1289,15503925449),(1290,136904701305001),(1291,136905506611381),(1292,1558296054712582175),(1293,127007486042247),(1294,1121530463808970968),(1295,136905507045596),(1296,21476286496),(1297,1026919682966642856),(1298,1058472370632253645),(1299,12618090910408166268950),(1300,74961333870937287085711431),(1301,1396163716932059167),(1302,1116978479696125980),(1303,50033685037085),(1304,12618090908207934595091),(1305,1062978719307120844),(1306,9150666051478529630358),(1307,136905372827879),(1308,8634116677871190270156),(1309,1053962173465329862),(1310,1099010266179010764),(1311,51680267993117),(1312,13892698187),(1313,6308626464),(1314,1117012564556595289),(1315,123616539322239865447612450),(1316,65289410746611903719719060),(1317,1085497260689260576),(1318,134156727500883),(1319,16308133939),(1320,15533252951300326744102),(1321,1085494518554927248),(1322,1040449725516931207),(1323,6308724768),(1324,8486466158039729242251),(1325,70730646931632093518201032),(1326,19260735520),(1327,73450730012249808406995078),(1328,6308495389),(1329,2068998919981883390543564107759622),(1330,75264487762133718606119112),(1331,9187541523578440220872),(1332,64985297250897379620814874),(1333,132506923532469),(1334,1117025764669882573),(1335,118211594018951),(1336,129758144471245),(1337,120406858768467),(1338,125359158263965),(1339,132506990641325),(1340,33853944681719847509622818),(1341,1117025764334338265),(1342,65288746582760457151651976),(1343,10551929453568162258958),(1344,8929264583050610270409),(1345,132506655056073),(1347,136904701567177),(1348,132506990485703),(1349,8412683683694915084441),(1350,1040450275608436886),(1351,127008022913159),(1352,16309215445),(1353,1044962120432017577),(1354,1044962121573015718),(1355,3506207),(1356,1058466873409224843),(1357,1058466873409249419),(1358,132506923524301),(1359,7564079388915934544008),(1360,5792966769611910512776),(1361,13208386729564038815782),(1362,8892371093253520957623),(1363,12684976266),(1364,15503794342),(1365,720655664502865969),(1366,1062978719508545742),(1367,1040450275608019079),(1368,132506923507913),(1369,1058471821144867020),(1370,63475173277808086433841299),(1371,8929215044004330766538),(1372,203417369329699),(1373,9150666051477522792621),(1374,118761684885527),(1375,120960977158219),(1376,11142887349698013937678),(1377,599233709292125307270466224332),(1378,990858444783943712),(1379,1040450275608092807),(1380,136905372819687),(1381,972895730502123655),(1382,127558852460712),(1383,134156593627341),(1384,136904768807128),(1385,1117024664486740134),(1386,132506923425997),(1387,172630506700850),(1388,1121521666105204940),(1389,136904701501641),(1390,1040450275608289415),(1391,1044962121707339982),(1392,1121521666105114777),(1393,113812943659143),(1394,1094495670428213395),(1395,136905372786904),(1396,522480785271013458),(1397,136905372410025),(1398,129757137445021),(1399,129207381631133),(1400,1121523865061089449),(1401,1121523315305275561),(1402,1049464069583937707),(1403,65288746528717261354746001),(1404,16175161449),(1405,133605361074323),(1406,9187573053174482428104),(1407,1085497268139040913),(1408,9187573048775831920855),(1409,134156593365165),(1410,75264598474123358255087816),(1411,75264598474123358187970760),(1412,129206509478086),(1413,127558852731087),(1414,1035947225669820618),(1415,8929215044004330725581),(1416,1121523863249158325),(1417,118761685901447),(1418,932356186828841099),(1419,112443752355270242096283730),(1420,120410416398475),(1421,279804675123363607700318855202),(1422,8412701696994047139994),(1423,6937391252185562137352696987500616),(1425,15772377295),(1426,15772278923),(1427,127007486197961),(1428,995415378108162204),(1429,1116991675178483832),(1430,100066833784975),(1431,13893156879),(1432,1026942225639629000),(1433,13355924648408021327914),(1434,129206508961931),(1435,1094493471136735379),(1436,136905506857170),(1437,9187564043225576104141),(1438,1094493471136465043),(1439,1085496718115152076),(1440,65894353330339971014918343),(1441,129207314800775),(1442,136354006221005),(1443,1053962174002225353),(1444,103916064104594),(1445,133604757094517),(1446,16175161520),(1447,61479228978961233119319965065135325250),(1448,990912328840200339),(1449,1630361895557480459),(1450,1044962120432017543),(1451,1089990971155439762),(1452,1044962120431968425),(1453,1040449725315375251),(1454,9150666051479402127558),(1455,129206173704365),(1456,100067437764751),(1457,1121530463137489065),(1458,544997683627753504),(1459,113812943519879),(1460,16174678189),(1461,5903674262249538740366),(1462,9150638968849748688946),(1463,1085487371528036553),(1464,1121528813199229129),(1465,136903694680245),(1466,134155251327164),(1467,133606502006965),(1468,51681073381402),(1469,8892375604000712196296),(1470,1121528813132128461),(1471,1117024664621359281),(1472,1914089222441812010),(1473,12765570287955625000989),(1474,116009685147786),(1475,113261911916561),(1476,972895730904776839),(1477,819742552953331766),(1478,131955221250102),(1479,6715331001493094449206),(1480,100065222451254),(1481,1085496712611577990),(1482,9150404803113427607606),(1484,15089733908563597942790),(1485,1747451634491203618),(1486,21475270688),(1487,1819509228529131554),(1488,819754099772031030),(1489,16309231829),(1490,981904030141407378),(1491,120960977551507),(1492,134155184021661),(1493,8670951612625578180746),(1494,8596975459854200217740),(1495,14765400237),(1496,128103306305670),(1497,132506990387373),(1498,113259899133976),(1499,3468397761254389964825),(1500,8523422699330979070151),(1501,69823878784447326914666650),(1502,136905507045564),(1503,1026941125658214554),(1504,8486321992267675230262),(1505,6494015110253986848910),(1506,990912328102027403),(1507,13651113095330339184727),(1508,13577348635934797389872),(1509,8892141388778314014750),(1510,65289410570967669760229521),(1511,1026919682631073959),(1512,1896078671618916402),(1513,6174736409),(1514,1693419988130340967),(1515,134156727836887),(1516,1094495120471548039),(1517,132506654736553),(1518,8486430102296889712670),(1519,170432020275222),(1520,711652309847171095),(1521,810742502202212376),(1522,1053941280395296874),(1523,1026919682631098536),(1524,927840490828922958),(1525,119857236664347),(1526,86446239585475344420036622),(1527,1121528813870039208),(1528,1974501),(1529,4746623636263194528103375608995854),(1530,136905507012792),(1531,8486484121854260568154),(1532,1121526065225236665),(1533,963870386016215063),(1534,128655074705451),(1535,86871888322587),(1536,1035926881885814886),(1537,1117019163639873575),(1538,8966144560948835467414),(1539,1094502817254269129),(1541,175929444237344),(1542,175925887229977),(1543,1396146123604934675),(1544,117658348077089),(1545,8892109854235006476430),(1546,16711983320),(1547,11142887389289425272846),(1548,131953811923116),(1549,71636418751944106087399564),(1550,1067448230181216398),(1551,8634058096983052615730),(1552,29058629657),(1553,129207314800655),(1554,491552),(1555,1058466873409659027),(1556,1040449175492542607),(1557,15504023750),(1558,14351864145615215878150),(1559,1121530463808970936),(1560,129206509478058),(1561,1094494570581213330),(1562,132506654941360),(1563,432),(1564,321),(1565,4026925088),(1566,117570471175457090184601610),(1567,10604478497),(1568,190221619183645),(1569,112443752355270242096021554),(1570,14765433011),(1571,75264229273503114548084790),(1572,136905506914492),(1573,15839207605),(1574,29058629664),(1575,11807001692895299420192),(1576,170427993702441),(1577,2028404384168011861222356397809670),(1578,262474119626695491017844785186),(1579,1085497817626738888),(1580,503637843795665278203456558679590902759458),(1581,9187573048773751275677),(1582,75264487744095128357609640),(1583,1540348726613663766),(1584,136905372278929),(1585,7584071712),(1586,2028461339989211299521756143894534),(1587,132506923180201),(1588,393248),(1589,925728),(1590,1049431081818857606),(1591,110025605532102609328242730),(1592,9187577548526832779416),(1593,511837853857419351631924939263335645593632),(1594,136905372786737),(1595,10551960991959693385750),(1596,136903694655641),(1597,136905372827817),(1598,16174653585),(1599,136355548954703),(1600,13466420430076284846086),(1601,1053962165746786371),(1602,1094495670428688586),(1603,3468402267056731586591),(1604,98412599410714),(1605,981897978934050843),(1606,206716307021912),(1607,1360120625791983630),(1608,1927573628011102223),(1609,1121528813870317752),(1610,7563885732482690171016),(1611,51683154042906),(1612,6383294111765278867592),(1613,48362825760364177378099336),(1614,8117346603139205382289),(1615,7637672708777528352904),(1616,614091105273031192835504939157),(1617,66498483964537087903039633),(1618,4787193425973100968204719336169612),(1619,55617266144289887205113992),(1620,8117382631936224346265),(1621,8080601732130087682126),(1622,136355146301483),(1623,1121529913650028701),(1624,517965638221094938),(1625,48362678168397189192204428),(1626,10470162465),(1627,55616380669045303061651592),(1628,206716307046487),(1629,13208332681419566997542),(1630,166035852705830),(1631,131951864963100),(1632,75263491412736369298186390),(1633,1080962878159519856),(1634,113260167282721),(1635,6308626461),(1636,9150670525388523765776),(1637,16174784685),(1638,14942272563556993163270),(1639,136905372786893),(1640,30226503189645947121713167),(1641,156546505898354161178027518096747805097990),(1642,136128567043233127768858291591534608531471),(1643,113260301500449),(1644,66528238878807),(1645,708172432675177037099459919904),(1646,73450656238788712510881960),(1647,11142887376088306417678),(1648,131957099724843),(1649,120410617389210),(1650,1117024663345430617),(1651,282282671486287056044596396063),(1652,131951596797985),(1653,10604445729),(1654,86446239810690518213722136),(1655,981883686357368922),(1656,1117005967486820430),(1657,871584749913088801010831032352),(1658,126454441230369),(1659,136903694672053),(1660,129207314800778),(1661,9187573048773214306472),(1662,16175161516),(1663,72846414748459278966317232),(1664,113812742217867),(1665,1040450275608486038),(1666,1117012018358452376),(1667,128101225578584),(1668,981897973699174427),(1669,86446239810655325788561430),(1670,11326598117526849339407),(1671,17115838919443833611031624328637726730),(1672,127005875380393),(1673,1058456972905496710),(1674,1080981568514555993),(1675,131954684067982),(1676,109416420733248415315361820),(1677,6494033124652764766344),(1679,166033839439910),(1680,12282167329),(1681,824239005419749409),(1682,129206508986507),(1683,1520415935526021610688600698109282643202664025774608760864),(1684,68916852360328629752225946),(1685,711649014735487009),(1686,564549020739889268130908872841),(1687,7416311777693990502540),(1688,115458788237401),(1689,1117014218320576540),(1690,64983231206553371181047834),(1691,11289920817006494769170),(1696,614087779472288337382037192736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291423e88fd06ed 0x1a4c08f892f0902 0x91c28485690af6 0x1c4437088131012) (w 0x203440388050742 0x33621bbc1990f46 0x295c18b86050b86 0x121c42f84cf0d27)) (q (w 0x133c56247a380e2 0x22444b492f90be 0x16943f1880904fe 0x1dfc45e83611142) (w 0x11f421183290dbe 0x120424b85251a62 0x18343118659125e 0xe843d18805110a))) (q (q (w 0x6660cc837713bb 0x295e4a7825d19f9 0x1d343a9829d0e9d 0x34c427084f6950b) (w 0x121c03884970992 0xd4408c8c4e9643 0x2a1653688c7150a 0x16842d288bd119d)) (q (w 0x2a1427084f71442 0x1c41948b210842 0x1b844978487092e 0x1c4433b86230de6) (w 0x204c31388850e26 0x4ea27bc1990742 0x1c22d0c3850712 0x13dc264842d0d26)))) (q (q (q (w 0x48c59046938332 0x121c038842d08f2 0x221442f86230902 0x66427b8693099e) (w 0x34c429280708333 0xde227bc487092e 0xb2c19345a18b42 0x231c62783508d27)) (q (w 0x19dc25f842114da 0xca41e7862708f2 0x1204243849700e2 0xe840cc8141125e) (w 0x3442e0437786ee 0x2a8466d43cf819e 0x1b7c6938ced0712 0x13c02a88c710e6))) (q (q (w 0x133c194816d02e6 0x102c2118a6908fa 0x183443c84f70a4a 0x1e8c0cc81410742) (w 0x125c240837713ba 0xddc0cc83cf1a82 0x217c6638a2c897f 0x301c2d3811904fe)) (q (w 0x137446785fb1082 0x1740b284c5099e 0x23145eb88fb03da 0xf3c1d087a3085a) (w 0x12fe0cc8377097e 0x2e4c02e805b1145 0x12fe25f83a10332 0x16f469885c310b9))))) (q (q (q (q (w 0x12fc06780c901a2 0x1c6a0ccc3770332 0x1dea1bbc1cf039a 0xde225fc78702ee) (w 0x23c1a680ad0712 0x1e2c38b877a8a4b 0x169e0df877f0f0a 0x194c61f80650a4a)) (q (w 0x6641d083290366 0x6646918071090e 0xde41c28a488a4b 0x36c24385a7069a) (w 0x33ac61f8c110216 0x6cc1d085250652 0x14961d088130332 0xe5c3bd8b471339))) (q (q (w 0x24c4123857b0ada 0x1dfc3c188f10f0e 0x204c0df87110dc2 0xe841948cf50a4a) (w 0xc6468745258332 0x25fc0ac832d0636 0x30cc123829f13fe 0x169e3bc877f0f0e)) (q (w 0x119415685d71499 0x1dec2d183591796 0x6fc2d385811a4a 0x194c0388487191a) (w 0x1c4c35686270dfa 0x1072156c04119ea 0x1dec20585a78a06 0x1dfc3c387a1113a)))) (q (q (q (w 0x22f445047178f06 0x1e0c05087170dbe 0x34ac1568119037e 0xca461f8ceb0742) (w 0x56c25d471b8332 0x18bc1f680030726 0x1dfc3b981030ef6 0xd4c1ae8359037e)) (q (w 0x121c2328467066e 0x354205843100e2 0x2dc158810b01b6 0x1c4435686b30e36) (w 0x30fc67a812f0e26 0x66416c832919d6 0x228c38b435d8a4a 0xab408c81bf0142))) (q (q (w 0xe84695824b00b6 0x92e0cc8c3f19d6 0x3446988b4b0bd1 0x1bf412580cf0192) (w 0x14941ae83290c4e 0x92e0e386e8819f 0xd4c1ac8b190ef5 0x204c14e8786855b)) (q (w 0x1bcc370878b09c2 0xe840df87130e22 0x33c1948cf5187e 0xab4506429d8332) (w 0x10b40388487037e 0x33d461f8ce30816 0xac40858ab4855b 0xa741568d2b0866)))))) (q (q (q (q (q (w 0x33c1948c3f19d6 0x58c695429d8332 0xca461f829d02ca 0x1e0a067c199019e) (w 0x204c6564199837e 0x334a14ec28904f2 0xe4c4bc42ad882e 0x204c1f88831195a)) (q (w 0x224c3cb80750fe2 0x221438886230dc2 0x1e340df83a1101e 0x33c41b882b0652) (w 0xa7603c829c86bb 0x2db413e82a30ca1 0x196441087df195a 0x53c14088130c1a))) (q (q (w 0x224146819f0e1a 0xa7439a89fb0fe2 0x221430686230cb2 0x20843ef87b50742) (w 0x104194878d037e 0x33c41b882b0dde 0x293c25d429d86ba 0xfc44188393078a)) (q (w 0x1d439a87f11a4a 0x55c44984e90f2e 0x183431186b50c4a 0xca43c681bf110a) (w 0x33c377880f053a 0x67c647870c853b 0xfc439a80750512 0x221431183b313f6)))) (q (q (q (w 0x13ba20bc60d0cb2 0x105c146c7f1051a 0x6fc41087df0f6a 0x1bbc194878d053a) (w 0x26cc13c429d819e 0xfc41f680750396 0x1d8449883930af6 0x20ac4188cad0a12)) (q (w 0x10bc3814417906e 0x165467c8417023e 0x1b8430686590016 0x1ed41d0828d0e22) (w 0xca43c688210fbe 0xa361ae80cf053a 0x3541bd842b0dbd 0x1dc444980db19aa))) (q (q (w 0x134431180e90eaa 0x22144fb8bb709aa 0x1f7c3da88010d52 0x2dc0df88231042) (w 0x1b7a1aec80f02ae 0x2cdc06a899908aa 0xe841ae8431023e 0xa7414682b11046)) (q (w 0x2bec06783290f1a 0xa3614e828d0562 0x93214ec247105d 0xd762d1857716be) (w 0x1c45c843b133d 0x13a60038704882f 0x1702292c5d50a81 0x13122a0c2b10862))))) (q (q (q (q (w 0x113c09b46a9875a 0x1c0e0b38b508dd3 0x1c161a583d3156d 0x2d72316c62d0661) (w 0x25c59a470d9856 0xdb426089b88e2f 0x1aa635489cc8e37 0x1e0e1b3824f0a71)) (q (w 0x8723d0cbe11255 0x14e41c888ff0042 0x109c4e640218a9e 0x25c0d8421d8696) (w 0x1f244c188268f47 0x208e08e8b3c9003 0xc4a449c005077d 0x5a454c48a39916))) (q (q (w 0x225644a88389173 0x17dc4e089ab0b75 0x23fe2a68ade91e3 0x153429982290add) (w 0xb34073422997de 0x28ca073c137027a 0xf441dc456f8b02 0xa4012847c8773)) (q (w 0x20243cb87ea9257 0x1dec20e8786925f 0x55c25b49798efe 0x29145e949ab8152) (w 0x73c39249b38e8e 0x28360e7872893bb 0x195a510c1cf0e5d 0x6fc3bf4657837e)))) (q (q (q (w 0x29360df87869493 0x22ca534c65719ad 0x22ce054839717fe 0x1dc2542c1b90e6d) (w 0x1d3a54cc0a910ce 0xfec6744aa1839a 0x2bee054885e956f 0x20fa459c2471165)) (q (w 0x20fe0548c0d01de 0xe5c56b8a4f0969 0x19ae05486b10cd6 0x193a358c40b0839) (w 0x9f2327c27f048e 0x293e054820f0caa 0x168c2ac8585132d 0xa4c67745858b4a))) (q (q (w 0x2a469a4b21852a 0x2d7c3ba4b3582ae 0x15645784b3d87a2 0x2d1e4d5897895e3) (w 0x1825a5c08d0df5 0xf645d6409f813e 0x2a160da8a8496a3 0x203c2408d070b3d)) (q (w 0x9fc27a4b5d8152 0x2db6145880a96bf 0x1e225cbcceb10bd 0x91c49a4bd78376) (w 0x1d0c3f5831d0382 0x1daa49acc8b0ebe 0x2f86054841d1706 0x208c23c812310e9))))))) (q (q (q (q (q (q (w 0x1c443598be08247 0x93c0104be18152 0x93e2a783670a72 0x301e0548a610ebd) (w 0x1e1c23c80e913c1 0x2ffc5f081770816 0x221431187110d66 0xda444649e18152)) (q (w 0x19c435a8c409813 0x91c4e483130816 0x1d7c3f58935063a 0x189a189c7e31916) (w 0x28b454c46718152 0x1d8a49ac32f063a 0x27242058be1198e 0x167c13f853d126a))) (q (q (w 0x19c433b83d70eea 0x1d7249ac0a9099e 0x3a460f8683063a 0x112c2928479053e) (w 0x2a4194893509ce 0x93c53a43138626 0x20c44f9874e926b 0x2a4442841d0d86)) (q (w 0x7ec28d8acc93e7 0x24d61898329126a 0x169403a827f19bd 0x74408988bd0362) (w 0x280e5018742945b 0x12dc0a08a2d19e2 0x1c4430686b30cb2 0x133c3f387e314ea)))) (q (q (q (w 0x133c4f94a2d8152 0x27cc20e8aa093e7 0x1cba4f9c4cf1366 0xff41b481b11696) (w 0x205c25b8a750282 0x133c388841d0d66 0xc643d34a998152 0xfdc198852b0502)) (q (w 0x141c1078a43091a 0x1e6c40788070f7e 0x133c64183531532 0x183434088850d86) (w 0x290e05487130daa 0x28840d883691695 0x12dc40b814114ea 0x2d2e05484cf083a))) (q (q (w 0x2041428281124d 0x235c606c2db010e 0x1efc123820f149e 0x2d2c4018809100e) (w 0x183435986691486 0x11f41948c830e22 0x28b44f981d10226 0xc4c49a81230816)) (q (w 0xc4e0548823099e 0x2a43af81c714c1 0x22143618cf2926b 0x102c5f04a2d8152) (w 0x27b449a8a2d1392 0x53465f4a2d926a 0x2a438886b302ee 0x102c4e48aa082ef))))) (q (q (q (q (w 0x1d8a0bbcbe102ee 0x28b40bb8a43838e 0x5de18984cf126a 0x24d60548c630fd9) (w 0x6c41b4808d0f29 0x7343a181131516 0x50449a81b313ba 0x29d438886b3096e)) (q (w 0x2a427284cf0fce 0x44c54c847c93bb 0x208c4ee89f303a2 0x48c20581770626) (w 0x34d2091c31313fa 0x2a45ff877b19ae 0x5dc61f89e082ef 0x1492189c4cf02ef))) (q (q (w 0x193c47284e71912 0x1dfc0e3831d17d6 0xc4c3f187631012 0x27f2189c1230152) (w 0x48c267831302ee 0x93c5f88a7482ef 0x21d406585c0849f 0x212a327c4790627)) (q (w 0x11e432780e909ee 0x188c42f8b470816 0x133c38888850d66 0x193a27bc0a90246) (w 0x2d1c20584790232 0x277c09184cf19d6 0x111227bc0a909ee 0xcc418d83190f4e)))) (q (q (q (w 0x1a2412786f7100e 0x1a0437e848d07ee 0x133c306862710be 0x1e6c40187d30b52) (w 0x201453a837b101e 0x1f8c524824f8152 0x48e0bb812309ee 0x48e09184f713f9)) (q (w 0x5de06d810d026d 0x2a441a883291341 0x2ab4563851d07ae 0xf5c54884e689ef) (w 0xd1459447a7955a 0x277e3d381229343 0x29d4100851f0799 0x306405a43cd8652))) (q (q (w 0x22b409e8187122e 0x22b6089803b0652 0x15bc679894b03a2 0x139426788850d86) (w 0x48c41183cd0152 0x2cd449c49e193be 0x93c4f649f38ade 0x139426789f30fc6)) (q (w 0x93e09189df13c2 0x26724f0c1251595 0x160455649ed8b02 0x28b6272856e93e7) (w 0x29d40cc88230799 0x1c2c01d8662879b 0x33ac298822f137a 0x16242fd85bb0ca6)))))) (q (q (q (q (q (w 0x2ab427b83670a76 0x274a27bc3490366 0x259c0d7837700ca 0x11e423a8a011392) (w 0xcba4dec1b308be 0x32f40d84a998516 0x2004089820f061a 0x5044138ce90f92)) (q (w 0x102c4ee84b707f6 0x208c26781cd137a 0x19a432c88850d6a 0x13dc0d983290c1a) (w 0x93c4ef8a2d079a 0x28b453480a90246 0x12de091824f13be 0x218450688ad1491))) (q (q (w 0x277c51683cd096e 0x48e12781b30246 0xca4127c89911b9 0x7ca1e6c8230c92) (w 0xc0c56e8b51013e 0x93a04fc3d903b2 0x98c44d809f05fa 0x139c36982cb064e)) (q (w 0x27042dc84310896 0x173c2f986490772 0x27e09183cd02da 0x1dfc3bd88b30f0d) (w 0x98c00f891b17e6 0xc5c17e832703b2 0xa7c44c82c307b2 0x16ec21884e70da6)))) (q (q (q (w 0x133c04f8a071522 0xf342e789c10c92 0x30fc05481231342 0xb9a04fc123079a) (w 0x22f41b885bb0862 0x192404f8a750aa6 0x48c2e785f3182a 0x27c2e78632813f)) (q (w 0x25d204fc1230c92 0x332438541238c42 0x17042e185d70bca 0x167c29e85510b72) (w 0x114424084f50dbe 0x33145f083fd0816 0x1204313885f0dfa 0x268426784e707ae))) (q (q (w 0x2a404f88bb08a2 0x139c1eb87a716ba 0x1d0a127c09f08a2 0xc4c42042e797a6) (w 0x2a84173841d0816 0x133c240885f10ae 0x1ac440b42e78152 0xb9a189c7e711f6)) (q (w 0x2e5c26783130652 0x1204267831310ae 0x93c04f80a909ca 0xc4e5598b3e85cf) (w 0xb9c40288571365 0x133c12784e50626 0x71c3b6424f813e 0x217c66283fb05cf))))) (q (q (q (q (w 0xa2c51743138152 0xc4a1dcc76b105a 0x27c1278481099e 0x33a41fd8a028627) (w 0xf36054848110be 0x133c1e6898d10ad 0xc4c272824f013e 0xc9c13184f4849f)) (q (w 0x173c36988dd058a 0xc4e04f824f08a2 0x1afc312866b1145 0x33121e6c2470d8e) (w 0x10760548507156e 0xc4c20e83cd0771 0x1b4c18b84a10902 0x27c12785cf08a2))) (q (q (w 0x2d7c46c4313899e 0x133c24087630386 0x173c22886d3062e 0x27c12784a10e8e) (w 0x133c46c8b6d0152 0x114436983170902 0x1d1c3b181c30b9e 0x27c12783130942)) (q (w 0x308435b41c38152 0x102c1cb8317096a 0x23ec40b874b11a6 0x70c53a88050fce) (w 0x93c24e84a1099e 0x29c20e1c0a9013e 0x70c22884e707ae 0x2acc53a4313813e)))) (q (q (q (w 0x12740e1831309ca 0x1d5a04fc09f049e 0x70e54287390382 0x93e396820f0e45) (w 0x24fa189c0a90ca9 0x6fc4bc43b98816 0x112c2288a06879b 0x209c10787c8883b)) (q (w 0x13de0548712896f 0x30d22f2c29f0b81 0x6fc3c6460d84fe 0x189e0df87768c43) (w 0x27b2319c0a9138d 0x10740bc465591a6 0x1c0220ec09f140e 0x2a40ce466b8152))) (q (q (w 0x68605481a0833b 0x141a232c0a908c9 0x2a40cf45078152 0x68e05481a2833f) (w 0x12d225cc0a90971 0x2a423444b58152 0x11ae054846a88d3 0x12ea233c0a908cd)) (q (w 0x2a41f444bb8152 0x1ac6054890287d3 0x1a0a35bc0a911b1 0x2a442e46838152) (w 0x1c0605487108d8f 0x1c52388c0a91109 0x2a44ff47138152 0x18fe054863e8e2b)))))))) (q (q (q (q (q (q (q (w 0x25ca39cc0a9163d 0x2a45c147638152 0x21760548ae88f4f 0x28fa141c0a90505) (w 0x2a45f6485f8152 0x1b1605486c4910b 0x1d82451c0a912fd 0x2a446b47618152)) (q (w 0x22ce0548c86915b 0x325a45dc0a91199 0x2a45bc48cd8152 0x23660548cc691af) (w 0xb5a47dc0a9176d 0x2a465842d78152 0x246e054894c9207 0x219a49fc0a919b5))) (q (q (w 0x2a468548678152 0x25ce0548c5e929b 0x1022067c0a9019d 0x2a41d044098152) (w 0x25fe0548b648743 0x31da4c6c0a913ed 0x2a436049a18152 0x26ce0548a608d83)) (q (w 0xa324dec0a91589 0x231c58240a98152 0x271e3578468851b 0x1e865fd87a10eed) (w 0x49a171c2e31131 0xfc41bc83bf0016 0x94274412787e6 0x2266032818a89d3)))) (q (q (q (w 0x1a2a4eecabd0975 0xc0a247c48f092a 0x20f40cf4495859e 0x7160a181c5107b) (w 0x277e057806b03b1 0xbca4f6c1251711 0x157a178c5f705e2 0x50c0cf455f917a)) (q (w 0x27fe075861a93ef 0x280e22080c10d09 0x2ca4f2c42f13c9 0xbe411e49df93be) (w 0x287211ec2190aa2 0x8bc2af4a2d8bb2 0xbf423c85f905e2 0xc64197422f8942))) (q (q (w 0x904122861903de 0x9ec13c8207041a 0x261a51fc6810cb2 0xc8c65b85a50472) (w 0x36c0c5818d014a 0x29a6483813694c3 0x29d45304a718076 0x36c538881f16d2)) (q (w 0x28fc13f828b1066 0x5740d88075186e 0x1ec43ee881d016e 0x73c39983290f96) (w 0x7343a981c70ede 0x29860df878b0366 0x29c6048808d0d91 0x18120c2c1850159))))) (q (q (q (q (w 0xa540c18987059e 0x4d40598c13015a 0x2ca542c1851936 0xc5c0c9806b1832) (w 0x61464d8135065e 0x20cc1458c370d02 0x57c3648033150a 0x1ccc5308a710362)) (q (w 0x1d4c0e3876f039e 0x6cc0df878b039a 0x2a166978a7494c3 0x1940af8cb30316) (w 0x4240878a710d92 0x1d4c3b7873314c2 0x7340e381cf0f16 0x1b260d9881f037e))) (q (q (w 0x12e2530c6230e21 0x4cc05a4aad872a 0x62a559c06d0316 0xfa562c06502be) (w 0xc5c1984acb871a 0x29c63648a710186 0x2c2574c2470e29 0x29c60e9806d14e2)) (q (w 0x1ccc20388e51065 0xcd4475827f14e2 0x120457d84cf0662 0x2b6433886770d92) (w 0x1b244de4a71903e 0x3092582c4510902 0x20dc2518753039a 0x114c3028317160a)))) (q (q (q (w 0xe144df44a388a2 0x26fe35984ba8ea7 0x1aae35586b30969 0x13c2582c4130c65) (w 0x104c25d4b1f8d5e 0x2cd606b878c9653 0xeea5a3cc810afd 0x14c0394b4b87a2)) (q (w 0x296a039c3f1015e 0x275c2d2858b0aae 0x2fe252dcb4d0b46 0x233a5a8ca5b0b3a) (w 0x2c325aecc1516e2 0x28ec56c84eb1126 0x9241218b469127 0x2d1e19487c88487))) (q (q (w 0x6c25afc2a705c1 0xdc42f94b65813a 0x10d25b4ca1d06e3 0x504505417982f2) (w 0x10d62628bbf0726 0xd42505c58d15d9 0x1c9c5f44aed8afa 0x2db650e85db1422)) (q (w 0x242c58adb117d 0x1c9c51b800f001a 0x284428f85db16da 0x24c245fca1d145a) (w 0x300428487010dc2 0x2bac2ed8be5130e 0x17e42f9857b0b1a 0x28b647088a10b3e)))))) (q (q (q (q (q (w 0x1b84293886d0acd 0x142427b87010daa 0x2f9460088dd130e 0x15ec2c685810e16) (w 0x28b42ac853d17e2 0xfcc03a889690db 0x196436a852706a6 0x142429e8c3709ee)) (q (w 0x1bec38588dd130e 0x245f38c01129e 0x15645f8800f001a 0x21b42d1827f145a) (w 0xc0c22589c895d7 0xd442ec85f70c16 0xfc452c83a90652 0x17bc5814303812e))) (q (q (w 0x22dc44b893e8bdf 0x1d438887130c46 0x21cc1d488b500c2 0x17dc2ec83510ca6) (w 0x994149827f0bde 0xc0c2d1825b129e 0x15644368aeb1996 0x7cc5f88a2d0aae)) (q (w 0xf443db41f395d6 0x181c2ec83510652 0x2c2ab8bf10c06 0x176438c83508607) (w 0x305c03a86030c0e 0x155c5f88713116e 0xa4c0f9830304fe 0x96c665894f145a)))) (q (q (q (w 0x7ce43685a315d6 0xd4412dc3d11409 0x2fc430186070bb2 0x332c0f98a2d0aae) (w 0x1ac20f9c86d15d6 0x35c0e1812700ea 0xddc488862c824f 0x6bc03986710cee)) (q (w 0x296c42080e9024e 0x18145ae8a750896 0x17dc17b82cb03fa 0x162c1a8859d0bb6) (w 0x2ec42c08bf10aae 0x312c51681f318f2 0xb2c20d8b511626 0x155c0f985db0bee))) (q (q (w 0x1ce45f8bf1145a 0x233a093c1c90811 0x10742f986010aae 0x19fc361850706d6) (w 0x180418b84cf0662 0x1d0c3af81c11606 0x17dc2ab82fd04be 0x2fa42c687e70be6)) (q (w 0x1c920e1caf119ee 0x22b2093c58f024e 0xf2453c82850412 0x1b8412389310ada) (w 0x7ce2d882a30e02 0x2fa40e185d9024d 0x181a093caf119ee 0x16344a78b3d04ba))))) (q (q (q (q (w 0x22fc03981268607 0x13dc37981f2824f 0x1fac3f785090f26 0x17e42ab83510606) (w 0x1654093874305fa 0x2fa412887e90fce 0x17642e18af119ee 0x1cc45f81c30b9e)) (q (w 0x118c23d87e0824f 0x149c341835301d2 0x13dc36a85f30a7a 0x16c42da85c30816) (w 0x13dc37987e9054e 0x1cc45f81270f76 0x7ce4c28c688387 0x1f9c4678557198a))) (q (q (w 0x70c3f7425180e6 0x31e434b41c380e6 0xdae47885b90b76 0x70a093c1270b9e) (w 0x1fa409387ef0a12 0x942093c8bf00e6 0x17c4ab8b4b09c2 0x1fac4a785810ae2)) (q (w 0x2bb202fc073024e 0x2fa20e1c7e707a2 0x70c303825d18f6 0x15c402f85db0bb2) (w 0x49c3f58581129e 0x6e441f405f80e6 0x70e1ab8526824f 0x11aa0dcc1b91389)))) (q (q (q (w 0x118c1f442518d5e 0x1c0223dc69d0346 0x79c2b645ef9186 0xf9c235462d83c6) (w 0x1c4a1f3c4bb0346 0x4544574719935e 0xb3c1824037806e 0x9409b47b78be2)) (q (w 0x1f9e06d818a8fc3 0x2bea41fcaab18d1 0xb2c588486d8902 0x7e40fe8298915f) (w 0x17cc24a85f8917f 0x230e3718712892b 0x2ee2478cae10c91 0x24fe1f883f3074a))) (q (q (w 0x1b6a2c9c1fd0b25 0x9fc63446db844e 0x14d45b083f2930b 0x26be36a84f68a6b) (w 0x12ea38cc3970e31 0xf441f64a2d872e 0x10fc023868494b3 0x23343d38a19017a)) (q (w 0x188c0cf80150d6a 0xe040a1863f0e22 0x1214345468595f6 0x271c38844838906) (w 0x2cc250cc359138f 0xe161f883f3070a 0x296e28682110a59 0x1322555c509104d))))))) (q (q (q (q (q (q (w 0x1c820b5c4c502d6 0xbe46614aeb836a 0x4943654aed85ea 0x104c3554af1823e) (w 0x230c2b646ab89e2 0x2c0e0ab880a9187 0x17a588c2a70e29 0x55c4ee4b13967e)) (q (w 0x75419549dd9092 0x169405780b11762 0x2bc13f88ac815f 0x2772057c7cb041e) (w 0x1acc43c89dd8946 0xca43c58701186e 0x14c4068351015e 0x1b2440f89fb0752))) (q (q (w 0xd841b783f10726 0x2be1f9836d1052 0x15ec59ec9850b45 0xd425a8c2470ad6) (w 0x33e456a880d13ba 0x1b8443c8b51105e 0x1e2c3808c370d66 0xe4c364881f0652)) (q (w 0x27761f9836107e2 0x1b54295853d03e5 0x27743e5820f09ee 0xdb441483530d92) (w 0xa7405741f387e6 0x20da057c1f3164a 0xf4c5ea83511322 0x29d430286070b86)))) (q (q (q (w 0xb5c428831711d6 0x2bc419881f09ee 0x20a436483f106c2 0x20ca057c3f306da) (w 0xa7636481f398d6 0xa14340885118e5 0x30dc27b827f0502 0x1b243d8881d18d2)) (q (w 0x2b6c62b429d853a 0x2b7a295c81f146e 0x128c295854d14e2 0x33f2295c29d106e) (w 0x150a475cb3f0606 0x22b4267827f16fa 0x23ac417824715f6 0x128c2958829041e))) (q (q (w 0x1f2c364881f0902 0x128e14e88370652 0x22b452786691819 0x1f744178247186e) (w 0x20a418a820f103a 0x128c02f83290f96 0x128c573829d106e 0x15ca14ec29d106e)) (q (w 0x7ca12ec60704ba 0x31a20f9c6c9053a 0x203214ec28b0d92 0x7cc3c581571286) (w 0xaac68688908947 0x1c5443c80f70632 0x91c61b898d11ae 0x2c4c409452b82ae))))) (q (q (q (q (w 0x1ffc295882f10ee 0x207c3d887dd015e 0x20cc19582d907be 0x1b240f9878b053a) (w 0x14ae5308890815f 0x1e2c36480af00ea 0x27ec67c40af83e6 0x30b45ce8b9a8a87)) (q (w 0x1ac413e819f0036 0x19c433b8247112e 0x1f2e61b88790cb2 0x261c3b784db12d5) (w 0x9fc14a829310be 0x15ac2bd85a31512 0x1d41f883f30726 0x91c38086e10f96))) (q (q (w 0x2bc4068543105e 0x207c3d8881d0fba 0x20cc0f9878b0d92 0x1e43e540af853a) (w 0xc4418c86168a87 0x249c341819b187a 0x20ba0cdcc370c4a 0x1ec440e87dd0a86)) (q (w 0x1ccc0f9878b0d92 0x16fc3b74543815e 0x20340a081430762 0x1e2c3648891033e) (w 0x1e433b863503e6 0x1e2a2dfc1f30f16 0x67a3ffc1f300f2 0x128c3ff880d94c2)))) (q (q (q (w 0x150c0f9878b0d92 0x204a251c0af0e66 0x16043038a750afa 0x714199876f062e) (w 0x1e2c364881f0512 0x16fc251807503e6 0x20cc05787330a86 0x116c42640af853a)) (q (w 0x20cc36481c5986e 0x20bc04487ca88b7 0xa7405787ef08b6 0x1b243d8881d0fba) (w 0xcca057c1f30f16 0x3bc4c641f3907a 0x116e0eb8bcc853b 0x3022251cc671699))) (q (q (w 0x4544554543868a 0x5ee0bd81848b7f 0x17d42ec89a30bf1 0x1b2604483e8830b) (w 0x1cce133857d0535 0x1ab457d8a7308cd 0xf5432f476f89ee 0x2b6457081288cbf)) (q (w 0x5260a488088f17 0x10ea3d8c1cd1769 0x238c36447cb889a 0x145c0cf47dd9342) (w 0x174c617451782ae 0x1ab427b45d385ee 0x87c017887e8fdf 0x10c408f847e805f)))))) (q (q (q (q (q (w 0x1374587421f86da 0x207e26e8a6c8fff 0x106e1a385d90835 0x2efa414c4870a0d) (w 0x2782417c3470842 0x2d9a419c35115b2 0x147413048378126 0x20f668088e684c3)) (q (w 0x44243fcce3187d 0x173c2dc4111822a 0x8f614a823c9157 0x106a471c1d31589) (w 0xf5c382441b869e 0x1aa647486a88e0b 0x26721a7c34f105d 0x145436d482f97e2))) (q (q (w 0x20f6002883c8db7 0x181a473c1bb11f5 0xcec50148e98b16 0x23ee0eb8ab291d7) (w 0x2a12156c33b0559 0x78c121498783ae 0x26460e389b28487 0x150a067c5e1019d)) (q (w 0xbdc62e43498692 0x8be08c822e8a87 0x7ca000c1570001 0x2ef20f9c0790512) (w 0x1c324cec60507ae 0x237a386cac706e6 0x237a4d0c4fd034e 0x311438549a380ea)))) (q (q (q (w 0x168c57a859e93bb 0x64a501c88f0b06 0x5b60b9816d009e 0x1dea14dc0ad0535) (w 0x55c5164a719a12 0x29ce02a8172945b 0x312450f826b0e15 0x63c61f470b91ba)) (q (w 0x13543424a858366 0x15be501856e8d0b 0x280e624826b143d 0x5da544c10d196d) (w 0x215c0bb4ab383ae 0x1e2404487ec82ef 0x2b9e08680d4958b 0x63257ac5d71751))) (q (q (w 0xd64232416d82da 0x2d76144872896a3 0x216626588590999 0x15e25b6c075149d) (w 0x194a130c57104c2 0xd4c3554b718652 0x1aae1f883f30726 0x2de63e280ff0f09)) (q (w 0x2dea553caa70aed 0x2adc2834b7b88a2 0x1f14079874c956f 0x11a25c1cb5108ce) (w 0x160c63d4b898a0a 0xcc0ea8136972f 0x29d44748350976b 0x121c5ec807091d3))))) (q (q (q (q (w 0x14bc1784bb78902 0x46417e847d08f2 0x14be1f084b485e3 0xb3609e82cd026d) (w 0x1d7a4e0c5cf1381 0x188c23d4bb9863a 0x122e24589d088f7 0x1efa5e6c24711ad)) (q (w 0x270467d4bd582ae 0x1cc40de884c97b3 0x6d43b641bd9326 0x1a6c38941b58f12) (w 0x1c4423d89be97c3 0x11ee04483970e02 0x1b12132c2650535 0x1e9c18e840b0bca))) (q (q (w 0x53638886b5029a 0x21bc1f980590e35 0x179618e8a5c8537 0x297a38dc1cf0e69) (w 0x74c39a47a7800e 0x20452749bf8ee2 0x3e46074a5d848a 0x9762c4825c94bf)) (q (w 0xd425f3c2051159 0xb2c67d40c5818a 0x312432489c1182a 0x108c24d84788c93) (w 0x284c2608aa897db 0x2e8c42a44c186ce 0x1b3242ac4231192 0x21bc04f46cd89c6)))) (q (q (q (w 0x162c30384dd07a2 0x232454183509193 0x71c39b48c991a6 0x280c1938c488e6f) (w 0x2f043e3432782de 0x2fce123887c9783 0x1d4e435875306a1 0x264a435c69d07d1)) (q (w 0x280c3244bf98b4a 0x173c4788c708c93 0x302611d8c6c97f7 0x30365d18a1306a1) (w 0x303e048810f0361 0x19407282d1031d 0x55c25d42d18016 0x4da60ac4131823))) (q (q (w 0x231c4ee4c198892 0x20745e387f4918f 0x1fd628c85131006 0x1e2240ec48708c9) (w 0x248a03cc73100f2 0x264c6344923804a 0x31145ba8ae093bb 0xb2663c82c9058a)) (q (w 0x28124cec5cf1339 0x173c12d860107a6 0x1c16482b711e2 0xe9c4db425b920a) (w 0x45412d82f2856f 0x86c017425b85fa 0x6e2017c25b042e 0xca45cd8789185a))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c40c87ad173a 0x188c340828b0ea2 0x4c3888c3718d2 0x2e7462989c484b7) (w 0xbc12d80708593 0x1eb4164878884b7 0xb263a887db1032 0x16342f884f50c15)) (q (w 0xb242db800900e6 0xc5c13f82850502 0xbec6128c691102 0xbc038801305ee) (w 0x30dc34087110c46 0x157437f42c987be 0x9414b891905e6 0x2d9c41b873313ce))) (q (q (w 0xd4406283650aae 0x1ecc0178bf1000e 0x156400440c59436 0xb240b585f50646) (w 0x233c2ec8ccb0892 0x2fc4003841b00e6 0xd1c1ef802f1a42 0x224a062c329018a)) (q (w 0x2dbc254834b1626 0x3145f883df00e6 0x2d5a062ca1b005e 0x269c1d283d3143e) (w 0x267c5028ad9093a 0x2fc406289ed024a 0xa5e4ee80c5800e 0xa5c43d80c504b5)))) (q (q (q (w 0x3140178d20818b 0x223454f83ee805f 0x664019809306de 0x329a062c1b30652) (w 0xd94253425b85ea 0xdc57b803101c6 0x96c64c8009042e 0x3141948c3f0332)) (q (w 0x6cc5b880930066 0x3062018c115005e 0x4944cf40c5889e 0xc60188d20842f) (w 0xea4033884300c1 0x2b4a030c08f10e6 0x158a14bc5330472 0x23b211dc38f0476))) (q (q (w 0x6c2164cc0502ce 0x237a17bc15f011a 0x11cc43a436f812a 0x2f3c0d4438f92a2) (w 0x13f45968914874b 0x237c03843ef9372 0xa6c5098b3089eb 0x156604f836d07da)) (q (w 0xd1c24c8423140d 0x12660e982f6868f 0x1ea22b1cc410ed5 0x16de0f181e71666) (w 0x27c22f8cb9d18a5 0xfdc2478afb09a2 0x1bfe1428c688beb 0x54431f80bd0975))))) (q (q (q (q (w 0x3092399c7110d6a 0xc5c27747b3862e 0x105407b83e69087 0x105626789bc87cf) (w 0x2192247c9ff091d 0x9541c0848d0582 0x214419888670bce 0xe06338867709ee)) (q (w 0x1a0a11ac23516b1 0x219631f8c250612 0xd14482c58b105d 0x68e0ab81a2933f) (w 0xa6a4d3c57b105d 0x1bdc58b49c586da 0x27c62268a3c93cf 0x1c024ffc57b12dd))) (q (q (w 0x1ec43a84a078d66 0x2a7e2828a188f63 0x32e43aa854d0f61 0x1d343d8c5390a7a) (w 0x19c454f86fd162f 0x2cb628184b8953f 0x2d6646b832d1159 0x2dc626884d30f31)) (q (w 0xfa41cb8a5b0729 0x140c3cc86451252 0x1ad436b83f907ee 0x103420987110e26) (w 0x1cec388869d06b2 0x2ba494c7490e82 0xfe428188750822 0x24419481b10282)))) (q (q (q (w 0x1d2439d80070242 0x24f252dc40b0366 0xca444e873f01d2 0x19a429083df0816) (w 0x1d1452d8ceb186e 0x33ac38886b51252 0x2d3455b492986ee 0xe5c257827f0e9e)) (q (w 0x8441ad83e904f6 0x1b0c32c8929010e 0x14143888c370d3a 0xb4616888e286b7) (w 0x33ac04681b313a5 0x24a639b837700ca 0x2b405882351595 0x234032892908ea))) (q (q (w 0xd6c3a6840b000a 0x33ac0d983770e6e 0xe5c4db874e846b 0x1c4434e83e90726) (w 0x5740d880751253 0x11fc1a983730e7a 0x33ac39b823504da 0xd6c3a6840b0366)) (q (w 0x4ae0958498846b 0x1d2439d8cd11251 0x296e10282de9253 0x24a41a984630f62) (w 0x19a41ad874d07be 0x1cfc33886fd186e 0x1cdc11a812b0e8a 0x235a11ac37719d6)))))) (q (q (q (q (q (w 0x9140ad8a3f065a 0x2dc4297435b8102 0x119400e83550c1e 0x1abc35a850508ce) (w 0xd6e61b871106b6 0x1d445a685a70e9d 0x30dc51f827f0516 0x118e3a487410e76)) (q (w 0x118a297c99d015d 0xd6c4b381b100ea 0x1d0439d873d016e 0x118e67581b30e92) (w 0xb40158a9f0e89 0x2440d880e904da 0xf7c194873f08c6 0x1a0a231cceb0366))) (q (q (w 0x27c05785a7854e 0x19409580e9031e 0xca439f84630932 0xf7c25681b319d6) (w 0x181c2c0837488c7 0x133c25d83970e9e 0x50438886330d6a 0x25bc3a7437588c6)) (q (w 0xa542d1857b0b02 0x1c4c37183fb0ea2 0xdd4192832317c6 0x33ac39b8329046a) (w 0x564319423586ee 0x1b44e9437586b6 0xd84445446387e6 0x2dac39e47b186a2)))) (q (q (q (w 0x21ec4e9806504da 0x222a494c0951116 0x21a4057496786a6 0x14143aa86ab10d3) (w 0x15cc2bd8bc90a06 0x347c5f9823f0e9e 0x83c67580950516 0x253c1df46ab8e7e)) (q (w 0x12b460983f1049a 0x3a45c4499d88c6 0xd4c39e815d0362 0x33ac04a888b0e1e) (w 0x1d44355874d0366 0x24a43a2812b133a 0x1bac61b8659012a 0x1d0c38886af0ce2))) (q (q (w 0x33ac39b8329046a 0x24fa11ac1b306ee 0x1d342708ce313e2 0x1d3c2ca828b17e6) (w 0x1c0a355c74b1286 0xe1c39e835109b6 0x1d442cf888b1246 0x1b8c2b5857b0d56)) (q (w 0xe4c61b87130cb2 0x1d3c1f88463048e 0x1d2c04a89430362 0x4ac11a874702c2) (w 0x33ac39b83290e7e 0x2c5a231c1b306ee 0x2e14235835306b2 0x338c07487430816))))) (q (q (q (q (w 0x19c438886fd0d5e 0x2472355cceb02c2 0x2b920eec2a703ba 0xcb40ee80af09c2) (w 0x24439e80b7147e 0x19a431281b100ea 0x1d0439d8c370d56 0xca439f81610e92)) (q (w 0x8d43a381b319d6 0x1cdc19487450256 0x4ae231837719d6 0x6c421780910e79) (w 0x118e3a5826d12b6 0x118c270834f05a1 0x8d43a381610256 0x6cc1bb8ceb0e6e))) (q (q (w 0x118e46280ae8257 0x3ce3a880f30f91 0x2ba355c5ff0b45 0xe1c1a645c18b82) (w 0x14d42d245618ac2 0x12d620984b48a6b 0x12fe3bf8bff097d 0x2ba187c927061d)) (q (w 0x2240d14703914e 0x1cde04f8a1e8347 0x2ba39dcad916e5 0x6d461d473d8f4e) (w 0xf8c25c47419112 0x1d16044880c87c7 0x56e1fc815b13b1 0x63a3a4c1cf0021)))) (q (q (q (w 0xe6425d406980d2 0x5441f3439982aa 0xb96172878c87cf 0x2ba216c42d015d) (w 0x175c05742af855e 0x16ee2dd80ae8baf 0x2ba2dcc5b9015d 0x16a42ef45bd8b7a)) (q (w 0x10ee2d4843a8bbf 0x2ba2e7c5cf015d 0x108c05745d58baa 0x109e21380ae8847) (w 0x10e2215c42b015d 0x10cc05744398b52 0x10c621880ae8867 0xad215cc5a90571))) (q (q (w 0x174405742b58b52 0xac615880ae8ba3 0x2ba3a5ca1f015d 0x28405747a79522) (w 0x20364cd80ae8143 0x2ba453c5a91501 0x16a456148399072 0x24a658080ae918b)) (q (w 0x2ba4a1cb07015d 0x16a453d499b966e 0x27662d48a6c933b 0x24224f8cba3015d) (w 0x2b9405749098b52 0x23b647680ae943f 0x2512368c6d1015d 0x237405749458b52))))))) (q (q (q (q (q (q (w 0x262e2d4898a91bb 0x2ba536cbbd015d 0x21d40574a7b97ea 0x2a0657e80ae90eb) (w 0x2ba548cc05015d 0x316c0574a9f9892 0x5be0b780ae956f 0x2ba50bca17015d)) (q (w 0x1ef40574ac39866 0x25962d489648f7b 0x2ba4b1c5a912c5 0x1504057455d8aba) (w 0x1fe63fc80ae8a83 0x204a292c525015d 0x16a438248138b52 0x207e2d4881e8e0b))) (q (q (w 0x105a274c5a909d1 0x16a43d544178b52 0xf3e1e780ae8f57 0x2ba04fc09f015d) (w 0x874057464f8c9e 0x2b2e64280ae843b 0x2ba572ccaf015d 0x29440574895912a)) (q (w 0x208e41180ae94a3 0x2ba279c5a909e5 0x16a40bc4afd99ba 0x1d6e3ad80ae82f3) (w 0x2ba455c8ab015d 0xa3405748e191c2 0x23c647880ae851b 0x2ba580c5a9161d)))) (q (q (q (w 0x16a43ff45d38ba6 0x2c1e2d48b568fff 0x1f2a46ac8d5015d 0x87c05747cb8b52) (w 0x2c3e59c80ae843f 0x2ba42cc5a910b1 0x33ec0574a039406 0x2cde5ec80ae962f)) (q (w 0x2ba57acaf5015d 0x2704057470b8e16 0x2ce65db80ae9383 0x2ba0a6c14d015d) (w 0x232405745598ab2 0x1b3636680ae9193 0x2ba5abcbfb015d 0x303405742c98592))) (q (q (w 0x16a62d487f496eb 0x2ba1c7c38f015d 0x215405746498c92 0x21564dd80ae8feb) (w 0x2ba4ddcbed015d 0xc9c057436b86d6 0xd1e1a380ae864f 0x2ba5bbcb77015d)) (q (w 0x75c47c40af8e6e 0xbc617888a48e6f 0x229617e822f0942 0x181c302858b0e11) (w 0x14245c047098402 0x1fa43f588f98e26 0x1c645fb85689703 0x203a5c2c7130dc6))))) (q (q (q (q (w 0x1c643dd4b89890e 0xb042f74ba38f8e 0x30dc31282a315ae 0x30c0b9818e976f) (w 0x150e0fc85428187 0x97a58dc4031635 0x73411a425f8b22 0x2ef62d387c8846b)) (q (w 0x1b1a5e3c2a715d1 0x1d725e4c5bd0b86 0x71c61249919322 0x2f8e1a28d0497b3) (w 0x2fb64e684491189 0x2ca2513c7ef144d 0x183c0aa819f008e 0x3f457d837d16e2))) (q (q (w 0x1ad43118a2701ee 0x4cc0564bf58e22 0x1bf42f587cc8267 0x31a25fbc6710902) (w 0x3094345831b148e 0xe0c36385c50b8e 0x2bec1e58bf7148f 0x1e3c3e087cd037e)) (q (w 0x2fde3bb84810f72 0x1cfa4c4c3fb1311 0x36c3c84bfb839a 0x23d217bc2f708b6) (w 0x29d401d82f713ea 0x60422d42f78f86 0x29d417b8c0f021e 0x2440bd41818f86)))) (q (q (q (w 0x19447a417b981e 0x225a17bc1b1015a 0x2cfc3e3890704fe 0xbdc03a8b8b0f92) (w 0x30dc32c817b171e 0x29d401d84e50302 0x1c8c313817b8f86 0x2fec0e3875d039e)) (q (w 0x8c43db41818366 0x23d45da81350c0a 0x1945c7817d0306 0x5f605980ad05ee) (w 0x2e8411882390b35 0x1e4464e8ca9196e 0x2443dd88f5171e 0x5f60be8095011a))) (q (q (w 0x2e3c64e8ca91741 0x60e0be80330072 0x6060c081b30c4e 0x2fec0c081c70eb9) (w 0x6040e787228303 0xbde16583048303 0x166e2d282310929 0x9fc1498cb518d1)) (q (w 0x29dc2c685a309c2 0x71c3b846278b1a 0x214435185e68f6f 0x1d445d46a389ee) (w 0x180c2e186a291eb 0x2ecc63e871b0b1a 0x31f465a46a38b1a 0x29de2ab8afe93eb)))))) (q (q (q (q (q (w 0x7fc53b8a751415 0x27240384aff8b1a 0x170c2f7840b0826 0x282c2728ae10c06) (w 0x7fc0e6812b054e 0x2834329858d14da 0x189c4fa8ccb15fe 0x2fcc41546278d46)) (q (w 0x189c2c68b3c8d47 0x179c42983308c4f 0x1efc295877690a7 0x12040748a2693eb) (w 0x2a243318cb700e2 0xec0d98c4b16ee 0xabc2de4a0d8646 0x17ec1e6840b0826))) (q (q (w 0x29242678a0d0b02 0xec0bb807109c2 0x6cc329819914ea 0x1692157c4e519d6) (w 0x6241f88561014e 0x2dbc166890b0192 0x17fc1df800f11e6 0x138400585810b1a)) (q (w 0x156c272803b01b6 0x312c00740c994ea 0x167c2be82931242 0x156c06489810b46) (w 0x194c0cc8a750366 0x3261578ceb01b6 0x3a157c2931a35 0xec06482af0ab6)))) (q (q (q (w 0x194c0cc8ceb14ea 0x33d2064cc3f0366 0x4b416f8367041e 0xe4461b802d0cd2) (w 0xb662580e90b3a 0x1a2437b85cb0bd1 0x1bf41fb8413081a 0x2dbc3388cd712f2)) (q (w 0x1de43c08bcb0576 0x1204329837b0efe 0x33ac24f80711562 0x2cd427084cf120e) (w 0xd44675803b055e 0x30fc32984e309ca 0x28a1c8c1bf0366 0x61c03289950fc2))) (q (q (w 0x6020c3c0b50166 0x29f41668663005a 0xec1c881871796 0x3240d9865319d6) (w 0x138c27281bf06a2 0x246a016c199187e 0x19a461b40c9890e 0xe461948180830f)) (q (w 0x2b44e9838d08e9 0x77619681dc871b 0xb821dfc1cd0255 0x71c3b442e1841a) (w 0x48e0918c0a879b 0x118c1e780cb1521 0x26041a8440d91da 0x138e54e8581101a))))) (q (q (q (q (w 0x2a042e78ab11151 0x26144eb45618b02 0x272c20786b88bf7 0x1ee43e087c51706) (w 0xfec1fc87c911fe 0x26440ba848107be 0x2b640388ae10796 0x259c3bb45ff8f86)) (q (w 0x1d4c3df88e709e2 0x101c391897b0cc7 0x1c426782290f92 0x1f0c570873f15b2) (w 0x13dc35685ff0f76 0x8a60c0848115f6 0x1cfc56c866300e1 0x17fc3dd87c315c2))) (q (q (w 0x120457d84f70d5a 0x12b444946638302 0x111c42e47538f86 0x104c4f3440f881e) (w 0x2f0420786b90d12 0x100c20387230cc6 0x26440ba87b90f82 0x12040c08afb0796)) (q (w 0x1c42f084f70de6 0x198e11487c315b2 0x103c35c83830385 0x1f2459f87531782) (w 0x1eec11487c50cc6 0x1f0456c80710bfe 0x26440ba87c30f72 0x12040c08afb0796)))) (q (q (q (w 0x70e27b86d50d5a 0x1c2114c4130e71 0x14843dd82291342 0x162c51b89d8881f) (w 0x191c20783fb0f92 0x133c3dc87c116e2 0x120457d84f70d5a 0x2df440f440f8302)) (q (w 0x1f2457d84cf0bff 0x198e240818107f6 0x10f41a88a8317d9 0x1f041ef86630d72) (w 0x5d43df87c30f72 0x2bec1e584cf1322 0x12040c083fb0f92 0x1f045238866887b))) (q (q (w 0x1f3426987b90f1e 0x6042408afb0386 0xe0c35c47538f7e 0x1ee43e0892d10ce) (w 0x13dc428899102ea 0x6042408afb0796 0x70c3a984ad0f9a 0x1b1416085cc8387)) (q (w 0x173615481590b66 0x40c307807d1121 0x1e6437b862b0b9a 0x134400e837d0d12) (w 0x2bec513841309e2 0x188c27b86f30d5a 0x198c3dd45cd8e22 0x4bc2e687bf0ffe)))))))) (q (q (q (q (q (q (q (w 0x1c45a284a90bc2 0x1ee43c787c10902 0xf0c1a583450302 0x26843dd44a98386) (w 0x1a642568bc1087a 0x1ae422384410b5e 0xf0c0ba87b90f82 0x12a425681c31322)) (q (w 0x1bcc0c0848115f6 0x17fc3e4443d89ee 0x2644272843d0806 0x60c5fb443d8386) (w 0x2f8c4c884e503ae 0x27643e441838386 0x13940c18723080e 0x2d3a0c1c1c31322))) (q (q (w 0x101426886f3095e 0x2f0457d84f71186 0x1f1c0c087b90f82 0x10144d08b86880b) (w 0x2e5c3e4440597fa 0x2bbc4b58ba1080e 0xf0c20284e50b0e 0xa544c444058bc2)) (q (w 0x162c30383231742 0x13941fd87c91416 0x2e82203c1c31322 0x162c3038c610646) (w 0x230a220c4e51416 0x1f1c5fe840f1782 0x103e0e18393074e 0x161c3e38bfd11f1)))) (q (q (q (w 0x21bc1ee87c50af6 0x11043e48403081e 0x1c8c03684070f76 0x1efc0c18481080a) (w 0x264427284a9087a 0xb1415a41838386 0xad637984f68387 0x101661b8681065d)) (q (w 0x101e19888b11051 0x1f0a207c28b10f9 0x30ec15381990652 0xc5c46941999146) (w 0x146c5f38532887b 0x11065f8881b0516 0x13840f78ccd1009 0x1d9c10482110c16))) (q (q (w 0x22b418b83190636 0x300445188d915d2 0x115c40b82470882 0x1e7c28e85110a3e) (w 0xa2c46a829f0faa 0x206c0ff820103f6 0x49420b41fb97e2 0xa2c21e81988403)) (q (w 0x115c40b8bf11036 0x6660fd81ff0a3a 0x7ee329808f1a55 0x1c7c0ffc1cf0811) (w 0x11ac1a98d008413 0x1df420584f70d5a 0x44608880e90412 0x33408889230251))))) (q (q (q (q (w 0x11cc68082088223 0x44423789ed0d4a 0x2cbc3584111819a 0x6fc088812981d2) (w 0x1740c541118222 0x944388405380a6 0x105e0eb889884a3 0x1c4205835304a1)) (q (w 0x11064c98332887b 0x10f623980e90879 0x248c09641118222 0xfca254c111019a) (w 0x24f2257c4a908e6 0x3a43c28c370cd2 0x11bc14d81110eee 0x30fa088c4a908e6))) (q (q (w 0x2f42029c1b300a6 0x1af428484f7054e 0x11cc094429b8df6 0x7ea088c4a90222) (w 0x44406684af004a 0x4466358788804b 0x1e442dd89510535 0x11cc23580708253)) (q (w 0x11ce20580e906a6 0x11ca254c247149d 0x10f41f944738d5e 0x27a012c025035e) (w 0xd2c26f81af8876 0xd460cc8350887b 0x233a257c19910ad 0x66444645118332)))) (q (q (q (w 0x14760cc89e28a37 0x32007c199001d 0x664004400d8332 0x147e0cc8a668013) (w 0x29922e6c19915b1 0x66459f45ff8332 0x198e0cc89288c17 0x136a37bc1991285)) (q (w 0x66457044db8332 0x1d9e0cc88708ea7 0x2a2a3bec19912b5 0x66453a479f8332) (w 0x1f560cc895e8f87 0x2eea3f0c199177d 0x6641a148058332 0x20360cc8b308687))) (q (q (w 0x2a4240bc1991081 0x66455b481b8332 0x215e0cc8b1c9083 0x34a236fc1990dbd) (w 0x66420c48718332 0x22360cc88948833 0x2bf221ac1990869 0x6644c348958332)) (q (w 0x224e0cc88929133 0xe12454c19911e1 0x66451143858332 0x233e0cc893e9163) (w 0x2f3a469c1991625 0x6640c248d58332 0x1e2e0cc878a830b 0x2c5a419c1991065)))))) (q (q (q (q (q (w 0x66459b48d98332 0x1c2e0cc870a91cf 0x2dea474c19911d1 0x6642b748ed8332) (w 0x15660cc85588adf 0xb22478c19916ad 0x6645ba42c98332 0xe960cc83a491e7)) (q (w 0x1cea3d8c1990f61 0x664696473b8332 0x5de0cc8176920f 0x138a206c1990819) (w 0x6642b044e38332 0x183c18f83208333 0xa9c0a581471146 0x51e103820d178e))) (q (q (w 0x10fc06086a7083d 0x2141ac8a1904a2 0x306358863f0086 0x11a20a5c4dd11e1) (w 0x12e41ca83e10202 0x1abc28183f90c66 0x136a18fc7110d6a 0xea41a143218cca)) (q (w 0x11b427543438766 0x1f4407f8972872b 0xce412388c28753 0x17344e243e1867a) (w 0xcec19e895c883f 0x11a656a88f2887f 0x30422b0cbe10d91 0x10fa332c33b0672)))) (q (q (q (w 0xcdc2b042b5856a 0x189c22b43398672 0x1f642c083e10fb2 0x2cec4ce443f87c2) (w 0x15864e285810c16 0xcdc10789af0a59 0x26c219ec7d7067a 0xfec3ed452d8b9e)) (q (w 0xb6443446a7887e 0xad61f087d9056a 0xcde19d83371039 0x1f4419e870d09f9) (w 0x1fbc15a87df066e 0x1a9c3e7843f05b2 0xea44d0833c856b 0x1f3c15a87790fde))) (q (q (w 0x199215ac2d90d4e 0xf4c1a84337940e 0xad419487b88677 0x1f6459187ce867b) (w 0xcf43bc83e10672 0x253c4588b4c8673 0x29ea19ec9ef02de 0x275c39388d90462)) (q (w 0x17321d4c54d0ba6 0xf862e78649159e 0x1ee419483370ef1 0xad619c87d3056a) (w 0x67a19bc46d1681 0xf820aac07f02aa 0x15ec38c4339813e 0x7c131829887c3))))) (q (q (q (q (w 0x149c1dc85b4803f 0x10fe427819e8773 0x17ac2f485c70db5 0x28041a4851c88db) (w 0x174e217877c8a3b 0x1f52332c42106a1 0x2bea353c3510842 0x23ac233470d892e)) (q (w 0x1ee64f8875a8ef3 0x283a3e7c2b51635 0x134e15a84d309a2 0x29e23e8c11f13c9) (w 0x95e12b828b050a 0x1bfc14082bd0c39 0xa0c2fa8683184a 0x1c823e9c2b5039a))) (q (q (w 0x72448841c18382 0x215434c88f28393 0xd444798a8c8faf 0x1b462f686d08fb3) (w 0x1d9c2c08a570c0d 0x86c21681af0da2 0x237c298853b08fe 0xdcc0d384c113e2)) (q (w 0x69e0028007155e 0x115c1a283031575 0xebc05781eb0a82 0x223c2c38571074e) (w 0x69c3d387d70fb2 0xebe1fd89348607 0xad404380810c1d 0x1304183827c8983)))) (q (q (q (w 0x31a405d82bd1736 0x1f2425b82df05b6 0x24d41d788190f5a 0x1c4c45b84f70c3e) (w 0x339420a43af984a 0x202c36589150972 0x74c0d8816102ba 0x10402380431112)) (q (w 0xc1c52780150c1e 0x1acc4ee8827012a 0xb7c07480bb0e02 0x200415e8b9b096e) (w 0x206461284f70c3e 0x1eb441a87c918d2 0x1240cf44b9856a 0x44461e863104fa))) (q (q (w 0xaf45cd8b9f0972 0x188c40082df0176 0x3094634861f116e 0x12dc27b87130e22) (w 0xad43e487ad1032 0x3a451a80708093 0x188c3e486b114fe 0xaf430b44b98e22)) (q (w 0x1f416f82db187a 0xa0414284b904e6 0x13dc6128c690c3e 0x1243e487ad1032) (w 0x74c5b54049856a 0x17d437f861c8973 0x645314541856a 0x944242804302a2))))))) (q (q (q (q (q (w 0x104c51386b10c7e 0x27cc5354151856a 0x17d61e1835084a3 0x7840f38cbb0f49) (w 0x55461e8b708da3 0x1c4457d862307f2 0x9442b74767856a 0xb74465819c84a3)) (q (w 0x15be45e8a9485bb 0x139e04f806109cd 0x69c01583730a75 0x69e4448c248057) (w 0x235c311827113ed 0x1db43c487110e82 0x59c0a081b51112 0x6d40d3474182c6))) (q (q (w 0x1f5e07f863e836b 0x2bc43be47d98ffa 0x20d4423866a8fb7 0x170c5eb8703099e) (w 0x43406587510b7a 0x1d04264881b023a 0x2224220466b8866 0x22aa220c1d503a2)) (q (w 0x6fc3c447df8866 0x101c67188888fdf 0x1d0426484cf106a 0x1f7c33587fd0866) (w 0x10cc3a08ce305ce 0xf961f289c6880f 0x1d4407886b11a2a 0x1db2335c1bf0ffa)))) (q (q (q (w 0x1c0433687af19c6 0x34c14f87410f12 0x209c670876081a7 0x33e23efc98f105a) (w 0x13843b6481d8016 0x1c4c45b8933028e 0xfc403a881d105a 0x101c40c87ad097a)) (q (w 0x8144994147856a 0x133403a83eb0a76 0x263c38988b7105a 0x136446743eb8e82) (w 0xfae3a084c907d6 0xfac20387410fbd 0x12f63a084cd0726 0x170c1c986090ad5))) (q (q (w 0x102c0a385ef0996 0x1c4c18b86e307d6 0x1d044168ce11146 0x51e40e8407054e) (w 0x20b4189c313112d 0x67c07e8c2c87d7 0x1eb43c481bf0342 0x136615a87110c46)) (q (w 0x22dc49987f71159 0x2e6a3efc2b50e26 0x1f7c634827309b2 0x2dc1948789037e) (w 0x10bc3fe88190f5a 0x102c4168bb719c2 0x2aac2da44d9880e 0x13643e482a7028e))))) (q (q (w 0x102c41687010de2 0x12f40058cf9080e 0x1e2433587ec828f 0x21463283e4897b) (w 0xad431f86b102a6 0x20643d680b7037e 0x1ff407f81470fda 0x2ac57644d98f12)) (w 0x75c01d8cb704fe 0x1c05181bd109a 0x16d608587890016 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60153936233633231935701740852378591246),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,594271672121589215981055647884),(16,8892371093802672767158),(18,14161666199),(21,1058472920454586482),(22,132505983500321),(23,136903090692231),(24,113811735502881),(27,6752269527285920596103),(36,74962256185607575356833823),(40,1040418382992457758),(41,8117481710027910766625),(47,136905372663886),(48,113813211979915),(52,66497856833787026402918539),(55,112712022630541),(56,1753174),(57,1121528812863610958),(59,831929559200759143003972558859),(60,1080950781652107279),(61,1360130521396756497),(79,995415378846400626),(80,968391028410359922),(84,1117019163707261062),(85,53199119357155448965939336),(87,9187541518080613662834),(96,18943588250979731433760804757630607382),(97,544759510679432752772762665098),(98,7859263322892843270280),(100,66528037625943),(103,126456119214201),(105,8855423542115874005104),(107,1121528809910419486),(108,134156593750204),(115,534854175943384603354314457224),(121,8855256894083166822423),(131,118477903405421912725274630),(136,131951998795806),(145,508966138500579360),(147,270246216292581401),(148,4949487359077936628899763811565650),(149,10200817688),(153,65590129361329886120231052),(162,34760307072599182939512861),(163,1080984320984899696),(164,916146359274931756155043266610),(165,9187473964635891630194),(166,62678337544221),(168,2332729671694228797331117286088726),(170,10551947481160811274251),(173,2028466291749516073565331390685190),(181,8117553796209922244754),(182,544759510679432752772762730642),(183,12282404978),(187,64987289796530653948436616),(188,569518312498392242719450267763),(189,547224509392604809382602088502),(190,4462580771340566928038329058394166),(192,12214255649),(193,119309226369078),(194,1121523864255914168),(195,311),(200,132506923532405),(204,1121528814138777714),(205,16616688722531993402845825259446288390),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,1288079526508879894),(210,120410818969754),(211,131951865233440),(212,136905372786854),(213,108208048433055081740124230),(215,66801195282514881545879698),(218,131951999811696),(220,1288077324264357913),(222,1950190589711351839),(224,21475074073),(225,103916064104563),(226,16175161376),(228,21475041297),(229,1049465171377447046),(238,11585951457399693254689),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,14905419600110310195234),(248,92918531571846),(249,270233571908861969),(250,99515601338502),(253,7637663695530825400353),(255,17),(256,8043748803868984664179),(257,194621209362531),(260,10604380190),(266,10847144912192706764806),(267,968389382498607239),(270,8634067138824910782578),(271,8523364149785433104498),(274,7302553858654636807934968194465862),(276,6937391256114866212516770131591240),(279,9187559539076192723097),(282,10201292833),(285,136355549880457),(286,8892371075658583056529),(289,277331515976455221854708318214),(293,702641815480746017),(294,11544125578),(295,1035927979517337616),(296,132506923516110),(297,901329760518984575619112189995),(299,490934144315301922),(300,128452353101016640017219596),(301,55315034689386229911437448),(302,15772385453),(303,1098991022443438237),(304,129206173728936),(306,8855234387633123737736),(310,968361341193633816),(321,393241),(323,136349643120727),(326,9187564037178060767346),(331,1117024664486879398),(333,579425457007256649777099194423),(334,409857804808216601),(338,549957784193497929607120731413282958934050),(341,11289920813158069854226),(342,2332724718724998253256490438705158),(343,8892109854235006476424),(344,100617327632498),(345,100067639189650),(346,67),(347,129206509478026),(348,100067571810419),(356,8080642278270897930354),(358,7969808679346279465096),(360,4462655047742924050855373231497355),(363,7583793184),(366,2029367045683685834774),(368,1396146124410241031),(369,12416606354),(370,1116979579207753758),(371,131951865233441),(374,9187523510828996944073),(375,972895731106373811),(376,75264155639668449299849369),(379,1116996623853338792),(384,1121523315305160857),(385,1058472920454709362),(391,52174227238944534280821267149520715782),(393,7181041678),(394,1974507),(399,2028466292051895102410033488732186),(400,8671010167668145250461),(403,1121517265776509042),(411,65894464010804413272228039),(412,9187564036078750515314),(413,130306356633800),(414,1085496718316200050),(417,75263639108311990523805835),(419,9187514494833447780466),(420,118210990121095),(422,74962293200719308108980422),(423,120410953392282),(424,14228750536),(429,16617195862011733443147266644267769874),(430,1085497268340605066),(431,12027736546106405347334),(437,1121530462130847858),(439,1040449725315408017),(440,75264635318065312367788238),(442,16617216154326368677114268363316805665),(443,10201727009),(448,2454429083795973173124245768912928),(450,121510599188622),(454,532377692914555063382530179212),(455,69823399002434685054795890),(456,10670751777),(458,1035947225468428422),(460,12765556771658379026443),(462,12765628834200420605963),(463,12175256455500821782538),(464,1117024664419754118),(465,12175328519691929477130),(466,9187564043223227007144),(468,1121528813870047346),(471,1080990368232030240),(476,61484056442545548688442607980019204146),(479,1245217),(482,1414189112973738015),(483,262471398731836522570574807046),(486,126454307012641),(487,10403078258),(496,1067411941666447402),(497,12765561280205808680975),(498,396364601266192399),(499,856757880895007686586643243027),(500,1504245711217672206),(501,1080992560945954830),(503,1040449725315596456),(511,1058472916629209118),(514,491568),(515,1080984316958097520),(516,262161),(518,120410953138290),(519,1360149216785522730),(520,57491443542417847953778846112267059206),(522,66526695325728),(523,66496713050082214595928203),(524,1085466478256726161),(525,136903896244412),(526,69521389070625237620080840),(527,1121523315238363340),(529,118211795902578),(531,120410819158130),(533,117112149532786),(534,120410953375858),(536,118211661160562),(537,120410684416114),(538,4462672394016559073049172209033230),(540,963886882650996851),(541,981901281160478835),(542,66801084584032741841150098),(543,216190376380416014),(544,96722920731492676010901536),(546,13873626949019069382708),(555,15839617196),(556,8154420235271450837128),(557,65289410557456870878118033),(561,120410953105522),(562,1540279456911474758),(563,1540279456911474710),(564,8892389116448593272946),(565,1540278906820018198),(566,62476170258213150600719049683936575522),(568,73752592532275843088703636),(569,235859405758615),(573,3948013107173992423450),(577,15052993573043837698114),(581,15201202550773159034905),(583,16617155269953007911884985071055224838),(584,8634058125027981770890),(586,9187523502580377649304),(588,716158662482206859),(593,16175161513),(596,58830784749582),(597,9150553451042148909206),(599,119311441690777),(602,12765664863547799822410),(603,1080990366620844071),(604,5866771763054372855950),(605,1558295504352788506),(606,8855401038961144168560),(607,856725237389638850569405431838),(608,1751943688038268943),(617,35365286531787805273161780),(620,72543629814639226807779383),(621,121510733349021),(625,1085496718316494962),(627,547235391754361879383183024242),(628,981902925864427635),(629,1035947225669755014),(630,1058459725241376906),(631,491551),(632,12618090910408166268998),(633,579422134970316159343226077299),(634,127007485706326),(635,420),(636,8296213655892576140887563882840074),(637,43432857034774),(638,1040449725315596422),(643,193520221224992),(645,194620672491619),(646,194621209395299),(647,10551929453568162258970),(648,14832853192),(651,282282671486287042299224645646),(653,968386083359498375),(654,534855084335065969377579974791),(655,1121526064285843656),(658,118211795632242),(661,50029926801422),(662,136901546623081),(663,136902956515442),(666,8892375605649039999158),(667,136904768413877),(672,247615513834292062811819606041),(673,1121528264047124661),(676,13282160193960348811304),(677,1121530461929537689),(684,1040453024588947570),(685,132504641413265),(686,9187442420194026389618),(687,8855486620552029077654),(688,72846451641948525897048179),(689,12766200827088835666002),(695,1040449724912812182),(702,136905372827849),(703,1639371844329504812),(706,75264524660099074420359198),(711,1121528812594897041),(713,1121528264315601077),(717,75264524646608067351724184),(720,569517102945257196904988704902),(723,7717969942),(724,1666451723256750181),(726,11437508310083813433366),(730,589408940525613051756974890133115129167904),(731,1630431714076123171),(732,16376283250),(733,16376021106),(734,134154512908402),(735,824242854582894678),(736,14094319730),(741,1675403390463148084),(742,136903762043084),(743,16712114290),(744,136905641074802),(745,986406526230118547),(746,16443416690),(747,16443154546),(750,1121523314298642585),(751,1117027411990839411),(754,19260506141),(759,63779392602162),(760,53171148235778384928773300222309916678),(762,14228717645),(765,136905372786720),(767,9187559541275551695048),(772,134155184078957),(773,132506923507916),(774,132506654941233),(775,14351864145614343323654),(776,120410415939723),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,3449143),(784,136350046027809),(785,3514655),(786,3547451),(787,16174653495),(788,3186959),(789,3186967),(790,199018785882147),(792,14942159955973921456143),(793,50583642456090),(794,3383583),(798,12684501024),(799,17594266632214),(800,14499591230488700059682),(801,14794739135668052885538),(802,3187043),(803,3187015),(804,136903963377778),(806,14647165200672710262850),(807,972895731106365554),(808,255045873673483131460744527882),(809,10604380193),(810,9150670557278186832060),(811,131951999180833),(812,3547439),(813,911198831170329092483483123760),(815,111611974221965),(816,120410080534685),(817,1121516718302879858),(818,986406530055766216),(820,3547447),(822,3416379),(823,132506654679185),(824,413),(825,13208332681419566997559),(826,80273610948709),(828,134156258074829),(830,270242368740130842),(832,3547457),(833,3691397142),(834,30226503095043413757911069),(835,3285347),(836,14942313105852063088706),(837,15052993570294320398402),(838,3318091),(841,103916265373852),(843,116010692018355),(844,15772377293),(845,3481935),(846,3514703),(847,56825306493165181198278796),(849,91283050001858954801897520),(850,711649014735487006),(851,986406529585987784),(852,1053963273782313099),(853,132505983754416),(854,3449175),(855,3514711),(856,17594266599438),(857,3416411),(858,3514715),(859,414379548256632864),(860,247616118703174372530829410332),(862,1035908187906162790),(864,66196141802109452939427862),(865,3514721),(866,4026941466),(867,8121122904),(868,1504245711217672223),(869,1080944184179867760),(870,117110606110834),(872,1612415116274950179),(873,1098998170074448028),(874,3449191),(875,3481959),(877,277330306866150144393750085666),(879,1117025214175805640),(880,3416427),(881,3481963),(884,65289853522512868277403784),(886,29922832695026112912244742),(887,1116972981198831736),(888,3416435),(889,3449203),(891,9187564036628237844594),(893,1053922586415644778),(895,335904),(896,416),(897,136903291977842),(898,1067473522573025395),(899,391851652568793113),(900,1085488469898657973),(901,1121517265575280754),(902,66526627758105),(903,127007485730951),(904,428),(905,424),(906,3355787290),(907,129206509101195),(908,486447589735653418),(909,136349106503713),(912,21475098653),(915,136905372786861),(921,409868250168680467),(923,542279700448223087761007190156),(924,846849518089030855946956030024),(925,1121514518406955189),(926,8486470661086043594866),(928,1080984317495238768),(930,43432857034778),(932,657604719695413281),(933,136905037152370),(937,136903761952921),(941,1121516168345714802),(944,517972787932512298),(945,827016490278240978391219650574),(947,2028466292051599846406918072688663),(951,8080367507011749019670),(954,132505983885488),(956,3813563557349565451057300626683036591835922438),(958,986406529988247702),(961,8560329700476840386743),(965,75263639076759851607670918),(968,819735405792378934),(970,927821796849270862),(971,1288079526508888095),(972,14315123807345938333762),(974,981864992377716826),(975,968386083359547545),(976,963870386419859479),(977,7637672709877644050571),(979,14430150770),(981,569518312461471699435135221875),(983,172626681258013),(984,7933054828629254725777),(985,1548320),(987,136349911810081),(988,1121516168547057778),(990,9039972078437486870642),(993,14832697501),(997,1103501769634365555),(999,4169414566804074143778),(1000,8523382168583600005267),(1001,30226503153601753919987734),(1002,120410617757896),(1003,391843406298734618),(1004,72543444887774695153459226),(1005,594277415478652241131399626864),(1006,2914918868503589281814),(1007,264949393471212300300926050322),(1008,120410617741466),(1011,66496823744058005826723980),(1015,131951999451169),(1017,8043744286519219970071),(1018,968391027135135858),(1020,120408805367922),(1023,986405980031524979),(1024,11438062316066542846002),(1026,8523382166934332694682),(1030,121510599155912),(1033,136355617005683),(1035,995413729243398294),(1037,986406526230118514),(1039,1117025213437550707),(1041,972895727683526770),(1044,1585333595462623264),(1047,1117025214578606280),(1049,9187446939189165613191),(1051,113812943544455),(1052,986407080079966322),(1053,136355549659256),(1054,113812742324363),(1055,720655664502865952),(1056,1121499673657581682),(1057,1548319),(1058,126454307012669),(1059,1117024659184681049),(1060,1288079523354763286),(1061,10552654622726823018518),(1064,3449209),(1065,544999333566054432),(1067,986399382491603098),(1068,8080637785666051260531),(1069,3088695),(1070,63779392733266),(1071,3221487645),(1072,119856968712225),(1073,131951999713310),(1074,30238717501462),(1075,8121024600),(1076,136904969732210),(1077,1932087675817869326),(1078,14563377184),(1079,127008023109834),(1080,8080642294766793973914),(1081,13892804747),(1082,115460935925874),(1083,129206509478030),(1084,3547423),(1085,118211392708743),(1086,1360143716006101034),(1087,986403777719517217),(1088,21475762208),(1089,1080983767806247005),(1090,10552519480644684996622),(1091,481935190055444497),(1092,131951865233469),(1093,113812742332561),(1094,69823546729544850863652978),(1095,15772262570),(1096,1288079523354763278),(1097,75264266383184937822576844),(1098,8043744285425212391538),(1099,166033436835854),(1100,8154168029843490455692),(1101,16375980203),(1102,8486470663288824971398),(1103,60149838704092447404342545947379957794),(1104,16175161576),(1105,7181140018),(1106,1121528263040491673),(1107,8523377665534265466995),(1108,1121508469750571122),(1109,16711827570),(1110,3221569574),(1111,136904768463029),(1113,414381199335882783),(1114,120410416455834),(1115,3481903),(1116,1058466873409265803),(1117,56628540211214),(1118,128107534688406),(1119,16107610289),(1120,21139783712),(1121,58830449360938),(1122,579422437386274564424498511987),(1123,120958292951208),(1124,8892371093253655068786),(1126,6107537434),(1128,1117010367546597430),(1129,1121528814138654798),(1130,98967590600871),(1131,4026875930),(1132,1121495274805854322),(1133,986407080079843475),(1134,16711565426),(1135,127008023109774),(1136,136904768684146),(1137,8117283551094550700171),(1138,16174915760),(1139,1121515066552057970),(1140,1085484071852146845),(1141,2028471242300489109506482273075206),(1142,1085495068377948360),(1143,8633787858466026315806),(1144,9187473961886441472114),(1145,127008157302898),(1146,78621994049584),(1147,8043748777478558138458),(1148,517973337956999210),(1149,544759209075239204665674637457),(1150,118211795427475),(1151,9187564043225710379214),(1152,1035914786183626779),(1153,63225945579546),(1154,1117025214175748296),(1155,48362825755862776908226697),(1156,9187460451637516640371),(1158,129207381868717),(1159,16174678121),(1160,21475098641),(1161,132502963200105),(1162,118211392684167),(1163,136351858475181),(1164,101716705247376),(1165,66528037625944),(1166,170432020275238),(1167,7969898772231695442056),(1170,977399330801049742),(1171,247607957162471252242194317318),(1173,118761685377159),(1175,86446830160570457639878687),(1176,199018853261410),(1177,166033436753934),(1178,131955220398112),(1179,7563957791726800871560),(1180,131955221053470),(1181,131956832059494),(1184,15771852939),(1186,121510196109427),(1187,927828395126538267),(1188,1080950782457413659),(1189,16107815056),(1190,10552519508132475691030),(1191,16175161514),(1192,127006882054278),(1193,13651581469692323971154),(1194,14764908605),(1195,134156593750236),(1196,127007485845639),(1200,118211393175753),(1201,9150688560678224183411),(1202,9150666051478529630323),(1204,130306021105806),(1205,15839494325),(1206,1414193508939915290),(1207,1630362445917413455),(1208,486447588594647066),(1210,202317723697256),(1211,127007486189710),(1214,14764843069),(1215,66528037503008),(1216,132506990731465),(1217,170431214968882),(1218,1450016),(1221,1117025211356913779),(1222,50029926801430),(1224,12215091254),(1225,16107307057),(1227,810742502202261534),(1228,118211594494102),(1229,972895729294139506),(1230,1117022464725688435),(1231,136355616964813),(1233,127008023109647),(1234,120410617782426),(1235,1117025214175707245),(1236,1693419988130127897),(1237,1558296054712647711),(1238,1121528264047395029),(1239,359),(1241,262173),(1242,15839494205),(1243,15772237962),(1244,127008023109798),(1245,968391028141899890),(1246,120954399948832),(1247,9150310227519171952656),(1248,136903694557298),(1249,1040449175492542598),(1250,127008090284239),(1251,48384350666774),(1252,972895731106177177),(1254,8634067138824709456076),(1255,916185041101089603360561643547),(1256,1855615545748684832),(1258,995415378779332754),(1259,136905372786864),(1260,1117025213504659571),(1261,16174096433),(1262,16107307040),(1263,53199119348145500932128904),(1264,972895730502393991),(1268,900821639964467334),(1269,15772278989),(1270,972895730905047175),(1271,132506654793897),(1272,14564368498),(1274,8043600158134588669966),(1275,1288047087694618638),(1276,55616491349509745386070151),(1277,120410415964299),(1278,131956026753114),(1279,1630433364417405007),(1280,118761685926023),(1281,136903963025522),(1282,13893189767),(1284,1035945575932575944),(1285,132505916514461),(1288,136904701575337),(1289,15503925449),(1290,136904701305001),(1291,136901480063090),(1292,463919145969901590),(1293,127007486042247),(1294,1121530463808970968),(1295,990912325082046578),(1296,128652524994593),(1298,1058472370632253645),(1299,517963990832963606),(1300,74961333870937287085711431),(1301,1396163716932059167),(1302,12765628834200420999199),(1303,50033685037085),(1304,12618090908207934595091),(1305,1062978719307120844),(1308,8634116677871190270156),(1309,1053962173465329862),(1310,1099010266179010764),(1311,1072086299601847625891736338446),(1312,13892698187),(1313,119857237147681),(1314,1117012564556595289),(1316,119857371365409),(1317,1085497260689260576),(1318,128653464518689),(1320,15532703508297496846374),(1321,1085494518554927248),(1322,1040449725516931207),(1324,121509928083654),(1325,170435509936150),(1326,56630150881291),(1327,1396163716931960851),(1328,287),(1332,596747853951963501626255376520),(1334,136905036890226),(1335,118211594018951),(1336,981897979068268571),(1337,981871590588432527),(1339,9187564045973415370897),(1341,136904768422002),(1343,10551929453568162258958),(1345,132506655056073),(1346,8117414156033902870561),(1347,136904701567177),(1351,127008022913159),(1353,1044962120432017577),(1354,1044962121573015718),(1355,3506207),(1356,21475762236),(1357,1058466873409249419),(1358,132506923524301),(1359,136903963148402),(1360,128653061865505),(1361,13208386729564038815782),(1362,8892371093253520957623),(1363,1062978718233239690),(1364,15503794342),(1366,470967413034733159802024464445375066095622),(1368,132506923507913),(1369,65289927066290934544212104),(1370,63475173277808086433841299),(1372,203417369329699),(1374,118761684885527),(1375,120960977158219),(1376,11142887349698013937678),(1377,981902378457514098),(1378,1080977170870697999),(1379,1040450275608092807),(1380,136905372819687),(1381,990912328974811250),(1382,127558852460712),(1383,134156593627341),(1384,136904768807128),(1385,1117024664486740134),(1386,132506923425997),(1387,172630506700850),(1389,136904701501641),(1390,1040450275608289415),(1391,1044962121707339982),(1393,113812943659143),(1394,1121525511442636914),(1395,64987511238522682488291475),(1396,7181058074),(1397,21475090461),(1398,8855270421928506237040),(1399,129207381631133),(1400,8855405529915917942896),(1401,1121523315305275561),(1402,120958427046002),(1403,65288746528717261354746001),(1404,16175161449),(1405,6174736416),(1407,1121528809977520273),(1408,8117553798412234236019),(1409,1080983764852793371),(1410,517964540790104090),(1411,981904029939548275),(1412,129206509478086),(1413,127558852731087),(1414,1035947225669820618),(1415,136903493566578),(1416,63225609928730),(1418,932356186828841099),(1420,120410416398475),(1423,15827824379233628250182),(1424,8892312527214696603738),(1425,15772377295),(1426,15772278923),(1427,127007486197961),(1428,12765664862997775466522),(1429,1116991675178483832),(1430,1558295503815581722),(1433,13355924648408021327914),(1436,986362543550120025),(1441,129207314800775),(1442,136354006221005),(1443,131952066560054),(1444,103916064104594),(1445,995415378242396298),(1446,16175161520),(1448,12618036865563303231567),(1449,1630361895557480459),(1450,1044962120432017543),(1452,23092294590490),(1453,1040449725315375251),(1454,119856431841329),(1455,1396179110094749718),(1456,100067437764751),(1457,1121530463137489065),(1458,510079659085119510680716787846),(1459,113812943519879),(1460,75264635367604908268863694),(1462,78621994049578),(1463,1085487371528036553),(1464,14315123812294747291714),(1465,136903694680245),(1467,129754990026866),(1468,8486322015906839584791),(1470,1121528813132128461),(1471,1117024664621359281),(1472,70730646877534465519370282),(1474,69521277926230652866912298),(1476,1117012560395837527),(1478,131955221250102),(1479,6715331001493094449206),(1480,100065222451254),(1481,1085496712611577990),(1482,9150404803113427607606),(1484,15089733908563597942790),(1485,1747451634491203618),(1486,21475270688),(1487,1819509228529131554),(1489,70729761325728686972256298),(1490,981904030141407378),(1491,120960977551507),(1492,134155184021661),(1493,8670951612625578180746),(1494,8596975459854200217740),(1495,14765400237),(1496,128103306305670),(1498,65287861012938631364616327),(1499,63229099917365),(1500,113260167282749),(1502,1080963973845483542),(1504,8634112154473641828406),(1505,6494015110253986848910),(1506,990912328102027403),(1507,63229099696154),(1508,945853786403782744),(1509,8892141388778314014750),(1510,7181139994),(1513,6174736409),(1514,981884777949028379),(1516,491549),(1517,132506654736553),(1518,8486430102296889712670),(1519,170432020275222),(1522,1053941280395296874),(1523,11207573546),(1524,927840490828922958),(1525,119857236664347),(1527,1121528813870039208),(1529,1360145918250639408),(1530,19109680905700217568058613775313666079),(1532,127555161161777),(1534,128655074705451),(1537,1117019163639873575),(1539,113260167282720),(1540,128102769434758),(1541,175929444237344),(1543,5903674260600472608903),(1545,8892109854235006476430),(1546,12765664862997775466527),(1547,11142887389289425272846),(1549,71636418751944106087399564),(1550,1067448230181216398),(1553,129207314800655),(1554,491552),(1555,1058466873409659027),(1556,1040449175492542607),(1558,14351864145615215878150),(1559,1121530463808970936),(1560,129206509478058),(1562,132506654941360),(1563,432),(1564,321),(1565,4026925088),(1566,117570471175457090184601610),(1567,10604478497),(1569,112443752355270242096021554),(1570,14765433011),(1571,75264229273503114548084790),(1573,15839207605),(1574,29058629664),(1576,170427993702441),(1578,262474119626695491017844785186),(1580,503637843795665278203456558679590902759458),(1584,136905372278929),(1588,393248),(1589,925728),(1591,110025605532102609328242730),(1594,136905372786737),(1596,136903694655641),(1599,136355548954703),(1606,206716307021912),(1607,1360120625791983630),(1608,1927573628011102223),(1609,1121528813870317752),(1610,7563885732482690171016),(1613,48362825760364177378099336),(1615,7637672708777528352904),(1616,614091105273031192835504939157),(1617,66498483964537087903039633),(1618,4787193425973100968204719336169612),(1619,55617266144289887205113992),(1620,8117382631936224346265),(1621,8080601732130087682126),(1622,136355146301483),(1625,48362678168397189192204428),(1626,10470162465),(1627,55616380669045303061651592),(1628,206716307046487),(1632,75263491412736369298186390),(1633,1080962878159519856),(1634,113260167282721),(1638,14942272563556993163270),(1639,136905372786893),(1643,113260301500449),(1648,131957099724843),(1649,120410617389210),(1650,1117024663345430617),(1651,282282671486287056044596396063),(1652,131951596797985),(1653,10604445729),(1655,981883686357368922),(1656,1117005967486820430),(1658,126454441230369),(1659,136903694672053),(1663,72846414748459278966317232),(1665,1040450275608486038),(1672,127005875380393),(1673,1058456972905496710),(1674,1080981568514555993),(1675,131954684067982),(1676,109416420733248415315361820),(1679,166033839439910),(1682,129206508986507),(1685,711649014735487009),(1687,7416311777693990502540),(1689,1117014218320576540),(1691,11289920817006494769170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd440de806d0e6d 0x36c06a84290b6a 0x42c0df8c37036a 0x1d0425e84d90f92) (w 0x51e0698789028e 0x10bc3a0800b0fb5 0x3bc34141bd828e 0x1f2415387890ea2)) (q (w 0x2b9c06d81b489b3 0x101c3a081bd09b2 0x34e0a3842f01a6 0x6c403a81dd147d) (w 0x6320a3c2b50366 0xc5c06d81d109c2 0x1d040698c25034e 0x20643d680b7028e))) (q (q (w 0x187c380866d186e 0x34c084840709ee 0x6f60698b470e82 0x1ff2069c32901a5) (w 0x2ef407480f30ba6 0x101c3a081bd01a6 0x1db44448bd881a7 0x209c2768950837b)) (q (w 0x2544c983eb1176 0x1d43e4800b000e 0x1f2452d89c283bb 0x187c25b82de880f) (w 0x101c26cc7c909ee 0x6c40ee84f70c3e 0x42400381bd03a2 0x75404a81b0880f)))) (q (q (q (w 0x7fe0ff873083ab 0x1102276c10903aa 0x56c18f44418366 0x4041ad846107ee) (w 0x120c57d415b856a 0xc640c6861d099e 0x56c19883f7062e 0xa0414281bd01b6)) (q (w 0x6c403a8c37147e 0x1fb433886770882 0x20643d680b709da 0x1ff408480d31016) (w 0x56e15a84070f92 0x23ea203c9071565 0x12042578afb099e 0x101e13f81a7080e))) (q (q (w 0x208c04f88fb095d 0x9fc203814705ce 0x30dc336861f147e 0x1d404e870109ee) (w 0x19c433b84410362 0x1eb405b800b000e 0x1f2408480d31032 0x247204ec2b502b6)) (q (w 0x12dc203c4f70c3e 0x1f2408488231a06 0x62c1ed86008883 0x133c44180db03a2) (w 0x1b0c2f485070b86 0x244433d867f10a2 0x12bc2508835039e 0x75439884410902))))) (q (q (q (q (w 0x424069815b013a 0x5740de409d8652 0x474181409d813a 0x6f625b891c82b7) (w 0x70439884b90ed9 0x19c433b81dd0392 0x72604e87510652 0x2743a881c10ed9)) (q (w 0x17020eec6710cee 0x46c06680cb177a 0x1f4a066c1c901d2 0x20643d687fd01e6) (w 0x3343f680d31016 0x2743a883290f92 0x12e40d989dc8237 0x57408d811d0362))) (q (q (w 0x7265ce85408237 0x19dc51f828119d2 0x46c03a8671186e 0x2dc19487c903ba) (w 0x2743a888190f5a 0x3343f680d31016 0xc5c093409d856a 0x264c03c843e819b)) (q (w 0x94c59940798f12 0x9c461d411b872e 0x34c405852b11ae 0x77604e8789037e) (w 0xc0c3f68ce71059 0xb64069880b043e 0x148404e8789037e 0x110615888dc84a7)))) (q (q (q (w 0x345a253ca13094d 0x75c04d803d06c6 0x1fb425381390276 0xe8410c82530e8a) (w 0xac400582f30d9a 0x42c04e8789037e 0x77418b800701b6 0x133c459403d8882)) (q (w 0x75c03580c30137 0x34c405800b00f2 0xc5c04e8789037e 0x1ff401e8aed03ba) (w 0xf412983a0807b 0x2224220810b000e 0xac4381403d83ba 0x149425540798862))) (q (q (w 0xac4218811f00f2 0xdfc2694079807a 0x20d44d487070bd6 0x141c31c88511032) (w 0x1ff40dc86350d7e 0x19dc5ce88dd037e 0x1ff468a81b90c6a 0x6fc01e875100f2)) (q (w 0x1e24069880b0562 0x6fc3ec403d813a 0x2743c4803d0f92 0xafc1c184d280f3) (w 0x1afc2f485eb0a0e 0xb7431c863510a2 0xb04188413b833a 0xe0c2de84d3053e)))))) (q (q (q (q (q (w 0x21442f485eb0b86 0x206431b86390cda 0x202c41a80790862 0x55403b41b981a6) (w 0x2dc43268c3d0d42 0x219a03bc2b509a2 0x1eb403b81dd8706 0x67c1e1880b1032)) (q (w 0x3a423c84af0372 0x4ec07787510862 0x2064069880b106a 0xf43e4809d0f12) (w 0x1e240df8afb00f2 0x43423c413b813a 0x4ec24088470373 0x1c0a09dc0790862))) (q (q (w 0x10c424084790196 0x2a7a065c13b00f2 0x1afc28384cf019a 0x6ec077819d0c6a) (w 0x1d4425081b8819b 0x10c409d80cb019a 0x1e2401e87c900f2 0xad430a403d813a)) (q (w 0xe15a800280f3 0x186a065c2b50c31 0xad427c40ef856a 0x67615a86b88277) (w 0x1e620dcc2b50d11 0xad434541bb856a 0x94e15a860e8433 0x2e6215fc2b50c25)))) (q (q (q (w 0xad432842dd856a 0x129e15a86308883 0x249a269c2b51879 0xad461644ed856a) (w 0x51615a814489f3 0x90a2a0c2b51999 0xad451f4243856a 0x66e15a819a8b6b)) (q (w 0x1a12241c2b50905 0xad42f845c1856a 0xdd615a83748be3 0xe021adc2b506b5) (w 0xad41874381856a 0x183e15a8b70861f 0x2fd2247c2b5091d 0xad40604613856a))) (q (q (w 0xad61a987dc8183 0x17020d7c1af13a9 0x1428e41b7836e 0x15602a86108a3b) (w 0x1c722e0ca6113ed 0x217a2e0c5c10812 0x170438f87570512 0x323c19945c1987e)) (q (w 0x1a0432c819f0667 0x18563888c370c46 0xfc403a84e10b81 0xecc265832913f6) (w 0x7cc39745c180aa 0xa2456041f38f0e 0x27a409c46198e3e 0x186e224844f018a))))) (q (q (q (q (w 0x7ea318c4090e45 0x184404b80050016 0x10844388b188c73 0x1b02326c3b3099a) (w 0x238407387a1050e 0x20140e584eb0712 0x1409680710c72 0x216430880970b82)) (q (w 0x1334225864d0016 0xecc26584e10a22 0x23c27081db07da 0xecc2658611012e) (w 0x309c689405580aa 0x95436d408f80aa 0x13bc63483f90582 0x4b60df86c710ce))) (q (q (w 0x2d520edc42d0991 0xa2403d428786e6 0xece4d78aa280f7 0xfb61be83cb11d5) (w 0x1ac2275c5ad0bd1 0xe6c5a943e587ca 0x15a429184448737 0x187412b86f911f2)) (q (w 0x16b638986e30632 0x179c291857f1261 0x110437281bb0b92 0x228c5e680bf04a6) (w 0x1b2a05fc7130dc6 0x4e409e80db0066 0x27042af452383ae 0x94c30b455f91c2)))) (q (q (q (w 0x861b180208aff 0x64a2e0c1090971 0xd422e4c06b064a 0x17a608480db14d2) (w 0x1c42308c3f70905 0x1f2231cc35910d6 0x23044b6464d854e 0xc8c3e187088ca3)) (q (w 0xa2c4eb87ec8cd7 0x1054386467b84fe 0x67c04284108d0b 0x1de31f819f00ee) (w 0x41a208c2530c1d 0x12340dd4107857e 0x188c0aa84d30ece 0xfec03b46898e22))) (q (q (w 0x1ad431183f707f2 0xcc16640778e22 0x914276468b822e 0x189418888d70482) (w 0x129c0f74311986e 0x36c2e4800e8d43 0x1ae608b89f88b93 0x39e07386e908f1)) (q (w 0x1b066288c550b61 0x10ea374c3ad10ad 0x12844954707818a 0xa1419683108e13) (w 0x167c2c18c168e1b 0x219c29e894b0a72 0x9c03a80130e1a 0x323461b86590052))))))) (q (q (q (q (q (q (w 0x1c6c0c086710dfa 0x9e418584048b07 0x1c7661b865900ea 0x264c3a0c90f10cd) (w 0x12042c1871d04fe 0xca428d871b1256 0x24401480990e12 0x11f4583847e8133)) (q (w 0x1f0c4ec894a8b07 0x1c1c50084a1095e 0xd2400385830046 0x6c465a8161122a) (w 0x1c1e0d981210132 0xb8e1718ca70565 0x12842e186c70e35 0x1c2650085bd0902))) (q (q (w 0x5fc65a88e91295 0xb8c3848337026e 0x32d400381b30046 0x252a19bc3491376) (w 0x91c45647098dbe 0x14e451082050e1a 0x219c29e87090606 0x1bf464681810026)) (q (w 0x1cb2384c71b0ce2 0x1284384470d839e 0x26ec19b847d0902 0xca465a81610e0e) (w 0x24541a481b10282 0xcde0d981210132 0x1c5da8c9b01cd 0x26419b80330362)))) (q (q (q (w 0xf32073c1b30242 0x412383c1b3192a 0x2ec384c0030c5e 0x83c22f898305be) (w 0x22ec43e81e3008a 0x60461b86690cb2 0x2cc13f80130e0e 0x65407384af0366)) (q (w 0xcdc0198329025e 0x32540b840458132 0x6c400380050592 0x12bc19b80330652) (w 0x6cc04c8045158e 0x25542f740e78242 0x39c4a282a71206 0x1141b9847f0816))) (q (q (w 0xca40d881810282 0xefc09081b30132 0x30fc1a484da808b 0x2204cc04519d6) (w 0x26dc14a8c1704b6 0x1429c83fb0fde 0x99c0148027022e 0x196453784c307ba)) (q (w 0x9fc0498cd7186e 0x2d404c80ad00ea 0x6cc61f84af00da 0x1143298ceb0066) (w 0x39c2ce8b7e81cf 0x26453784c307ba 0x1b405680b50942 0xcc0d98c3f095e))))) (q (q (q (q (w 0x39e022865319d6 0x98c00482950cad 0x39c39b818f01c2 0x2b405a809319ae) (w 0x2640d984af00da 0x33ac3298033187e 0x98c0044099808a 0x39e05a818f0462)) (q (w 0xd440048369123d 0x2b2164c06d00d6 0x38c16483379256 0x2643458137027a) (w 0x30fc32981170066 0x26602281b319d6 0x194c0d98033066d 0xcde0228ceb008a))) (q (q (w 0xb221b4c04519d5 0x1a2c09e813701c6 0xda408b86530066 0x30fc02281b3066e) (w 0xbdc0c942c9808a 0x24070825b0d72 0x128408b82af052a 0x1b40d98033016a)) (q (w 0xb243298c3f095e 0x228c52642f7808a 0xbcc126829f111e 0x30c073831704c6) (w 0x9c003800502e6 0x6cc05680b5117e 0x9e3298c3f00da 0x33d418183131499)))) (q (q (q (w 0xbdc013818111ea 0x1c53784e9087a 0x9fc03a81170132 0xcc0568093016a) (w 0x30fc257806d0366 0x33ac02282c90ca6 0x58c2634027808a 0x2f146954045885e)) (q (w 0x11661f8027008a 0x22ec67a854f1529 0x2d403a827f16c2 0x34ac03281b3015a) (w 0x33ac01d8c3f004e 0x335c32b82d90ca6 0xbf415783a08133 0x11f409e800d06ce))) (q (q (w 0x60408c825b15ee 0x137c25781b30132 0x194c67584db0076 0x9c695804500aa) (w 0x12bc22d4099987e 0x26408680db09b6 0x30fc675804509be 0x58c43f40458ca6)) (q (w 0xd4204ccc3f085e 0x1641d680e31a5e 0x34ac270806500a6 0x33ac01381b30132) (w 0x1160228653187e 0x26608e81670ba5 0x1b2c3cf8a9d0251 0xca41f483fb06a6)))))) (q (q (q (q (q (w 0x26dc554829a8187 0x170c061839310ae 0x7a438885ef0d3a 0x1df43ca80750816) (w 0x9b415381d50362 0x60415c80110256 0xca40e781cd081a 0x1140d98099004e)) (q (w 0x6c402c86608023 0x169a061c1b30226 0xddc073c49901d2 0x30c1948181081a) (w 0x92a008c0450022 0x32d408981b1011a 0x2640138011077e 0x92a008c0450366))) (q (q (w 0x264008816902c2 0x1b02008c027008a 0x32342e185df0576 0x90418b87b70da6) (w 0xa9c5e3890303c6 0x19a437983cf1622 0x19c461b84f70dfa 0x44013889d0a42)) (q (w 0xefc47e81810282 0x26741e7404581a2 0x1141f8838507a6 0x27241a884810942) (w 0x6b4194899911fa 0x5c406883bf0226 0x5343b540458022 0xd4c1f483970a06)))) (q (q (q (w 0x10c439e847f02b6 0x1d940a340c39486 0x189433481c70eb2 0x1c4461b869d0186) (w 0x331403a824b016e 0xca40ea81b10302 0x4401381b3008a 0x1161df8113196a)) (q (w 0x2f1c0e389410ed5 0x307460d40c38282 0x2b401d835107ba 0x4406189bb09ce) (w 0x13c02e83290302 0x32d4022808d0362 0x1160d983bf0226 0x126c027c23510c1))) (q (q (w 0x5640a3405d88f2 0x19d40ef86fb178e 0x17421284230f3a 0x9c61b86690c4a) (w 0x2f1c3d3405d8022 0x1740a0815d0df6 0x1141948181004e 0x44c11a88f680bb)) (q (w 0x1b2c37589748187 0x17cc5f786710a7a 0x15d4182857b0f56 0x109422681eb03ea) (w 0x4dc09c89c90072 0x6cc4dd849b01c6 0xd2c1dd8329004e 0x30c02e804f0186))))) (q (q (q (q (w 0x13a02ec0450022 0x17424c81178226 0x45a02ec0450022 0x101c3d341178022) (w 0xdbc25c86bd041e 0x17404a81170932 0x1141948181004e 0x91c43b86fa80bb)) (q (w 0x5041078b590f62 0xdbc0d884b90d7a 0x60401381b30932 0x1ec2094c0950652) (w 0x4409480c300c2 0x2c4119803e8187 0x57c168403f815a 0x13e008804e8253))) (q (q (w 0xf8209bc15d0fcd 0xf0437d83dd048e 0x1e740f58795111e 0x4401381b3026e) (w 0x53603684990186 0x30dc3348625028d 0x228c3d4881502cf 0x13940a64169854e)) (q (w 0x11402e8117009e 0xc5c4db8168809f 0x266421880c7031a 0x6cc05b815d06a2) (w 0x441dd83290302 0x26641a8414d8932 0x5c6008843b02d3 0xe2409e870b0609)))) (q (q (q (w 0xd440fa81f1095e 0x1e7411a81710f3e 0x4401381b3029a 0x45c24c80c30652) (w 0x536027804500ba 0x5c40ae890702ed 0x13c0a6809f077e 0x440d980c3022e)) (q (w 0x1e8a027c05d008a 0x13f4386405d82be 0x30e01382d91176 0x16943ba8c090bd1) (w 0x1d4061827f1326 0x1d240ae81b111fa 0x6cc02e83290302 0x30e1bb8113004e))) (q (q (w 0x9c0d9815d16c9 0xddc08980270e92 0x160c1b387c2822f 0x27c08b800b0f56) (w 0xddc08980270186 0x162c4c984048187 0x6c4026818f062e 0x4406183770226)) (q (w 0x6cc027811702be 0x13402c83dd008a 0x30c1bb81130362 0x13c08b815f0022) (w 0x2fe20a6c0450366 0xd9c38688bb04fe 0x5341a8879f117a 0x1d4026818b01c6)))))))) (q (q (q (q (q (q (q (w 0x57c19481b10302 0xddc08981b3022e 0x44022804f0186 0xd8430d8350809b) (w 0x9c0d9879f08f2 0x264a08bc4af0226 0xfc20a6c27f0b46 0x21bc386814d11ea)) (q (w 0x1d2409b83d507b6 0x1741948181022e 0xddc08980c3009a 0x9c0d98045009e) (w 0x112c1a840458022 0xc94191800c809b 0x1762118474809f 0x11401380cf0655))) (q (q (w 0x45e21884788187 0x30e02280c30c41 0x1f0a0a6c3fb19ad 0x33ac0d98c9f0076) (w 0x45a0b8c653187e 0x27c0b88d2b021a 0x45e67584a1004e 0x45c61f89090f85)) (q (w 0x4642d3818082e3 0x5dc0b9c7ab01d2 0x5c420e83450076 0x194c61f8027022e) (w 0x45e0d98ceb0942 0x5e20b8c02702e5 0x36c47e889d08b6 0x30fc0138171021a)))) (q (q (q (w 0x5c667584a10ca6 0x11e41a880d11945 0x5ce08680db11fa 0x11f43e583530355) (w 0x13c0b6417788f2 0x1b540bb813102f3 0x293401c850909ee 0x5cc6958d25193e)) (q (w 0x30fc01381711212 0x33ac2508cf50ca6 0x11406181b3022e 0x4408b86490022) (w 0x30c0228ceb0942 0x45e24f845a8187 0x6cc13580a31835 0x1ad459640a3804e))) (q (q (w 0x28c1ee83930e22 0x64c0a08b5b1492 0xd443e1806d0316 0x11400881b3022e) (w 0x30c47e810d0016 0x30fc022865301b6 0x229c3e140a3808a 0x30c00889c5013e)) (q (w 0xbc2086c045187e 0x38c21d411785fa 0xc5c074819308f2 0x5c60d989030b4e) (w 0x5640f0801b0e11 0x5c416d8bdf02ae 0x4bc22f8181054e 0x28c69580650082))))) (q (q (q (q (w 0x4343298c3f004e 0x445248c370cd2 0x38c0bc4159808a 0x46457b84790876) (w 0x194c61f80110366 0x9c02280a31a56 0x1720acc159021a 0x15ec4b8405d88e2)) (q (w 0x4e402e835107ba 0x341cb82d30596 0xe401d8263149a 0xc5c05680b10af2) (w 0x5b40a08a7300b6 0x29240d9818b00a6 0x30c4e28cd70022 0x9c0518d2b00ca))) (q (q (w 0x4340228653187e 0xfec1f5405382b2 0x15c0278579052a 0x2b413f807500b2) (w 0x335c0d98131016a 0x34ac03280c3138a 0x14c32980270146 0x4f202bc045187e)) (q (w 0x13c01c80b50462 0x34ac03281b300ae 0x30fc32980270146 0x99c6524057808a) (w 0xe401d800d06a2 0x2a1453980ad0162 0x14c07080e300ae 0x194c6958065021a)))) (q (q (q (w 0x4401381b3187e 0x4ca029c0a3008a 0x6cc542819314e6 0x127c3e18653187e) (w 0x28c69580650022 0x14c3298c3f004e 0x1f0c61f4057808a 0x161c4b78a4c80b7)) (q (w 0x1b8402d83dd0af6 0x194c61f80650e02 0x29240fd805919ae 0x126c24f83510022) (w 0x14c01380a31a56 0xe40274011808a 0x19402b8011015a 0x28c61f86531a56))) (q (q (w 0x33ac02280270366 0x169c2064011808a 0x3a413687d311ee 0x19c433b81c8804f) (w 0x95c12387188073 0x30944a786fb0632 0x7ac008828b0d96 0x31a4022c79503be)) (q (w 0x5040b0879d119a 0x44634404f8022 0x22f419d885680a7 0x1df421085a30b4a) (w 0xa2c02286cb0f3a 0x13c1fb805304fe 0x19d43c88795004e 0x1ec2013c32903be)))))) (q (q (q (q (q (w 0x1b2c13f87f511ca 0x19a46358c69123a 0x13f435e820f186e 0xca40088791004e) (w 0x39422a847c804f 0x2ac0c980230066 0xcd4198827f062e 0x48404881d30022)) (q (w 0x1160048c3900d6 0x2bd40228035107d 0x584008891d013e 0x2440e981210362) (w 0x24448a8187041e 0x182c28e4035804e 0x1604472873f0aee 0x9045fe827f0072))) (q (q (w 0x235c61d87c9047e 0x1eec3e0878f05ae 0x5ec0be40458022 0xc6c01c873f0066) (w 0x1eec3c787c1008a 0xca400880350f7e 0x6c40b08141122a 0x9c04881d30242)) (q (w 0xc5c4648934806b 0xe60088397179a 0x20b4609866f0011 0xe43f583fb15ea) (w 0x1c4435a81410976 0x6c40b08915013e 0x102c211809103a6 0xe6090837308fe)))) (q (q (q (w 0x2f344fe83171191 0x11fc21180391012 0x50448a83730b06 0x74c09081b102c2) (w 0x27c4be40398122 0x2f1c1238719179a 0xe43f48807104a 0x74c0d8814102c2)) (q (w 0x1160908091122a 0xc5c3038581075d 0x2bbc00482210622 0x4c008809f15ea) (w 0x8fc5d589b68013 0x2640880091622 0x241b985830605 0x58401a8329008a))) (q (q (w 0x24540e981b10282 0x2601381210122 0x2b1c01c81830605 0xd419480090f8a) (w 0x1d2a004c0270242 0x2d2c65140278b0e 0xf5c0c540358776 0x169445e835100da)) (q (w 0xa2c04e40398b46 0x26dc60b827f0072 0x31c61b8659006a 0x1c194889d084a) (w 0x1d40ae81d30132 0xd608e84b9012a 0x8140c6856f0f85 0xa2c16b827b062e))))) (q (q (q (q (w 0x4404e8c370cb2 0x12e403a815d03a6 0x622022c0c7023a 0x11401c80a70f66) (w 0x74c0088425018e 0xd408e84b902ba 0xb140c440458012 0x5a401c806d0832)) (q (w 0x163c14a83a48073 0x37406f84ab13ae 0x70c2dc404f81b6 0xe42288453031a) (w 0xca40e9804f01aa 0xe608e847902ba 0x11401c8c6b0139 0x260048011006a))) (q (q (w 0x125201ac38d007d 0x2b45d885f9046e 0x1f345ca86848073 0xca408980110e7e) (w 0x2201fc0090932 0x4a201fc03f01ce 0x1160e988e3089e 0x112c01f842d035d)) (q (w 0x44c0058025008a 0x74c01a80090932 0x44c032808d000a 0xd201fc0090932) (w 0x23400281d308de 0xd624c811300ca 0xca40e98039007d 0x44c032808d000a)))) (q (q (q (w 0x2600480350932 0x22b419980430881 0x30dc32c86710cee 0xe62d2882c806b) (w 0xfe23e892508fd 0x440d980c5086d 0x20543d4831e808b 0xca43f588090f8e)) (q (w 0x13e0088a4d00e2 0x12142808aad06e9 0x1fac38886b5009e 0xca43e388150f52) (w 0x2024526801100e2 0xca41718ac2809f 0x6cc0088c0f02c2 0x288401981c70ed6))) (q (q (w 0x14e5508a4d021e 0x15e412820f080d 0x1fac2d380f906b5 0x14c20980570e1e) (w 0x1ea460781611012 0x1dac19487c7102a 0x1c45508a21038e 0x14e52681b30022)) (q (w 0x834197828109d9 0x1a0c16f8309040e 0x30dc33486710cee 0xb7c106804e80b3) (w 0xca43e38c370cd2 0x1f1c40a8059149a 0x126407480410652 0x293451081c70ed6))))))) (q (q (q (q (q (q (w 0xacc163869e809f 0x169c2de40599692 0x32cc20b869f0bfa 0x2343e3804f004a) (w 0x19402c849901d2 0xca402986fb02be 0x71c3b58a4d0366 0x136a027caa11442)) (q (w 0x32cc20b40599a5e 0x57c0328499011a 0x71c3b580530df6 0x29340d98aa11442) (w 0x194046804f00b2 0x71c3b580530df6 0x29340d98aa11442 0x29422c85e8809f))) (q (q (w 0x42434f818d07b2 0x3a029c15d01b6 0x32dc2d282cb0472 0x4da02cc269014a) (w 0x20b402980590d56 0x30dc2da827f0516 0x2dc08485c100ea 0x1dac19487c7009e)) (q (w 0x29345508a21038e 0x13e0d988150f52 0x14e31f8abd0c65 0x1664c683f70d11) (w 0x1dba02dc0ff1319 0x166401c405d8282 0xe613f85e70a7a 0x162c541804d102d)))) (q (q (q (w 0x14a430188250c0a 0xb6c16f85ab01d2 0x13dc36a8c370cd2 0x178c2e184870ff6) (w 0x83c4e28824809b 0x88c1c083f70fd6 0x171c3e7882d009a 0x309418b80390bc6)) (q (w 0x121c24683350ff6 0x1bf433b88150f52 0xe7a01cc4810ce2 0x19bc5f4404d867e) (w 0x23842a9851080cb 0x304403406b8c92 0x105457d408d8f36 0x1ab427584668123))) (q (q (w 0x2c7a04cc8510c3e 0x1de2051ca970c26 0xdf400c80430796 0x18fc3588afb0d5e) (w 0x1e6c4018711138e 0x1e4c1f640a5944e 0x641f28afb0fca 0x119c31f86b10086)) (q (w 0x664e387110d5e 0xdf411486470c1d 0x1c4457d86af09e2 0x645ee89c6814f) (w 0x2ae1ce82528033 0x1fc0cf804b0c71 0xf2c1fc8b51055a 0x2bec07e88790d5a))))) (q (q (q (q (w 0x2b650c8c3709ee 0x14f42f5885b1239 0x30607f8b5e816b 0x3ba061c0d30d95) (w 0x233424180f701fa 0x2aa062c0a702a2 0x22cc30780f701fa 0x1e3441887b50826)) (q (w 0x12142438b891096 0x28c40540ab80e2 0x78413e40a38f5a 0xc8c06c40c783c6) (w 0x58c55a40d58bae 0x36621982b10216 0x37628680ef0d9d 0x1d1206fcc8d1041))) (q (q (w 0x3965f58195187e 0x19b400085e50ed5 0x18ec45b86370dc2 0x9440ca8c3f110a) (w 0x13fc3b340018a42 0x2052073c8210f9a 0x43637285130236 0x2172089c0890a55)) (q (w 0x3bc367850b0322 0xe6407e84cf149a 0xf9c0d189ab145a 0x44c00880710826) (w 0x65438086b30a42 0x31c38886af0c46 0x46e61b86590112 0x15242e2831910a5)))) (q (q (q (w 0x94c36e82191736 0x476142801b01de 0x32c1d1801d0d91 0x9f418682a50d1a) (w 0xa14140811d1266 0x25341998153029e 0x203c1fc83f70e8a 0x31c08d88031492)) (q (w 0x1a7434086590112 0x1c4461b86f10c46 0x165429081950e02 0x1ccc129411b87be) (w 0x1f043e381bb072e 0x486388862302aa 0x48402c84d30219 0xf8c07384d107f2))) (q (q (w 0x18fc0aa85b707ee 0x1c44311819f010a 0x94423d8a4c80b3 0x654008807107be) (w 0x33ba073c11302ae 0x27c57a8a0b13de 0xd9c474410d87be 0x1fcc24086cd08fa)) (q (w 0x21943a0831701d2 0x1efc634833104fe 0x4b2090cc370d02 0x48408680711712) (w 0x203c3cd85950a42 0x46c07381951492 0x258c4ab40e581ca 0x1c43af866b0f86)))))) (q (q (q (q (q (w 0x1e4c3f280c5028a 0x18fc074852b00fa 0x14840ca8a711302 0x2ae41e340e78b02) (w 0x104c58280f71652 0x1f404188df00e2 0x14ac35a86f100ea 0x55c3888701131a)) (q (w 0x39e07280e70aca 0xa8c2538b9f18d1 0x14ac31283c50552 0x1f943c987eb186e) (w 0x2904594410d81ca 0x1acc03a88df00e2 0x4340ab87010a56 0x203443740e781ce))) (q (q (w 0x4364e285611562 0xc6c11182490335 0x31a4588891d01f6 0x1eec4c6852b0ca2) (w 0x1f943c98a710fd6 0x46e61b8669032a 0x258a090c9a30a55 0x2a0c3e186050cd6)) (q (w 0x108c17785248253 0xd4414988e48263 0x5bc4f78a8317d2 0x1b0c28341318262) (w 0x1d7c5dc84d51922 0x65453880e70002 0x2bd4032400181ca 0x27c16c80011416)))) (q (q (q (w 0x9443f588870e4a 0x4c424080e501ce 0x9443f588870e4a 0x1972000c0e501ce) (w 0x4c61558065894e 0x2ba45e680f7057a 0x4038898d0a56 0x654538879305b2)) (q (w 0x39407382510fd6 0x1b3446480708003 0x3094432831701fe 0x39c00087bb180e) (w 0x1834474400181ca 0x154454941338d9a 0x1f0c5b78020826f 0x24c0f489b88043))) (q (q (w 0x28e441e83f314a6 0x271410f855908d2 0x296451d413986da 0x26e04d8070828b) (w 0x168c4b582931129 0x4dc51d858b14a6 0x13544de8770826f 0xfc41c984bb08c2)) (q (w 0x263445980750d66 0x1c40ab852b0e02 0x40ca81390136 0x91c0f9415181ce) (w 0xd4436683170cfa 0x19bc5ed8a5304fe 0x5443358a0b112a 0x55c04d813706c6))))) (q (q (q (q (w 0x419e81950272 0x2ec098400181ce 0xcaa04dc98d057a 0x600080e7832a) (w 0x196413b827f19fd 0x26e41028c37048e 0x203a086c10d1012 0x4c65c485811496)) (q (w 0xfcc10280751265 0x26143a041378a76 0x1c4443c86b50156 0x4340388131186e) (w 0x1f8c4078803032a 0x242086c0e50002 0x43409c80711712 0x43f1880f032a))) (q (q (w 0x81405a400181ca 0x27144dc8b0b0902 0x32e41c1846c816b 0x396407879b1712) (w 0x335a000c00101cd 0x6fc000410d832a 0x27f408989348003 0x5b209cc0010263)) (q (w 0x229c0b9843b089e 0x54618b81d708f2 0x1f446f80c500e1 0xf7c290852b00ea) (w 0x1eb440c80c582ae 0x5664e2807082ab 0x5520aec481090e 0x55609c800118d6)))) (q (q (q (w 0x40afcc6b1015 0x13d20aac1bf02aa 0x14ac4c6807501fe 0x2c0c3a287ec82d3) (w 0x286c59286ca82db 0x26c28b4171807a 0x5c44168ae9179a 0xb6429087ad1606)) (q (w 0x4e40aa800118d6 0x25fa04dc00102be 0x4024415591a2 0x1f320b8c09b0272) (w 0x16c0aa416982d2 0x5c40b4812100e2 0x40af809b0272 0x9c446b4001837e))) (q (q (w 0x132461d8141033e 0x255c303844d062e 0x16044c0851106a2 0x461b8879103e) (w 0x26e204873480b7 0x1852090c7450fe1 0x171c42e41398112 0x32c367850b173e)) (q (w 0x102c365801305ba 0x252467184e11536 0x14840a08153029e 0x20643d681950aca) (w 0x409c874501a6 0x16c63f83fb00b6 0x4b202dc05b126a 0x22461b8659018e))))))))) (q (q (q (q (q (q (q (q (w 0x138c000412d890e 0x18420b4c05b0273 0xf9431f808505ba 0x1e9c44641718d62) (w 0x4b61fd812c82e7 0x1a64479817300e2 0x16c63f80010a42 0x4e449a416982d2)) (q (w 0xd7202dc05b02d2 0x4e602a83b10b02 0x30a0b4c05b0002 0x18520b9c0551686) (w 0x5a40b9828b1846 0x26202dc00100b6 0x6fc02d409981fe 0x5a626d808e80b7))) (q (q (w 0x185461d80891771 0x14442a785a504fe 0xfec4a441738002 0x13ba0bbc1950e8a) (w 0x13840b981771772 0x19920b9c1bf0002 0x5e60b284c90dd2 0x1f343b882a70f5d)) (q (w 0x207c33289cc82f7 0x16c0b980011506 0x61e3d9860482fb 0x207c4e688c5089a) (w 0x5cc02d800102fa 0x20b408e893282e7 0x54c0a7828b1032 0xfe430a80c707ee)))) (q (q (q (w 0x1484044874509f6 0x20ec49a8c370cb2 0x4760df817300b6 0x5042bd89b51799) (w 0x10a41c987e10ad6 0xd8c2888351174e 0x20c43ff8cad026e 0x1bbc3e88c370cb2)) (q (w 0x1c0437080551436 0xfba0b9c05b0002 0x1c20becb0b0aa2 0xa9c30f817d1456) (w 0x5ce0b987cd09ee 0x1544dc87d103d1 0xe0c0ce417d9436 0x121c20a88288313))) (q (q (w 0x5cc0c5c6710d7e 0x408e817d00e2 0x271405a8182831b 0x63e0c58070816b) (w 0x4740b9818d016a 0x63663580c282e7 0x5cc00080551436 0xd7c2354191823a)) (q (w 0x1dbc348840b090a 0x5c0a082dd19c6 0x3fc060850f14fe 0x188c3da87cd02f6) (w 0x13dc30f87110d5e 0x1f22060cc370c4a 0x13dc243809902aa 0x259403881910182))))) (q (q (q (q (w 0xf7c000852102e6 0x153c29a4099823a 0x338c2148351100a 0x6fc04c40c182c6) (w 0x30640f80c08133 0x22410e8a290869 0x4762168aa50a22 0x2cac3b884e11415)) (q (w 0x27bc3a2816f0286 0x65431080010132 0x1bba0aac83b0fe2 0x55402a87f91436) (w 0x2baa0aac0990002 0x39a0b7c6710cee 0x474000415582aa 0x2f320b9c09900b6))) (q (q (w 0x1fac4a3817b9772 0x16c0ca81730323 0x133c678850682e7 0x206c0ed86bf0232) (w 0x5cc08e8cab0ce2 0x42168a5500b6 0x148409641198132 0x16c0ca8191023b)) (q (w 0x46408e807082e7 0x19bc392411d82aa 0x282c08e8be90812 0x1c40b984e115ea) (w 0x404c81550232 0x91c145867c8233 0x1fac4a38bb90fda 0x118a08ec19502ee)))) (q (q (q (w 0x287c354817383da 0x295408e842d09c2 0x4b449a411d885a 0x4290811d00e2) (w 0x4640aa809900b6 0x1b6c4334119837e 0x46608c80e6823b 0x62202ec05d0c7d)) (q (w 0x1b1c4338aeb088e 0x19dc37e83cb01be 0x121c256867115f6 0x464000817d00e2) (w 0x25fc416412d82aa 0x78468f87ac82ab 0xc406c8d2a82fb 0x6540968ceb187e))) (q (q (w 0x408c80550132 0x31ac41a400181ce 0x31c27c8b9a8133 0x202206cc19f0666) (w 0x1d140bd41198ac6 0x1c44311892e825b 0x2a406887aa82f7 0x626421860481a3)) (q (w 0x1c4f087cb083a 0x22720c8c47901a2 0x2e145c040d181a2 0x2664123882f0af6) (w 0x6440688007160e 0x188c0bd894d01d2 0x2e22068c2510e22 0x188c0ca80191092)))))) (q (q (q (q (q (w 0x2ae420840198e22 0x13c4209807d06fa 0x1bcc38886af0a56 0x1f8a0bdcafb09ee) (w 0x5ec3cd8807015a 0x1ad431181950156 0x13dc37985a90e22 0x1c400c80f701fa)) (q (w 0x406882510002 0x1eec5ea80588033 0x1ad437080190f7e 0x165412887110e02) (w 0x16b410880be8033 0xa14123893307f2 0x1dac3b887650502 0x54c1fb80c70c2a))) (q (q (w 0x1d1404489010286 0x19c437e8001032a 0x4b2055cc370cb2 0x2fe0ca87eb128e) (w 0x204c2ca80ab8156 0x20c45db8b9a81a3 0x7406782531042 0xe4c1de86c9000a)) (q (w 0x54c0a786150996 0x13ec3a280890282 0x1bcc55c87110d3a 0x254c47c412d89ee) (w 0x1fac3f482470a12 0x102c27b86f3025a 0x204c06884e1139a 0x3460008019103e)))) (q (q (q (w 0x102c2d785c30311 0x2f0405584e1139a 0x204c27b86f301a2 0x16540008019103e) (w 0x1ad40ab80588033 0x46c3f140598e22 0x202404484a88157 0x2ac16c8059100e)) (q (w 0x438086e105b2 0xe6c07a857e80b3 0xc6418d820b0426 0xcc416d850910ca) (w 0x1da43b587590eca 0x13dc30f86710cee 0x61a055c16f054e 0x273420585b30b86))) (q (q (w 0x1d7a068c4f70de6 0x5bc06884e10156 0x1b8402c881f054e 0x400c88130e02) (w 0x258435340198b2a 0x159c399824280b3 0x263429580151186 0x233403a86e11482)) (q (w 0x14ac28480ab8e02 0x203c415883102ae 0x1242068c5950002 0x46e0028b67120a) (w 0x24c4488b5d0c29 0x1c44311811b00ea 0x6400080d1019e 0x2ac4fa412d9026))))) (q (q (q (q (w 0x1efc5ea87c71782 0x16540008195025a 0xf12055c8130032 0x4b661b8625054e) (w 0x52428485e30771 0x120401c812d100e 0x3a407f874100e2 0x219436a86f304fe)) (q (w 0x34415384f718d2 0x2ac40980190002 0x20c465688c28157 0x50c69984ca81a3) (w 0x134112412d8282 0xfd436c869506a6 0x1d4023825300f2 0x18fc0cf80fd01ee))) (q (q (w 0xe4c02c8071025a 0x208425683df0b2a 0x1b5438886230f6a 0x20c428480d109ee) (w 0x13640f80011056 0x75c071803717c9 0x1d3c205816b0cd6 0x121c245858d08ca)) (q (w 0x1c4288882f06a6 0x24c41b83f30dbe 0x1c204872f10f6 0x19c40ca87c7019e) (w 0x274203cc7110d5e 0x34606789ed0902 0x2f0423b840b139d 0x68407480d10306)))) (q (q (q (w 0xd3c43883f300ea 0x1c4431186710282 0x33a068c4f70de6 0xaa40834149922a) (w 0x258a0b5c7af0382 0x1d74270860112d6 0x159c124857b02d6 0x1d40a48bc11186)) (q (w 0x18fc0cf80e9002a 0x19c433b845f01a2 0x30dc31287110c46 0x1e603c818f0c5a) (w 0x28145d380cf0f21 0x1640388829099e 0x15440f80790726 0x1bb203cc6710d7e))) (q (q (w 0xe4c2b3856b0492 0x3d4038857b00b2 0x6c11185a30072 0xc6c04888651456) (w 0xcc416d827f0632 0x1b8403c82a718d2 0x13dc38086770c3e 0x13440f80010ce2)) (q (w 0x6600c88130156 0x4c2026c7451269 0xb641d740598032 0x121c4bf80a280f3) (w 0x33c10080710b52 0x1f22051c4f70de6 0x200c30b40ab98d6 0x67a068c15709f2))))))) (q (q (q (q (q (q (w 0x6c11180d104e6 0x219418c831b03c2 0xa9c634833105b6 0x19dc04c80a30156) (w 0x187c38886230ce2 0x6402c800109ee 0x4b4611819e80b3 0x1c44311883b0762)) (q (w 0x2b145ce80d88147 0x19dc0ca80cf0026 0x196438886230ce2 0x41d78819186e) (w 0x6402c80a318d6 0x31a2051c0591646 0x13142058bb704ae 0x230c2b483930792))) (q (q (w 0x6d4670850909c2 0x1b843d68827105a 0x40ca8c6b0e02 0x4c6635882681eb) (w 0x3d2024cc6b0091 0x6602c80190146 0x1f7a02cc2a71305 0xc1c63740a38882)) (q (w 0x187437386f91886 0x13dc37983190636 0x89c11183b281eb 0x14246128c6901ea) (w 0x1424123889e82d7 0x1dac3b487590eca 0x1ca45908b4c830f 0x6265f580d50812)))) (q (q (q (w 0x22406c83191899 0x64632c80cf0026 0x134c24683f70375 0x6445ea88650122) (w 0x200c3cd815307f2 0x188c3388677186e 0x1ca20c8c1570e22 0x33c08d84090126)) (q (w 0x82c16d419d901e 0xc6418480fb01a2 0x31a4198886504aa 0x19c433b81570f36) (w 0x29c2068c4f70c3e 0x6540c48191033a 0x203c40380d117aa 0xd242fa418982ae))) (q (q (w 0x1c42df81bb1376 0x121c2468493148a 0x13e40c4880b1236 0x1e6c06780050026) (w 0x201c0688bd51006 0x640008157101e 0x1cd42ad86de800b 0x2bd45058b2b0812)) (q (w 0xc6c01a40d189c2 0x32b416b828b0632 0xfec3f883b11042 0x109c0688835029e) (w 0x20ac096877119c6 0x242068c1430282 0x63a096c0cf1672 0x64000812d081a))))) (q (q (q (q (w 0x400c800501a2 0x2a44398b92800b 0x2b54305899b13da 0x3461b086de8153) (w 0x2a40c4c7a7069a 0x38c01b40a98242 0x75c1bc83511656 0x1dc41bd8af51416)) (q (w 0x22cc0db84cf0c1e 0x1d54129899f07e6 0x1d403e87f10e6a 0x102400a80f101ee) (w 0x1c431f852b0e8a 0x203c3da88210152 0x3441f940a98132 0x28429580750242))) (q (q (w 0xa743aa816f0ee2 0x18fc07f8071101e 0x66a068c0a90f9a 0x31a403f8291051e) (w 0xd8443b835081c7 0x103a01fc0e9007e 0x38c3f8803f195a 0x1c405080d1106a)) (q (w 0x3ec03a87710eaa 0x5bc14e865901fe 0x1f3461b863f0a56 0x1ed4415880f0152) (w 0x1400c80011042 0xc6c05d80a2807f 0x2f34574807d0632 0x1f943c9819f048e)))) (q (q (q (w 0x1d1431187e90fd6 0x28612887110c7e 0x22841f98387105d 0x2a603a80a38b02) (w 0x1d4054811b019d 0x2843888623033e 0x134050c00101ce 0x16e2054c005007e)) (q (w 0x11941a8840b0baa 0x28941f9835306ca 0x1abc0a48071090e 0x522068c0cf0e22) (w 0x1c44311819f00ea 0xa7c574815481c7 0x38c0388ac3090e 0x1d4067800701a2))) (q (q (w 0x2a43888623033e 0x400c803f0142 0x2840244007800a 0x1400380a9007e) (w 0x1d1409687f0800f 0x10b410b8172807f 0x34da024c7f900aa 0x129c5748bcd0cba)) (q (w 0x4b43da88310143 0x3dc3888623033e 0x4e402480710c7e 0x132054c03f05b2) (w 0x28441640498092 0xfc6118c6b0f5a 0x67c024807101ee 0x2a4388863f0c46)))))) (q (q (q (q (q (w 0x1400c800105b2 0x10340384001800e 0x24201fc7cd01fe 0x1c4287804991a2) (w 0xfc3888623081a 0x1c00080050c7e 0x1940cf40018032 0xad441c40058556)) (q (w 0x663eb8070800f 0xfe06a84a31655 0x2026c5e5033d 0xbe42e44001837e) (w 0x241c0858ca9026a 0xc4695816301b6 0x194c61f8ceb0366 0x2464649406580aa))) (q (q (w 0x2a62fd80008143 0x1c9c47f80a113ad 0xe9429b8bee8143 0x3462a687270cde) (w 0x252a071c5d906a1 0x206403b40fb8152 0x27f458187ed0f5a 0x1d0c267815080ef)) (q (w 0x14c48180e90ebe 0x29c44c6816f053a 0x27f40ca807707f6 0x1de145843e80a7) (w 0x2ebc13287c303b1 0x2fa403b807513be 0x154c0ca83fb14e2 0x5b400080a90aaa)))) (q (q (q (w 0x2b745d880fb0152 0x14c5c68cf7022e 0x1de00080a901f6 0x22cc3cb84ff014d) (w 0x14844fe87110c46 0x1c427b86f30b52 0x1de0548077014f 0x3fe1fd8b030e89)) (q (w 0x1f0c12f8ba917d1 0x19ec2e68a2f0ebe 0x15542a989fd01fe 0x2a400085ed0902) (w 0x5ec4fe40ff80ee 0x1bcc07e80f70b52 0x3fc03884f7014a 0x1de05480770902))) (q (q (w 0x123c129860f0a0d 0x18d4361884901d6 0x19dc33f807d0106 0x1e4c5388743087e) (w 0x100c14588810fca 0x5b403ec19507f6 0x2a4000811713fa 0x176445383510786)) (q (w 0x1de00080770be6 0x2a403b80531719 0x100403e405381f6 0x128405489fd02da) (w 0x2a4053800100a6 0x1de148833480a7 0x173467380271059 0xb64290809f0c92))))) (q (q (q (q (w 0x2e9445540838fda 0x1c445984cf0c92 0xf60ab803d0106 0x27c32484a100f9) (w 0x2bd446c407d8802 0x133c26a8a030ebe 0xfec03e80711166 0x173c5b189fd007a)) (q (w 0x1f619188d8807b 0x120425080cd0ea1 0x20e3ec809f0c92 0x128418b81270e85) (w 0x6404f8649153e 0x27f40ab808307f6 0x2a4029803d171a 0x1b840b540198002))) (q (q (w 0x1f943c987eb0e02 0xf600085e10fd2 0x14e2ca82510226 0x133c041c7b90c91) (w 0xce4052c0711166 0x14e000801900a6 0x1784128816b1011 0x201c401879b0b2a)) (q (w 0x6400087010dc2 0x139456740a780a6 0x188c44282fd1152 0x3c438880890e8e) (w 0x173c19c8071011a 0x53c220408d8fc6 0x47c39e40a982a6 0x14c053808c819b)))) (q (q (q (w 0x1a82029c0010032 0x2e7407586ff0636 0x19dc45287431816 0x1e4c338898d0a56) (w 0x408987e50fda 0xd5c278408d80a6 0x3bc10c84831276 0x1344023801501ee)) (q (w 0x30544c6852b119a 0x16a455c81571166 0x13dc35786b50de6 0x23403884130e22) (w 0x14c4fe80530032 0x9c2e68648802b 0xbec29681228033 0x2a7c385857b062e))) (q (q (w 0x27c08987ed015e 0x14c00080a5142e 0x39c02989fd002a 0x9e1d585cc802b) (w 0x282029c72711a9 0x31d430a408d81a2 0x1732050c0010112 0x284046805f199e)) (q (w 0x2ebc14c408d8002 0x330c1db890c8143 0x34c56e8cf70d96 0x17b42c38678814b) (w 0x15bc28840a78b9a 0x17e405282e905d6 0x1bc1ee40af95e6 0x173428885870756)))))))) (q (q (q (q (q (w 0x252c1fd80af093a 0x2be00080150a6e 0x29c28883fb0149 0x5405785530aaa) (w 0x7645d640a58002 0x284365817900ce 0xfec0698511151e 0x17fc50a88a51296)) (q (w 0x40ca85530a22 0x19e04680a5002a 0x13844a4804d0ed9 0x76400f40a1832a) (w 0x1bc2c88607064a 0x1274176401f8bfe 0xfec00f8cc280df 0x14dc03785111296))) (q (q (w 0x22940528a1500ce 0x2340008015032a 0x1d4c29189dc803f 0xbf41d583b701d2) (w 0x12f44a4885902e2 0x65406987ad1032 0x403887450282 0x7c046801507f6)) (q (w 0x13841d685fe80cf 0x252442c84f30bba 0xfec0a080d3097a 0x7c0338745032a) (w 0x7e04680150002 0x144412e8cf717d1 0x19e2a98555014e 0x9e46d8027174d)))) (q (q (q (w 0x1e541db8a1504c1 0x19c1438537004e 0x144424e8782804f 0x2fa2013c067004e) (w 0x18f42c986070b22 0x28543f685110bfe 0x2fa2013c027150e 0x1c144628aef142a)) (q (w 0x106c30286070bb6 0x302c18b8bb909c2 0x1fb401386710cee 0x54000808d003e) (w 0xeac479806a803f 0x9e50a8a1704c2 0x144450188c711b9 0x19e00085cf16c6))) (q (q (w 0xd1451e83fb0141 0x9c2e7808900ce 0x7c00083a90002 0x2ee435b4027802a) (w 0x48a033c4cf09c2 0xc5c2bd85370a7a 0x280c54f874b17d2 0x2d8c240828b00ce)) (q (w 0xea43f685cf00d6 0x54000801f004e 0x1da4480804c803f 0xc640c34027832a) (w 0x2bac37082850502 0x19dc3808615184a 0xc542ca84e10ce2 0x211420d88e8809b))))) (q (q (w 0xd0426b4067862e 0x120435d85f117a6 0x7423e80ef020e 0x132c1c986c906a6) (w 0x3a41428281018e 0x5040a18153029e 0xfdc33b869d0cb2 0x30dc3a284fb0c2a)) (w 0x117c02686710e22 0x13604482d9095a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,1805962143481282566),(2,47522213177718800906936527760017014802),(3,4442382558280656124883383011762198),(4,118208171581585),(6,98967590600843),(7,98967590600851),(8,1761313),(10,119860592115743),(12,1121525514597228658),(15,1040444775901429791),(16,72846304022958839898226845),(18,14161666199),(19,8486204891525504294926),(21,1058472920454586482),(22,132505983500321),(23,136903090692231),(24,113811735502881),(26,2089335792901785870324277591629842),(27,6752269527285920596103),(28,70726625077493881668821024),(30,579425459220762343733704523807),(31,74962293205191017804791922),(34,65894242384129611611045921),(36,9150548930943873630240),(38,4888630233094745395172342608691231),(39,15704342561),(40,1040418382992457758),(41,9187564043223226974375),(42,14698537099),(43,1053968764360278071),(44,170432020668471),(45,136355214319647),(46,8080070268882895757334),(47,136905372663886),(48,113813211979915),(50,8117553794562332540961),(51,75264524637602518370402365),(52,66497856833787026402918539),(56,1753174),(57,1121528812863610958),(59,175929444081696),(60,1080990368230989856),(61,166031557738513),(62,9187329823606205292658),(65,1121517268125794418),(71,8670960626971927199878),(72,8120893472),(76,136355548954656),(77,136349106503712),(78,131952066846832),(79,995415378846400626),(80,72543703624108223297216526),(81,9150670557278186889358),(84,31133529438102815655583771),(85,131953609588768),(86,2332732150294427396269865938714655),(90,8523364149785365782643),(95,8634004053786450198559),(96,5030634338628096507425728280813683),(97,1080984316354281584),(98,571990864304212291009181384735),(99,20267163662),(100,66528037625943),(101,1823976541990764550),(102,8486470661088258187378),(103,126456119214201),(104,136905372786833),(106,1085496714960543858),(107,1121528809910419486),(108,6491118875394148590814662274170886),(110,34458297014635613919461382),(111,206724829847640),(113,136905641001160),(114,62478746379249369519013880353079566380),(115,1490975),(119,1841990940500246534),(121,8855256894083166822423),(122,60150000983179944355988461608275083298),(134,113254932422687),(136,131951998795806),(140,12766200861177051693138),(142,2454448891441507397896975407218722),(148,614091105789544537096069496947),(149,10200817688),(152,131956831207456),(153,8892371078406556500017),(155,1360214094952054891),(157,1012721393541430119660534218762),(162,1053963823470993606),(163,4828538781645542729975934756489436183503577106),(165,9187473964635891630194),(166,113260301787169),(172,127008090218582),(173,8671010164365583343730),(174,127007485534297),(175,131956025802784),(179,3225284457851676931608030721875986),(180,71032472508619935760752774),(181,7342529416892083051269772156354592),(187,1080949677777747999),(190,166042362265635),(192,12214255649),(193,119309226369078),(194,1121523864255914168),(196,614091105900292572029304561778),(197,8120885280),(198,1080984316354281504),(199,14362288160),(204,1121528814138777714),(207,1288047087694594062),(210,120410818969754),(211,131951865233440),(212,136905372786854),(218,131951999811696),(220,1824012830304206920),(222,93700606493217119196282935),(226,16175161376),(229,1049465171377447046),(238,8120893513),(239,80273610948643),(246,98416089710726),(247,14905419600110310195234),(255,16107307120),(257,194621209362531),(260,10604380190),(266,10847144912192706764806),(270,8634067138824910782578),(279,9187559539076192723097),(285,136355549880457),(286,8892371075658583056529),(294,11544125578),(295,1035927979517337616),(297,1751918947952836614),(299,490934144315301922),(300,128452353101016640017219596),(301,55315034689386229911437448),(302,15772385453),(303,1098991022443438237),(304,129206173728936),(321,393241),(326,9187564037178060767346),(331,1117024664486879398),(343,8892109854235006476424),(344,100617327632498),(345,100067639189650),(347,129206509478026),(351,1769933346462318598),(358,7969808679346279465096),(363,7583793184),(366,1841990941372801030),(368,1396146124410241031),(369,450664279633971427570110054536),(370,1116979579207753758),(371,131951865233441),(384,1121523315305160857),(385,1058472920454709362),(391,6368924221690398223423438432845830),(392,3689619060958806884358),(394,1974507),(400,8671010167668145250461),(403,1121517265776509042),(417,75263639108311990523805835),(419,9187514494833447780466),(423,120410953392282),(424,14228750536),(437,1121530462130847858),(440,75264635318065312367788238),(455,69823399002434685054795890),(456,10670751777),(458,1035947225468428422),(466,9187564043223227007144),(486,126454307012641),(501,1080992560945954830),(511,1058472916629209118),(514,491568),(516,262161),(518,120410953138290),(525,136903896244412),(527,1121523315238363340),(533,117112149532786),(534,120410953375858),(537,120410684416114),(540,963886882650996851),(544,31133529438102815655477258),(546,13873626949019069382708),(555,15839617196),(562,1540279456911474758),(569,235859405758615),(577,1837523629521952844),(588,716158662482206859),(602,12765664863547799822410),(603,1080990366620844071),(607,856725237389638850569405431838),(608,1751943688038268943),(620,1080990366620844054),(630,30225174861921610354475014),(632,12618090910408166268998),(635,420),(637,43432857034774),(648,14832853192),(653,968386083359498375),(655,1121526064285843656),(663,136902956515442),(667,136904768413877),(672,1824007879146037254),(673,1121528264047124661),(677,1121530461929537689),(686,9187442420194026389618),(687,75264487744112722690883698),(702,136905372827849),(703,247603725516224686323537100806),(706,75264524660099074420359198),(711,1121528812594897041),(713,1121528264315601077),(717,75264524646608067351724184),(720,569517102945257196904988704902),(723,7717969942),(724,1666451723256750181),(730,130869909569822720138559502),(733,16376021106),(734,134154512908402),(736,5866771764703640297614),(741,1675403390463148084),(742,136903762043084),(743,16712114290),(744,136905641074802),(746,16443416690),(750,1121523314298642585),(759,63779392602162),(760,6490618674476051520144899519504390),(765,136905372786720),(767,9187559541275551695048),(772,134155184078957),(778,26390426804238),(779,14315123789751604543522),(780,11142887349704456388622),(782,15089887040847405711394),(784,136350046027809),(785,3514655),(786,3547451),(787,16174653495),(788,3186959),(789,3186967),(792,100065222246432),(796,463918595677175822),(799,17594266632214),(800,14499591230488700059682),(801,14794739135668052885538),(802,3187043),(806,1080963973845483571),(807,972895731106365554),(809,10604380193),(810,9150670557278186832060),(812,3547439),(813,911198831170329092483483123760),(815,111611974221965),(816,120410080534685),(817,1121516718302879858),(820,3547447),(821,132504574402717),(823,132506654679185),(824,413),(825,13208332681419566997559),(826,80273610948709),(833,3691397142),(835,3285347),(841,103916265373852),(843,116010692018355),(844,15772377293),(845,3481935),(846,3514703),(849,91283050001858954801897520),(850,711649014735487006),(855,3514711),(856,17594266599438),(857,3416411),(858,3514715),(862,1035908187906162790),(866,4026941466),(867,8121122904),(868,1504245711217672223),(869,1080944184179867760),(870,117110606110834),(872,1612415116274950179),(874,3449191),(875,3481959),(877,277330306866150144393750085666),(880,3416427),(881,3481963),(887,1116972981198831736),(888,3416435),(889,3449203),(891,9187564036628237844594),(893,1053922586415644778),(895,335904),(896,416),(897,136903291977842),(901,1121517265575280754),(902,126453501706273),(904,428),(905,424),(906,3355787290),(907,129206509101195),(909,136349106503713),(912,21475098653),(915,136905372786861),(924,846849518089030855946956030024),(925,1121514518406955189),(928,132502963298392),(930,43432857034778),(937,136903761952921),(941,1121516168345714802),(944,517972787932512298),(945,827016490278240978391219650574),(965,75263639076759851607670918),(968,819735405792378934),(985,1548320),(987,136349911810081),(990,9039972078437486870642),(993,14832697501),(1002,120410617757896),(1015,131951999451169),(1020,120408805367922),(1023,986405980031524979),(1024,11438062316066542846002),(1033,136355617005683),(1037,986406526230118514),(1039,1117025213437550707),(1049,9187446939189165613191),(1053,136355549659256),(1056,1121499673657581682),(1058,126454307012669),(1073,131951999713310),(1075,8121024600),(1076,136904969732210),(1078,14563377184),(1082,115460935925874),(1084,3547423),(1093,113812742332561),(1097,75264266383184937822576844),(1099,166033436835854),(1100,8154168029843490455692),(1101,16375980203),(1104,16175161576),(1105,7181140018),(1108,1121508469750571122),(1109,16711827570),(1110,3221569574),(1111,136904768463029),(1114,120410416455834),(1116,1058466873409265803),(1121,58830449360938),(1129,1121528814138654798),(1130,98967590600871),(1131,4026875930),(1132,1121495274805854322),(1134,16711565426),(1138,16174915760),(1139,1121515066552057970),(1140,1085484071852146845),(1142,1085495068377948360),(1143,8633787858466026315806),(1144,9187473961886441472114),(1145,127008157302898),(1148,517973337956999210),(1156,9187460451637516640371),(1161,132502963200105),(1163,136351858475181),(1165,66528037625944),(1166,170432020275238),(1176,199018853261410),(1177,166033436753934),(1178,131955220398112),(1179,7563957791726800871560),(1180,131955221053470),(1181,131956832059494),(1192,127006882054278),(1196,127007485845639),(1204,130306021105806),(1205,15839494325),(1206,1414193508939915290),(1210,202317723697256),(1211,127007486189710),(1217,170431214968882),(1218,1450016),(1221,1117025211356913779),(1224,12215091254),(1225,16107307057),(1227,810742502202261534),(1234,120410617782426),(1235,1117025214175707245),(1238,1121528264047395029),(1241,262173),(1243,15772237962),(1247,9150310227519171952656),(1249,1040449175492542598),(1256,1855615545748684832),(1261,16174096433),(1262,16107307040),(1269,15772278989),(1272,14564368498),(1279,1630433364417405007),(1281,136903963025522),(1282,13893189767),(1284,1035945575932575944),(1288,136904701575337),(1290,136904701305001),(1291,136901480063090),(1292,463919145969901590),(1294,1121530463808970968),(1299,517963990832963606),(1301,1396163716932059167),(1304,12618090908207934595091),(1305,1062978719307120844),(1310,1099010266179010764),(1312,13892698187),(1316,119857371365409),(1318,128653464518689),(1320,15532703508297496846374),(1326,56630150881291),(1327,1396163716931960851),(1334,136905036890226),(1339,9187564045973415370897),(1341,136904768422002),(1345,132506655056073),(1347,136904701567177),(1356,21475762236),(1363,1062978718233239690),(1375,120960977158219),(1376,11142887349698013937678),(1377,981902378457514098),(1380,136905372819687),(1381,990912328974811250),(1382,127558852460712),(1384,136904768807128),(1385,1117024664486740134),(1387,172630506700850),(1389,136904701501641),(1391,1044962121707339982),(1393,113812943659143),(1394,1121525511442636914),(1396,7181058074),(1399,129207381631133),(1400,8855405529915917942896),(1402,120958427046002),(1403,65288746528717261354746001),(1404,16175161449),(1405,6174736416),(1407,1121528809977520273),(1408,8117553798412234236019),(1409,1080983764852793371),(1412,129206509478086),(1414,1035947225669820618),(1415,136903493566578),(1416,63225609928730),(1418,932356186828841099),(1425,15772377295),(1426,15772278923),(1427,127007486197961),(1428,12765664862997775466522),(1429,1116991675178483832),(1433,13355924648408021327914),(1442,136354006221005),(1443,131952066560054),(1448,12618036865563303231567),(1457,1121530463137489065),(1459,113812943519879),(1460,75264635367604908268863694),(1462,78621994049578),(1463,1085487371528036553),(1465,136903694680245),(1467,129754990026866),(1468,8486322015906839584791),(1470,1121528813132128461),(1479,6715331001493094449206),(1480,100065222451254),(1482,9150404803113427607606),(1485,1747451634491203618),(1486,21475270688),(1487,1819509228529131554),(1489,70729761325728686972256298),(1504,8634112154473641828406),(1505,6494015110253986848910),(1507,63229099696154),(1508,945853786403782744),(1509,8892141388778314014750),(1510,7181139994),(1519,170432020275222),(1523,11207573546),(1529,1360145918250639408),(1534,128655074705451),(1537,1117019163639873575),(1539,113260167282720),(1543,5903674260600472608903),(1546,12765664862997775466527),(1554,491552),(1555,1058466873409659027),(1556,1040449175492542607),(1559,1121530463808970936),(1560,129206509478058),(1562,132506654941360),(1563,432),(1565,4026925088),(1567,10604478497),(1570,14765433011),(1571,75264229273503114548084790),(1573,15839207605),(1576,170427993702441),(1580,503637843795665278203456558679590902759458),(1584,136905372278929),(1588,393248),(1589,925728),(1596,136903694655641),(1607,1360120625791983630),(1609,1121528813870317752),(1615,7637672708777528352904),(1616,614091105273031192835504939157),(1620,8117382631936224346265),(1622,136355146301483),(1626,10470162465),(1627,55616380669045303061651592),(1628,206716307046487),(1632,75263491412736369298186390),(1633,1080962878159519856),(1634,113260167282721),(1648,131957099724843),(1649,120410617389210),(1650,1117024663345430617),(1653,10604445729),(1658,126454441230369),(1672,127005875380393),(1676,109416420733248415315361820),(1679,166033839439910),(1682,129206508986507),(1685,711649014735487009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x138457d87650905 0x854499406b899e 0x132c1c98639104a 0x4ec15f864b00d6) (w 0x53c07e82850da2 0x19640a0814302a6 0x18541fb86230daa 0x13dc61b874509f6)) (q (w 0xc5402680710e22 0x2b2026c2d90112 0x2afc31c406f8906 0x7c0268014811b) (w 0x9e2708026809b 0x20643a880ed0be1 0x185414582850502 0x2243a284fb018e))) (q (q (w 0x30dc33b8659045e 0x7c02680010ce2 0xb7440c806e814b 0x1ac40cf83fb01fa) (w 0x29e388862307ee 0xfec40c83f700dd 0x29c042807f01de 0x1c4435783591462)) (q (w 0x13dc36a86d11276 0x7c02680a500e2 0x165418a803c809b 0xf600f804d126a) (w 0x5041c980a10995 0x188c1fd819f0ec6 0x2da2026c7110d3a 0x1be21685cf0cc6)))) (q (q (q (w 0x3a4092878b000d 0x133440d89a50726 0x1b22003c42d032a 0x137c1a98acb0726) (w 0x30c578883308fe 0x1a6c037817702ca 0x1c0a0819f0c76 0x10b4066834707f6)) (q (w 0xbec53d40078112 0xa3419185570e16 0x9c302821d064e 0x232013c5cf0332) (w 0x1341fb802700d6 0x50c07e86d105ba 0x1d1427d86d50282 0x224003807109ee))) (q (q (w 0x5401e801f0002 0x173c3318370800f 0x1572013c001085a 0x1bdc46c84a505f6) (w 0x2fc50b88ab15fe 0x1c94000819900be 0x5401e80270812 0x1c49a801f000e)) (q (w 0x1a4a00ac0e7000f 0x11742c485f702fe 0x176420d834f0842 0x2a1c28883510a3e) (w 0x7e34c85cd0d32 0x23ca013c5d10a95 0x225c027403d968a 0x1ae0cb8c8e809b))))) (q (q (q (q (w 0x12037c1e701b9 0x18fc31180bb057a 0x163888ae9179a 0x17bc2b585c30c11) (w 0x1b8426784b10966 0x2c9c288407f8e02 0x1a5c4554085811e 0x1c9c1d2408d91ba)) (q (w 0x28615985ba811f 0x1c2037c10100dd 0x155c1a840a58022 0x2cc01181ca814f) (w 0x19cc52e806e8047 0x154c07185f680df 0x12042448158815b 0xa3c16081ee815f))) (q (q (w 0x179c19884010372 0x1234249833500ee 0x246c33b86fd014a 0x1e043b986710192) (w 0x1e343c287890a7e 0x2fe40980778002 0x194c06a8bcb0b45 0x2fc0e28581187e)) (q (w 0x260a03bc00100ee 0xa9c61b81310cd2 0xe4c594865a817f 0xcb42b985790af6) (w 0x504588896d047e 0xb6c2d481e1028e 0x189437980e901f2 0x1a0c37586b50cd2)))) (q (q (q (w 0x19c43888c3709ee 0x31e15380a50022 0x33603b8b23017e 0x20441e6816102cd) (w 0x1e405280f9041e 0xb6c0f0868301d2 0x34e1538c370cd2 0x1dc06980c700f1)) (q (w 0x242063c813019a 0x69c00480cd99ca 0x1dc069cc6b13ba 0x172c221873881ab) (w 0x190c32086f50d1e 0x1e9418d831901bb 0x3242a285471532 0x112073c515090e))) (q (q (w 0xcc60785bd02c2 0x200436580e9053e 0x27417384d90e62 0x19dc33485c301ce) (w 0x30dc43386c70d5e 0x6cc1ef87110ce2 0x4ac0528487039e 0x35438b82d9039a)) (q (w 0x2b0a022c0c700ee 0x303c08782e302c2 0x4ac2e086ef0066 0x1edc0e68717012a) (w 0x2640d980110e36 0x31c03b82d9008a 0x39a03bc079008b 0x297c037407987f6)))))) (q (q (q (q (q (w 0x209c25b87ed09b2 0x19dc33486d500f2 0x13dc43386c70d5e 0xb643888671186e) (w 0x11403b80a5090e 0x11441d8565018e 0x219a037c1c5008b 0x11403bc48715f2)) (q (w 0x1eda06ac06f014a 0x189c03780d5007e 0x6c201fc0c7008a 0xc440a0830d16da) (w 0xb6c16f80e90202 0xa1461b8669041e 0xb641954045880a 0x17344d6835080df))) (q (q (w 0x144c2d840c79212 0x81c62c40d58a32 0xa9c18d891d0632 0x204454c80590f4a) (w 0xfc2f0856500b2 0x19c433b82d9037a 0x13dc3798c370cd2 0xfe01f82d910d2)) (q (w 0x51a073c3b102d1 0x19a405280e901f2 0x27ac46940eb8c4a 0x29c2fc40ed87be) (w 0xfa053c753004e 0xc84613403f862a 0x3de191899681df 0x9d406580431621)))) (q (q (q (w 0x247462885b503de 0x40407c831b0632 0x1a0c05284050cd2 0x31ac14582a7186e) (w 0x32e3c487730f02 0x3ee0ff8009034d 0x31ac01f805b0196 0x33604c8c6b019a)) (q (w 0x2c4419682750b69 0x7840a381410d8a 0x3a407c891d01aa 0x1a0c33486250de6) (w 0xa9c0528c3709ee 0xfc02d80cb01fb 0x1c843b840cb819a 0x3fe0e280ca819b))) (q (q (w 0x292080c10105c1 0x3f43c6410780ee 0x32c01f805b020e 0x56c1c740cb81fe) (w 0x472015c02b0606 0x1eb467282810632 0x3fe6358c69184a 0x31ac07f8ce503b9)) (q (w 0xac18a852101ff 0xfc065805b07fe 0xc5404c402b85b2 0x8b4566402b8056) (w 0x235204cc23b0a66 0x4f416689170456 0x25442398666820f 0x42408782df10ea))))) (q (q (q (q (w 0xffc102810701d2 0x26401581b300b6 0xb6401f80cb062a 0x4243de80a0820f) (w 0x7e40fb813d08ae 0xffc0838ad3052e 0x26401581b300b6 0xb6401f80cb062a)) (q (w 0x4401e81cd0256 0xae01f80cb0056 0x107a01ec75318f1 0x2b42fc405b93d6) (w 0x22e455340998ea6 0x161c26e83ab0c0e 0xfc00f802a8143 0xd443d9841a803f))) (q (q (w 0x2b616c8acd0aa6 0x2b42aa8adf1421 0x7c01f802b1646 0x1cc200fc06f0142) (w 0x3ea050c1a70012 0x1734568853d12ea 0x19c4375857b0b0e 0x28cc1e8825c815b)) (q (w 0x16c05684570ae2 0xf4079868280b7 0x2b3429e89751986 0xf633886eb05b2) (w 0x14cc298822b0309 0xa9c01e40ad8aaa 0x115c2c380ad0af6 0x32e038803f0056)))) (q (q (q (w 0xf442a980e31135 0x9741308acd0ae6 0x38e0fe81f70b12 0x1bc16c805b0196) (w 0x7e00f802b007e 0x312c267886d16e5 0x2b2400f405b92d6 0xf200fc03f0056)) (q (w 0x2b3429e89750c9a 0x115c2bd8587015a 0xb6433886eb014a 0xb64071802b007e) (w 0x2b2400f803f0056 0xe9200fc03f0056 0x1d4c649830105fe 0xfe2158b0e807b))) (q (q (w 0x2c01f82b706a1 0xb64434802a8017 0x31ac416401f803e 0xfe00f80568057) (w 0x5f40a080eb16f1 0x91c5e380590b4e 0x29415380d5007e 0x19a432c82d9017e)) (q (w 0xfe27b86f3186e 0x15e3ff85110bfd 0x17fa02cc1e302f9 0x264a056c511116a) (w 0x20d463480ff0012 0x309418e8c6b0eda 0x1a400640bf8a42 0x1d4436581d11952))))))) (q (q (q (q (q (q (w 0x120405789591422 0x1f0c405807f15f6 0x2740a08adb015a 0x1a621c8ce2801b) (w 0x1fc25a40ad8836 0x1c4056880b072e 0x1fb403d87310012 0x31ac3b6809d001a)) (q (w 0x228c0a08317063a 0x2fc0158247178e 0x1c4435a8c370cb2 0x1bc00f803f054e) (w 0x3e4103857e801b 0x169c68f83190636 0x91c5e388a30086 0x35432c804f009a))) (q (q (w 0xa9c08084f70de6 0x29400f8c370cd2 0x3ac3c4402b8516 0x169c0a0832d00d6) (w 0xac4168bc71146 0x196402c82a701aa 0x7c27b86f3186e 0xb142c9400d801a)) (q (w 0x7c16c88dd011a 0x34c41a402b801a 0xfe000811118d6 0x2943c280c90c41) (w 0x1e436340438f12 0xa2c3518cb9090e 0x19c437e8677001a 0x1c443578c370cb2)))) (q (q (q (w 0x7c01f804f014a 0x1141968bf280d7 0x10c0358819104e 0xfc0d980a5009e) (w 0x7c0008c370cb2 0x102405080fe8087 0x463588350f12 0x24c2035c0430a42)) (q (w 0x185c32282030b2e 0x2a642a383190636 0x18843b987811972 0x19c437e8677014a) (w 0x180203cc7010dc2 0x25dc3e18a3d12d2 0x3e4260407b812a 0x1b1c2a280dc80ff))) (q (q (w 0x1bf42438cb901be 0x81c38886af0ce2 0x30dc32c82471a3e 0x19dc54c831b0632) (w 0x148402c83fb0ce2 0x13c61b8659014a 0x22c599880e813b 0x15b41c980470cc2)) (q (w 0x185c36786290406 0x208418c831b0c3a 0x83454c80478f6a 0x347c0e78897040e) (w 0x1e404e87b70516 0x19dc32c86e1048e 0x43388c370e02 0x13c00680430a42))))) (q (q (q (q (w 0x119203cc01f00d6 0x2f2436d840b06aa 0xa0456b829f0542 0x189443380a5065a) (w 0x1fc341408b986e 0xc6c03fc4ed0c2e 0x21c04082070632 0x22c1f588ad080a)) (q (w 0x1abc2e1807b0fda 0x1cc43888ce10d8e 0x20d43c48ce5039e 0x1e43d6881905ce) (w 0x1ac00880a5009e 0x10c2908001003e 0x222a006c02b001a 0x412011c5a50046))) (q (q (w 0x185c3a0862b090e 0x3094634831b04fe 0x19a416d801b0002 0x341538683186e) (w 0x8627080208037 0x24741278009031d 0x19a4204806f05b2 0x694034402b986e)) (q (w 0x2d403880e50182 0x10e290859505b2 0x39440f83bd0cc1 0x104021812900e2) (w 0x50405c854104a6 0x9bc5cd81ef1622 0x35407481e1041a 0xc641538bdf123a)))) (q (q (q (w 0x1bc2ca802b0a42 0x30dc33486710dfa 0xa1414084f70de6 0x34612831718d2) (w 0x2e400d402b803e 0x2f7c5e387650eb2 0xe424b831d0632 0x309400f802b0e82)) (q (w 0x9fc0068c370cd2 0x62200dcc69050a 0x2442438071081a 0xae00f800d05b2) (w 0xaa011c0950045 0x27fc30340398036 0x27c39787250e52 0x7c16c8009081a))) (q (q (w 0x1b8401c818f00de 0x102400d83170e02 0x30d44744039984a 0x31a413f86cd0072) (w 0x6c0068c25062e 0x2e6c26089328073 0x46405d81e5057a 0x102c16f82db0a2a)) (q (w 0x193c1078a51180e 0x7c422802b081a 0x1c4435a8c2509ee 0x31a461b86690cb2) (w 0x62c03880910902 0xae00d82d90072 0x15ec18e840d1a31 0x1c4015815d0b46)))))) (q (q (q (q (q (w 0x6c01c80910316 0x31a461286e104fe 0x3400f82d90e02 0x2e6c18c830e8037) (w 0x1fc42608a5d010e 0x74c038802314be 0x300c3da88210012 0xa0413f882b05b2)) (q (w 0xae1448735050a 0x1a8c6018933019a 0x32b4418806f05b2 0x19a432c86710cee) (w 0x7c00d8c370c4a 0x2404d4039801a 0x6c404a8c288083 0x1cd44df820501d2))) (q (q (w 0x19a4204891d17be 0x2f1c0a08041186e 0x7c00d883100de 0x4ca020c1750072) (w 0x1046128c69062e 0x1dc201cc039001a 0x6e00d80391366 0x8c386872b0089)) (q (w 0x6cc202827f0512 0x1af201cc0a50022 0x17041c48365193e 0x1d3403a888b11d2) (w 0x2fcc44b82830e1a 0xe418b832d0d9a 0x3f461b86590366 0x6c027800d00de)))) (q (q (q (w 0x22c3f44041803e 0x2940d980df008a 0x79420286710dfa 0x13c05284871146) (w 0x204103807e8087 0x20443f48045802e 0x2fcc44b88ad0f4a 0x10c196831b0632)) (q (w 0x91c61b8659014a 0x2fcc4224043809e 0x10c01c8041065a 0x30dc357865901fa) (w 0x1bc00685950e22 0xe600f801b009e 0xc5c451829f0b75 0xdfc23240418c0a))) (q (q (w 0x32e45e486db0816 0xa8433886fd090e 0x228c14081e5053e 0x10e02780a5080a) (w 0x23a4102854f0a65 0xc5c19686cd115a 0x91c29085950086 0xc642224069809e)) (q (w 0x1a1c202853d0dea 0x15ec101827f0b3e 0x197c2b588c30162 0x1bf404a83f10726) (w 0x1ae38086e10ce2 0x10e29085950085 0x22b43b287590089 0xc6c18e8319112e))))) (q (q (q (q (w 0x1ac6628043065a 0x91c07e8069196a 0x1bc31380390a42 0x1abc02780a50366) (w 0x3461b86590e22 0x24ca01cc01f0036 0xb643518c030056 0x30dc31286690cb2)) (q (w 0xae00f8cad001a 0x843378af51655 0xd442ea80408043 0x10e61a88e50f86) (w 0x22642bd806304b1 0x11c1918b77061e 0x5c040820715ea 0x225c4568b2b00ea))) (q (q (w 0x1fc4021827f052a 0xac29080fd0042 0x1edc0e681cf0256 0xe44108cad0e36) (w 0x1c4c32c86250dc2 0x6c0278c370e02 0x4313801f05b2 0x23c200bc06f001a)) (q (w 0xb14622852f0e76 0x6e46e808d0586 0x198401183450779 0x240e9849900ce) (w 0x3642a080d7100e 0x9bc1398b9f1622 0x1cb43b4831904fe 0x784107820d01d2)))) (q (q (q (w 0x10243908c2518d2 0x19dc313891d17be 0x19a443c86590ce2 0x1bcc15380d5186e) (w 0x7c00b800d09ee 0x17ec00b82d90036 0x35a00fc017001a 0x343138a2b01fa)) (q (w 0x29400b8c370cd2 0x1d6a006c2a7003e 0x11241618c450296 0x22ac46e808d06d6) (w 0x5c16c800d0b9e 0x33a006c01f0022 0x60405540178062 0x5c3c6401f801a))) (q (q (w 0x7c01f80178002 0x28c010c01f0652 0x24c204871e8047 0x1ddc3c680cf0046) (w 0x15aa011c001001a 0xae5028393134e 0x33c38086e116ce 0x343bb878d0042)) (q (w 0x40118787048e 0x1d404986188073 0x196406780230072 0x343bb878d186e) (w 0x74c31840238002 0xe60068b8f0362 0x3401c87210eb9 0x274201cc6710cee)))))))) (q (q (q (q (q (q (q (w 0xe433887cd172a 0xe600680230042 0x9e413d82450881 0xa2418c831b016e) (w 0x25c39183310f22 0x196401c8075012a 0x8c3388c370cee 0xe600687c50f82)) (q (w 0x19dc19883170ca9 0x1f1a01fcae30ce2 0x2b8c01f8bfd0056 0x3438080390dc2) (w 0x8c19480230042 0x8400b81808043 0x341c84017801a 0x5e01080170047))) (q (q (w 0x463583150f11 0x63c1b681368043 0x843c38c370cb2 0x86000878d002e) (w 0x18bc13c82450005 0x741f9810300ea 0x1dfc51384f106a6 0x349435280b701de)) (q (w 0xc4329812f02ba 0x1dcc3c68ceb187e 0xa2c00b83ff014a 0x30dc32c87110d5e) (w 0x400687770042 0x5c40983fe803b 0x76000801d0f12 0x194c5698d111785)))) (q (q (q (w 0x1d410281b319d6 0x196412387891a3e 0x1e241458ac1186e 0x1e1c61b8659002e) (w 0x343bb8021003a 0xd4c09b402b8002 0x2bd45e5403189e2 0x1943bf80310086)) (q (w 0x1c4435780a5005a 0x30fc3c38c370cb2 0x1e3400b815d0ca6 0x343bb8021003a) (w 0x24200ec02b0002 0x5c00687cd02ba 0x741c8801d0652 0x30540af4017801a))) (q (q (w 0xc6c1858034803b 0xb5c59480b70632 0x1e143bf86a50516 0xe4c2d4801d0f12) (w 0x1c044db86b30de2 0x27ac0638071164a 0x2c8c00b832b005e 0x39c00c8082803b)) (q (w 0x29ec57d838b099e 0x236447382fb0902 0xbc63581b515ca 0x5c1958543003a) (w 0x761d880848033 0x202a010c2fd0131 0x20643c4802b818a 0xbc00e8c6b0f5a))))) (q (q (q (q (w 0x7600c80170656 0xed420f81ed1585 0x285c0058261074e 0x745918a1515b6) (w 0x5c195802f0032 0x168458483508017 0x32dc06d8cc10076 0xbc6928d2b0216)) (q (w 0x194c61f80110366 0x93200ccceb05fa 0x1394618806115de 0x30fc67580170042) (w 0x5c19580190ca6 0xbc0c6400b8016 0x5ac416401d80aa 0x1646358819104e))) (q (q (w 0x1c0461b86e10cb2 0x8600580170bc2 0x22b418c831b0151 0xa2c16b8247000a) (w 0x1bec35e81df0cea 0x3402a87f90186 0x26b201ac017005e 0x2c0c38a403993e2)) (q (w 0x237414f8c6b19c2 0x2c5201ac017006a 0x942af83950686 0xcaa012c02f1156) (w 0xd6010800b006a 0x1543ad802510c5 0x237401c82b103da 0xcac0178021006a)))) (q (q (q (w 0x7400b4021802e 0x31ac40c802a803b 0x30dc32c8059003a 0x2c0c02a80c2803b) (w 0x74635882d000a 0x3461b865900b2 0x2c0108017005e 0x10cc38140058656)) (q (w 0x7b42dd401d8562 0x173c0178055003a 0x160028110803b 0xe43ad4021837e) (w 0x97c03e4025803a 0x210445485dd16c6 0x1d82015c2fd0b9e 0x1e1c1238cf51482))) (q (q (w 0x30dc32c8ac100ea 0x1e24145800b000a 0xc452440358042 0xd456d80570a0a) (w 0x1c4461b86af0cb2 0x140528011002e 0x2e010800b0f0e 0x2c01580110049)) (q (w 0x5c1958ceb187e 0x5c0768005800a 0x1d3c078805c8017 0x2df42e6875300e2) (w 0x862408afb099e 0xe4c07887610e99 0x1d4c0388b0d00ba 0x2bec2678b7d0b9a)))))) (q (q (q (q (q (w 0x5c00280730902 0x2c010824707be 0xf7c00b800500e6 0x133c5be88928043) (w 0x14039848115f6 0x2c012c3df002e 0x285402940218042 0xae2a685370352)) (q (w 0x1401085fb002d 0xe540a2828c8043 0x2dbc00588ab13e2 0xbc1ef8073003a) (w 0x7600280170656 0x5c00285fb0042 0x147c2178b008043 0x15435287d50a22))) (q (q (w 0xe4c012857d005e 0x23bc47c88c30af6 0x1e1400b80050656 0x840058787048e) (w 0xcac00b802b003a 0x15f4504400b800a 0x23e43b0857b0726 0x163c0078d2a803b)) (q (w 0x29c0138a1700c2 0x645268247003a 0xbf4008802f19ea 0x3e3298c6119d6) (w 0xb5403688af0325 0x30bc476803d074a 0x153439385dd1926 0x194c17e8c61001e)))) (q (q (q (w 0x141958ceb187e 0x1600581b3002e 0x140068c6b168d 0x17c0c1801a8017) (w 0x2c006801707be 0x141c880050652 0x543bb4005801a 0x24e2005c005001a)) (q (w 0x1e002800b000e 0x1e0038329003d 0x1fbc00380050299 0x1e0038023000e) (w 0x2bdc01b851b1941 0xabc05989970052 0x45412d8bcb126e 0x1e3400380cf0066))) (q (q (w 0x2e00680010eee 0x2a0c01d8adf027d 0x19ac17a80e10a9e 0x8f4002898b132e) (w 0x4003800d0eee 0x3c19280f6801f 0x43bb800b047a 0x10a007c007001a)) (q (w 0x3c0288007130a 0x1d02005c0010016 0x1e34634827f05ca 0x4003800b001f) (w 0x2c0eb800e8017 0x41048001000e 0x2c4d987568017 0x12c46b400b8002))))) (q (q (q (q (w 0x20413c8639065a 0x40c3178003048a 0x1abc32c8b51017a 0x343888c371432) (w 0x33c2438013014a 0x1dcc00687770f1a 0x2c05280050ef6 0x33ac09780010f0a)) (q (w 0x276c19740038016 0x19c433b800710ce 0x3e000878d090e 0x29341238be71385) (w 0x292008c011000a 0x86c299400f801e 0x219c03b853d0022 0x1ddc003800f065a))) (q (q (w 0x1e340528487001a 0x6001800b0002 0x1e1a001c0050029 0x1c2ca831502d6) (w 0x1e143c087730bc2 0xc00087010dc2 0x161428884be8017 0x2bfc14984cf14ee)) (q (w 0x35c0fe8a030b1a 0x2c0008007000a 0x1acc3bd83fd0e3e 0x2e00280030e02) (w 0x2c003872701ad 0x149a001c0030002 0x1424498827f1226 0xc540038a4d009a)))) (q (q (q (w 0x1c043708cf506b2 0x30dc32c87130dae 0xc0868089014a 0x35a005c005000e) (w 0x1c61f865315fe 0x34400080030016 0xa32005c001000e 0x29c0138345005a)) (q (w 0x194c0058ceb05fa 0x3400080030302 0x1243e64001800e 0x245c84003801a) (w 0x1eec4d9875d0006 0xca40008005001a 0x400683910002 0xf2412b8c3a8007))) (q (q (w 0x2ff449880f50ada 0x2e7418a8bc10f8e 0x1c4c33b86e30dfe 0x8c2f085950ce2) (w 0xc00087c10f1e 0x23a004c00d000e 0x324c50e82cf0602 0x166c003800d0306)) (q (w 0xc004854d1926 0xca40068183000e 0x66400140098002 0x102005c0070012) (w 0x2c3e385cf09c2 0x2e00680090006 0x16c5728c471141 0x340c085950b02))))))) (q (w 0x1e0018009000e 0x237453682c50119 0x240018ba30af6 0x1c5fe800d000a) (w 0x2644006800b0f7e 0x8329001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4122,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u48 (R u40 Z2025 40) 48),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u23 Z316 23),(R u32 (R u23 Z1184 23) 32),Z2223,Z3619⟩,⟨Z532,Z1440,(R u48 Z2448 48),Z3860⟩,⟨Z704,(R u40 (R u34 Z1810 34) 40),(R u126 Z2781 126),Z3973⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z2091,Z3335⟩,⟨(R Z351 u87 87),(R u29 Z1236 29),Z2259,Z3691⟩,⟨Z556,(R u29 Z1508 29),Z2594,Z3899⟩,⟨(R Z749 u31 31),Z1875,(R (R Z2907 u119 119) u128 128),Z4003⟩⟩,⟨⟨Z194,(R u29 (R u23 Z1025 23) 29),(R u34 Z2122 34),Z3488⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),Z2311,Z3760⟩,⟨Z618,(R u34 Z1726 34),Z2655,Z3926⟩,⟨(R u32 Z789 32),(R Z1904 u97 97),(R (R (R Z2964 u113 113) u123 123) u125 125),Z4042⟩⟩,⟨⟨Z244,(R u82 Z1109 82),Z2174,Z3574⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),(R u126 Z2365 126),Z3803⟩,⟨Z648,Z1777,Z2697,Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z1959 40),Z3071,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z924 23),(R u40 Z2034 40),(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u23 Z320 23),(R u32 (R u23 Z1190 23) 32),(R u48 Z2230 48),Z3639⟩,⟨Z539,(R u29 Z1453 29),Z2499,Z3868⟩,⟨Z718,(R u98 Z1829 98),(R u126 Z2788 126),Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),Z2097,Z3382⟩,⟨Z393,(R u29 Z1254 29),(R Z2271 u112 112),Z3716⟩,⟨Z560,(R u127 (R u95 Z1598 95) 127),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R u95 Z758 95),Z1882,Z2912,Z4007⟩⟩,⟨⟨(R u1 Z211 1),(R u29 Z1043 29),(R u98 Z2145 98),Z3496⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z625,(R u98 Z1737 98),Z2670,Z3932⟩,⟨(R u32 Z794 32),(R u34 Z1911 34),Z2981,Z4046⟩⟩,⟨⟨Z281,(R u82 Z1119 82),(R Z2195 u59 59),Z3579⟩,⟨Z512,(R u95 Z1372 95),(R u63 (R u48 Z2385 48) 63),Z3823⟩,⟨Z659,Z1781,(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4141,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z936 23),Z2070,Z3318⟩,⟨Z331,(R u32 Z1200 32),Z2239,Z3651⟩,⟨Z544,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2541,Z3882⟩,⟨Z722,(R Z1850 u104 104),(R u126 Z2799 126),Z3984⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R u82 Z1007 82),Z2106,Z3428⟩,⟨(R Z403 u104 104),Z1277,Z2283,Z3733⟩,⟨Z593,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3914⟩,⟨(R Z772 u111 111),Z1892,(R (R Z2934 u59 59) u61 61),Z4011⟩⟩,⟨⟨(R u65 Z226 65),Z1076,(R u98 Z2154 98),Z3538⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),(R u48 Z2330 48),Z3784⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3936⟩,⟨Z804,(R u98 Z1936 98),Z2994,Z4081⟩⟩,⟨⟨(R Z296 u66 66),(R u23 Z1132 23),Z2205,Z3595⟩,⟨Z519,(R u95 Z1384 95),(R u63 Z2394 63),Z3835⟩,⟨(R Z669 u93 93),Z1791,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3959⟩,⟨(R u82 Z901 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3113,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4145,(R u1 Z101 1),(R u1 Z101 1)⟩,Z952,Z2083,Z3325⟩,⟨Z344,(R (R Z1230 u87 87) u96 96),Z2252,Z3670⟩,⟨Z548,(R u32 (R u29 Z1501 29) 32),(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨Z729,Z1867,(R u40 Z2878 40),Z3996⟩⟩,⟨⟨Z184,(R u82 Z1011 82),(R Z2114 u97 97),Z3463⟩,⟨(R u1 Z417 1),(R Z1287 u93 93),(R Z2300 u61 61),Z3745⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨(R u32 Z783 32),(R Z1899 u97 97),(R (R (R Z2959 u113 113) u123 123) u125 125),Z4036⟩⟩,⟨⟨(R u65 Z233 65),Z1100,(R u98 Z2161 98),Z3543⟩,⟨Z472,Z1341,(R u126 Z2361 126),Z3793⟩,⟨(R u29 Z637 29),Z1763,Z2691,Z3941⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1949 98),(R u126 Z3003 126),Z4093⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z528,Z1428,(R u63 Z2401 63),Z3849⟩,⟨Z695,(R Z1796 u97 97),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3967⟩,⟨(R u82 Z907 82),(R u48 (R u40 Z2016 40) 48),(R (R Z3122 u123 123) u128 128),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4125,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u48 (R u40 Z2028 40) 48),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u23 Z317 23),(R u23 Z1186 23),(R u48 Z2224 48),Z3620⟩,⟨Z533,(R Z1441 u96 96),(R u48 (R u40 Z2450 40) 48),Z3861⟩,⟨Z705,(R u40 (R u34 Z1811 34) 40),Z2782,Z3974⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),Z2093,Z3337⟩,⟨(R Z352 u87 87),(R u29 Z1242 29),Z2265,Z3697⟩,⟨Z557,(R u126 Z1545 126),Z2598,Z3901⟩,⟨(R Z750 u31 31),Z1877,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4004⟩⟩,⟨⟨(R u1 Z205 1),(R u29 Z1032 29),(R u34 Z2125 34),Z3489⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),Z2320,Z3762⟩,⟨(R u29 Z621 29),(R u34 (R Z1729 u2 2) 34),Z2656,Z3928⟩,⟨(R u48 Z790 48),Z1905,Z2965,Z4043⟩⟩,⟨⟨Z247,(R u82 Z1113 82),Z2185,Z3575⟩,⟨Z498,(R u95 Z1368 95),(R u126 Z2374 126),Z3806⟩,⟨Z651,Z1778,Z2699,Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z1962 40),Z3085,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,Z926,Z2064,(R (R u126 Z3229 126) u128 128)⟩,⟨Z322,(R u32 (R u23 Z1191 23) 32),Z2233,Z3641⟩,⟨Z541,(R u29 Z1455 29),Z2511,Z3875⟩,⟨Z719,(R u98 Z1839 98),(R u126 Z2793 126),Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z2100,Z3422⟩,⟨Z400,Z1259,(R Z2275 u112 112),Z3718⟩,⟨Z562,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨(R u95 Z762 95),Z1886,Z2921,Z4008⟩⟩,⟨⟨(R u1 Z212 1),Z1059,(R u98 Z2148 98),Z3500⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3771⟩,⟨(R u29 Z626 29),(R u98 Z1739 98),Z2673,Z3933⟩,⟨(R u48 Z795 48),(R u40 (R u34 Z1916 34) 40),(R Z2990 u62 62),Z4047⟩⟩,⟨⟨Z287,(R u82 Z1120 82),(R Z2196 u59 59),Z3589⟩,⟨Z513,(R u95 Z1373 95),(R u63 (R u48 Z2388 48) 63),Z3826⟩,⟨(R Z665 u93 93),Z1782,(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),Z1997,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨Z88,Z4142,Z88,Z88⟩,Z937,Z2076,Z3319⟩,⟨Z333,Z1224,(R u48 Z2240 48),Z3661⟩,⟨Z545,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨Z723,Z1852,Z2802,Z3993⟩⟩,⟨⟨⟨Z172,Z4162,Z172,Z172⟩,(R u82 Z1008 82),Z2109,Z3452⟩,⟨(R Z404 u104 104),(R Z1282 u93 93),Z2285,Z3735⟩,⟨Z606,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3915⟩,⟨Z777,Z1893,(R (R Z2935 u59 59) u61 61),Z4012⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1083 18),(R u98 Z2157 98),Z3539⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),(R u48 Z2331 48),Z3786⟩,⟨(R u29 Z632 29),Z1746,Z2681,Z3937⟩,⟨Z805,(R u98 Z1937 98),Z2995,Z4083⟩⟩,⟨⟨(R Z298 u66 66),(R u23 Z1135 23),Z2211,Z3596⟩,⟨Z522,(R Z1391 u123 123),(R u63 Z2396 63),Z3837⟩,⟨(R Z670 u93 93),Z1792,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3961⟩,⟨(R u82 Z902 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,Z2086,Z3327⟩,⟨(R Z347 u87 87),(R (R Z1232 u87 87) u96 96),Z2253,Z3684⟩,⟨Z550,(R u32 (R u29 Z1502 29) 32),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨Z735,Z1868,(R (R Z2881 u55 55) u64 64),Z3997⟩⟩,⟨⟨Z185,(R u82 Z1012 82),(R Z2115 u97 97),Z3464⟩,⟨(R u1 Z420 1),Z1288,(R Z2302 u61 61),Z3749⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3920⟩,⟨(R u48 Z784 48),(R Z1900 u97 97),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1103 82),(R u98 Z2163 98),Z3553⟩,⟨Z486,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2362,Z3794⟩,⟨(R u29 Z638 29),Z1765,Z2692,Z3942⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1950 98),(R u126 Z3004 126),Z4095⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2220 u123 123),Z3616⟩,⟨Z529,Z1429,(R u63 Z2402 63),Z3854⟩,⟨Z701,Z1799,Z2753,Z3969⟩,⟨(R u82 Z909 82),(R u48 (R u40 Z2019 40) 48),(R u126 Z3220 126),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u48 (R u40 Z2029 40) 48),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z318,(R u32 (R u23 Z1187 23) 32),(R u48 Z2228 48),Z3632⟩,⟨Z534,(R Z1442 u96 96),(R u48 (R u40 Z2453 40) 48),Z3864⟩,⟨Z706,(R u98 Z1827 98),Z2783,Z3975⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z2094,Z3339⟩,⟨Z380,(R u29 Z1247 29),Z2269,Z3704⟩,⟨Z558,(R u126 Z1546 126),Z2610,Z3906⟩,⟨(R u95 Z753 95),Z1880,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4005⟩⟩,⟨⟨(R u1 Z206 1),(R u29 (R u23 Z1037 23) 29),(R u34 Z2131 34),Z3493⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z622,(R u98 Z1735 98),Z2664,Z3929⟩,⟨(R u32 Z791 32),(R u40 (R u34 Z1906 34) 40),Z2968,Z4044⟩⟩,⟨⟨Z275,(R u82 Z1114 82),(R Z2191 u59 59),Z3577⟩,⟨(R Z509 u66 66),Z1369,(R u126 Z2375 126),Z3810⟩,⟨Z653,Z1779,Z2700,Z3953⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z1965 40),(R (R Z3092 u59 59) u64 64),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z934 23),Z2065,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z328,(R u23 Z1192 23),(R u48 Z2235 48),Z3642⟩,⟨Z542,(R u29 Z1464 29),Z2512,Z3880⟩,⟨Z720,(R u98 Z1840 98),(R u126 Z2794 126),Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z2102,Z3424⟩,⟨(R Z401 u104 104),Z1265,Z2276,Z3719⟩,⟨Z564,(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R u95 Z764 95),Z1887,Z2922,Z4009⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1070 u87 87) u93 93),(R u98 Z2151 98),Z3531⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨(R u29 Z628 29),(R u98 Z1740 98),Z2678,Z3934⟩,⟨(R u48 (R u32 Z796 32) 48),(R u40 (R u34 Z1917 34) 40),(R Z2991 u62 62),Z4048⟩⟩,⟨⟨Z288,(R u82 Z1121 82),Z2198,Z3591⟩,⟨Z517,Z1375,(R u63 (R u48 Z2390 48) 63),Z3829⟩,⟨(R Z667 u93 93),Z1789,(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3111,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,Z941,Z2077,Z3321⟩,⟨Z335,Z1227,(R u48 Z2241 48),Z3665⟩,⟨Z546,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨Z724,Z1854,Z2859,Z3994⟩⟩,⟨⟨⟨Z173,Z4163,Z173,Z173⟩,(R u82 Z1009 82),(R Z2111 u97 97),Z3460⟩,⟨(R Z405 u104 104),(R Z1283 u93 93),(R Z2297 u61 61),Z3739⟩,⟨Z612,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2643 u113 113) u119 119),Z3916⟩,⟨(R u32 Z780 32),Z1894,(R (R Z2938 u59 59) u61 61),Z4013⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1087 18),(R u98 Z2158 98),Z3540⟩,⟨Z455,(R u82 Z1334 82),(R u48 Z2333 48),Z3787⟩,⟨Z633,Z1751,Z2682,Z3938⟩,⟨Z808,(R u98 Z1938 98),(R u126 Z2997 126),Z4088⟩⟩,⟨⟨Z300,(R u23 Z1141 23),(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨Z524,Z1423,(R u63 Z2398 63),Z3847⟩,⟨Z671,(R Z1794 u97 97),(R (R Z2749 u113 113) u119 119),Z3962⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z964 u87 87),Z2088,Z3328⟩,⟨(R Z349 u87 87),(R (R Z1233 u87 87) u96 96),Z2257,Z3686⟩,⟨Z551,(R u32 (R u29 Z1503 29) 32),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨(R Z747 u31 31),Z1872,Z2898,Z3998⟩⟩,⟨⟨(R Z190 u66 66),Z1021,Z2117,Z3465⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),Z2307,Z3756⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),Z2647,Z3921⟩,⟨(R u32 Z785 32),(R Z1901 u97 97),(R (R Z2961 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1107 82),Z2166,Z3560⟩,⟨Z491,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u126 Z2363 126),Z3800⟩,⟨Z645,Z1766,Z2693,Z3944⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1955 u104 104),(R u126 Z3010 126),Z4097⟩⟩,⟨⟨(R u23 Z314 23),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z530,Z1430,(R u48 (R u40 Z2444 40) 48),Z3858⟩,⟨Z702,(R u40 (R u34 Z1800 34) 40),Z2757,Z3970⟩,⟨(R u82 Z910 82),(R u48 (R u40 Z2020 40) 48),(R u126 Z3222 126),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z922 23),(R u48 (R u40 Z2031 40) 48),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u23 Z319 23),(R u23 Z1189 23),(R u48 Z2229 48),Z3635⟩,⟨Z536,(R u29 Z1452 29),(R (R u48 Z2458 48) u64 64),Z3866⟩,⟨Z715,(R u98 Z1828 98),(R u126 Z2787 126),Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z2096,Z3341⟩,⟨Z382,(R u29 Z1248 29),(R Z2270 u112 112),Z3706⟩,⟨Z559,(R (R Z1547 u93 93) u96 96),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨(R u95 Z756 95),Z1881,(R (R Z2911 u104 104) u128 128),Z4006⟩⟩,⟨⟨(R u1 Z207 1),(R u29 (R u23 Z1038 23) 29),(R u34 Z2134 34),Z3495⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),(R Z2324 u111 111),Z3764⟩,⟨(R u29 Z624 29),(R u98 Z1736 98),Z2665,Z3930⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1910 34),Z2969,Z4045⟩⟩,⟨⟨Z277,(R u82 Z1115 82),(R Z2193 u59 59),Z3578⟩,⟨(R Z510 u66 66),Z1370,(R Z2377 u112 112),Z3817⟩,⟨Z657,Z1780,(R (R Z2721 u55 55) u61 61),Z3954⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z935 23),Z2067,Z3317⟩,⟨Z330,(R u32 Z1197 32),(R u48 Z2236 48),Z3644⟩,⟨Z543,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2513,Z3881⟩,⟨Z721,(R u98 Z1841 98),Z2795,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z2103,Z3427⟩,⟨(R Z402 u104 104),Z1271,Z2281,Z3722⟩,⟨Z565,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2630,Z3913⟩,⟨(R u95 Z767 95),Z1888,(R (R Z2933 u59 59) u61 61),Z4010⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1071 u87 87) u93 93),(R u98 Z2152 98),Z3536⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2329,Z3774⟩,⟨(R u29 Z630 29),(R u98 Z1742 98),Z2679,Z3935⟩,⟨(R u48 (R u32 Z797 32) 48),(R u40 (R u34 Z1918 34) 40),(R u126 Z2992 126),Z4079⟩⟩,⟨⟨Z289,(R u23 Z1130 23),Z2200,Z3594⟩,⟨Z518,(R u95 Z1379 95),(R u63 (R u48 Z2392 48) 63),Z3830⟩,⟨(R Z668 u93 93),Z1790,Z2736,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2006 u104 104) u111 111),Z3112,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z951,Z2080,Z3323⟩,⟨Z341,(R (R Z1229 u87 87) u96 96),(R u48 Z2242 48),Z3668⟩,⟨Z547,Z1500,(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨Z726,Z1866,(R u40 Z2871 40),Z3995⟩⟩,⟨⟨⟨Z175,Z4165,Z175,Z175⟩,(R u82 Z1010 82),(R Z2112 u97 97),Z3462⟩,⟨Z406,(R Z1286 u93 93),(R Z2299 u61 61),Z3741⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R (R Z2644 u113 113) u123 123),Z3918⟩,⟨(R u48 Z781 48),Z1898,Z2948,Z4014⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1089 18),(R u98 Z2160 98),Z3542⟩,⟨Z460,Z1337,(R Z2354 u62 62),Z3789⟩,⟨(R u29 Z634 29),Z1754,Z2690,Z3940⟩,⟨Z814,(R u98 Z1948 98),(R u126 Z2998 126),Z4091⟩⟩,⟨⟨Z302,(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2218 u111 111),Z3614⟩,⟨Z525,Z1424,(R u63 Z2399 63),Z3848⟩,⟨Z694,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨(R u82 Z906 82),(R u48 (R u40 Z2013 40) 48),(R (R Z3120 u123 123) u128 128),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u87 87),Z2089,Z3333⟩,⟨(R Z350 u87 87),Z1235,Z2258,Z3689⟩,⟨Z554,(R u29 Z1506 29),(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨(R Z748 u31 31),Z1874,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4002⟩⟩,⟨⟨(R Z191 u66 66),Z1023,(R u34 Z2119 34),Z3467⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),Z2309,Z3758⟩,⟨Z617,(R u34 Z1719 34),Z2652,Z3923⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z1903 u97 97),(R (R Z2963 u113 113) u125 125),Z4040⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1108 82),Z2170,Z3572⟩,⟨Z492,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2364,Z3801⟩,⟨Z646,Z1769,Z2696,Z3949⟩,⟨Z830,Z1958,Z3015,Z4099⟩⟩,⟨⟨Z315,Z1182,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z531,Z1436,(R u48 (R u40 Z2446 40) 48),Z3859⟩,⟨Z703,(R u34 Z1802 34),(R Z2779 u62 62),Z3971⟩,⟨(R u82 Z912 82),(R u40 Z2021 40),(R u126 Z3223 126),Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
