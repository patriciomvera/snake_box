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
private def s2400002 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435874405) (lf 155655) (lf 155655)) (lf 3691323431) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 5301723143) (lf 97318323159184) (lf 1117012018828214424) (lf 3195205)) (node (lf 84022336846697872777953286) (lf 499757) (lf 196819494158374) (lf 3424633)) (node (lf 88521223397525) (lf 58829979607051) (lf 132506990739632) (lf 113260301500446))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 7852466261) (lf 3162391)) (node (lf 79724190736521) (lf 133053122248883) (lf 1810525) (lf 3342673)) (node (lf 6715326495144419672198) (lf 21475328032) (lf 136904835915977) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 1053962173263995018) (lf 68727329415253) (lf 16107044899))) (node (node (lf 2885804043) (lf 4094042157) (lf 12617996333166656897094) (lf 3309861)) (node (lf 10403094675) (lf 1499191) (lf 1135028616763703500) (lf 3440993)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 1941613) (lf 85772107743256)) (node (lf 1318945) (lf 1695823) (lf 1117027414004367540) (lf 14362001475))) (node (node (lf 112709673787531) (lf 3288653839) (lf 5973401625) (lf 3473719)) (node (lf 99516339658901) (lf 136901614297257) (lf 761945) (lf 3244397)) (node (lf 85232590831888008332066826) (lf 1646665) (lf 132507057627309) (lf 10469269532)) (node (lf 88521357631633) (lf 925773) (lf 1121530463204868280) (lf 138552290541646)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 6912663591) (lf 133604958691475) (lf 3195139)) (node (lf 113809185431691) (lf 1466419) (lf 12765570287955625001034) (lf 3162439)) (node (lf 118207768879251) (lf 8389107741) (lf 127558852591782) (lf 3375485)) (node (lf 121506572230805) (lf 120410416455883) (lf 203417436708914) (lf 126454441230366))) (node (node (lf 13356032135) (lf 15637815465) (lf 16443416787) (lf 3277083)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 6241869853) (lf 3359063)) (node (lf 1253401) (lf 614467) (lf 132506789159081) (lf 100065222246416)) (node (lf 17044242358287) (lf 6241755211) (lf 112434528969722038816768052) (lf 12214362166))) (node (node (lf 9597722763) (lf 11879686315) (lf 119311441748167) (lf 3309863)) (node (lf 12013723795) (lf 1396146124410372118) (lf 1135028616360984732) (lf 3359079)) (node (lf 2080612379) (lf 118211393167559) (lf 68726792478765) (lf 10201096216)) (node (lf 2214846489) (lf 12322848423038629232654) (lf 66528306077785) (lf 16107044931))) (node (node (lf 112711552966797) (lf 166029477330958) (lf 8120901705) (lf 3473723)) (node (lf 1237015) (lf 833265998702641304) (lf 1585318752055656480) (lf 3375473)) (node (lf 120407060603027) (lf 860233) (lf 1135039063399170220) (lf 117658213859356)) (node (lf 88521290514576) (lf 12396716463577138528272) (lf 1711436585663037532) (lf 128657222615126)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 133605361344659) (lf 3350935)) (node (lf 113810124955787) (lf 7717969971) (lf 121510733439179) (lf 3244363)) (node (lf 118207768879239) (lf 139100905971869) (lf 66527500755017) (lf 3539325)) (node (lf 121506840682645) (lf 120410282221707) (lf 16443662515) (lf 136350046027806))) (node (node (lf 92919001325703) (lf 8560118009301034123400) (lf 14564368533) (lf 3440927)) (node (lf 792721505079378056) (lf 12148170901) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 1925227) (lf 119856431841296)) (node (lf 10551960965571011592206) (lf 630797) (lf 136905641320661) (lf 12214640694))) (node (node (lf 11476787339) (lf 11879686285) (lf 118761685926086) (lf 3440943)) (node (lf 14161436819) (lf 12416639127) (lf 778271) (lf 3539303)) (node (lf 6107144219) (lf 118210990497927) (lf 110016824881924623227781164) (lf 10201374744)) (node (lf 2214830105) (lf 113813011087502) (lf 206716307046488) (lf 117661569302606))) (node (node (lf 17043571204107) (lf 401449) (lf 119311441764505) (lf 3375425)) (node (lf 47832447000599) (lf 4093992987) (lf 1982698) (lf 3391859)) (node (lf 711654513434574986) (lf 15638143177) (lf 7584161841) (lf 128653330300956)) (node (lf 434217) (lf 63228026216531) (lf 139104664527069) (lf 138552827412566)))) (node (node (node (node (lf 9597689991) (lf 136355146301546) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 1089990970819895442) (lf 3547567)) (node (lf 927828394321764490) (lf 133602945179827) (lf 990912328639266970) (lf 3490127)) (node (lf 118209782145171) (lf 1499295) (lf 108807456308923179341512744) (lf 3441023)) (node (lf 8117288054694580748428) (lf 129207314768011) (lf 2007157) (lf 14362001443))) (node (node (lf 900812294115631238) (lf 876587) (lf 9003002018649834406036) (lf 3178789)) (node (lf 3422740499) (lf 16443187381) (lf 121510733389981) (lf 3244381)) (node (lf 119309428007061) (lf 14228750536) (lf 199018785882154) (lf 131951059927056)) (node (lf 10671579287) (lf 15906611405) (lf 139104933028053) (lf 133053121708086))) (node (node (lf 13624500363) (lf 15906218125) (lf 1777753) (lf 3309875)) (node (lf 86321931657363) (lf 828762948696850582) (lf 6376054863) (lf 3391851)) (node (lf 50029859659787) (lf 127008023044231) (lf 139104127639757) (lf 133051108442136)) (node (lf 2214797329) (lf 647245) (lf 136904835801273) (lf 128656685744206))) (node (node (lf 43432789794827) (lf 3288670225) (lf 136903762026649) (lf 3506497)) (node (lf 30238650327047) (lf 172627352436762) (lf 1892455) (lf 3309941)) (node (lf 981871590588432522) (lf 1663051) (lf 132506990739632) (lf 138548935098396)) (node (lf 1482921) (lf 102157552558725185994768402) (lf 139104597409980) (lf 131956025983066))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6912548903) (lf 118211795902611) (lf 3129438)) (node (lf 5301854223) (lf 131953275011240) (lf 1794139) (lf 3227973)) (node (lf 84023517438318590189256710) (lf 499741) (lf 15638257863) (lf 3449251)) (node (lf 121506840682651) (lf 99739700883462732043010058) (lf 1990771) (lf 117658348077086))) (node (node (node (lf 13355835527) (lf 136355683172466) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 7852499029) (lf 3211543)) (node (lf 97316511015053) (lf 133052988022930) (lf 6241869909) (lf 3162451)) (node (lf 7895918115861830975622) (lf 175925887369248) (lf 136904835915945) (lf 85771570872336)) (node (lf 1302559) (lf 1053962173398212746) (lf 68727329415221) (lf 16241279011))) (node (node (lf 5033287691) (lf 7315267629) (lf 12617996333166656897046) (lf 3326245)) (node (lf 12013707411) (lf 170427993702438) (lf 995415378645057692) (lf 3490145)) (node (lf 7969822190145161576584) (lf 56630151012359) (lf 68727060930667) (lf 86871619387416)) (node (lf 2214846493) (lf 5302214727) (lf 1135041812513849524) (lf 14630469699))) (node (node (lf 95118293082253) (lf 2886000655) (lf 66526426882073) (lf 3522871)) (node (lf 117108525703317) (lf 136901614297241) (lf 6241853473) (lf 3309933)) (node (lf 87421711769747) (lf 598087) (lf 139104127393965) (lf 100066027552796)) (node (lf 88521357598865) (lf 630801) (lf 136904768684216) (lf 119861129461846)))) (node (node (node (node (lf 9799024774) (lf 16912449637) (lf 9799024774) (lf 9799024774)) (lf 6912532487) (lf 133605361377491) (lf 3260675)) (node (lf 87420906365063) (lf 3691421747) (lf 12765570287955625000986) (lf 3211591)) (node (lf 87421443301511) (lf 8389107765) (lf 1908841) (lf 3391869)) (node (lf 103914386186381) (lf 129206509478091) (lf 1666395641519685682) (lf 128653464518686))) (node (node (lf 7305658333200028598407) (lf 12416524425) (lf 14295916693) (lf 3391773)) (node (lf 720655664502898824) (lf 7852236853) (lf 8389369941) (lf 3408215)) (node (lf 84122774184073) (lf 680003) (lf 1080992019110232232) (lf 9664225296)) (node (lf 10551960966121102983190) (lf 7315497035) (lf 112434676543674628493180980) (lf 113261912113206))) (node (node (lf 10403029131) (lf 12684992683) (lf 119311441748119) (lf 3457325)) (node (lf 14161207443) (lf 12416639155) (lf 778331) (lf 3424615)) (node (lf 50029859676187) (lf 127007486189767) (lf 68727060930637) (lf 113259898847256)) (node (lf 2214846481) (lf 113813078204559) (lf 1693419988130267224) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 166029074677774) (lf 5973286937) (lf 3506491)) (node (lf 17044108140563) (lf 1116994424628740264) (lf 16309379303) (lf 3457393)) (node (lf 120407060603019) (lf 14564270279) (lf 1974385) (lf 119857237147676)) (node (lf 319523) (lf 1728595) (lf 1711436585663037500) (lf 131955757547606)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 1089990970954121427) (lf 3449251)) (node (lf 113810124955783) (lf 7717937171) (lf 121510733439131) (lf 3293515)) (node (lf 118209782161559) (lf 139100905906333) (lf 66527500754985) (lf 3359103)) (node (lf 121506572181645) (lf 129207314800843) (lf 134706483585203) (lf 138549069316126))) (node (node (lf 110511187370119) (lf 1400875) (lf 16443482325) (lf 3473695)) (node (lf 792721505079361672) (lf 16443154611) (lf 139103053766869) (lf 3359067)) (node (lf 119307280507017) (lf 1679561) (lf 199018853261386) (lf 9664503824)) (node (lf 10805829787) (lf 14832738507) (lf 136905641320629) (lf 126456051843126))) (node (node (lf 13624270987) (lf 15906250925) (lf 118761685926038) (lf 3457327)) (node (lf 7748434236364146507923) (lf 101717107859607) (lf 6376087639) (lf 3211625)) (node (lf 2080595987) (lf 127008023109831) (lf 139104396091627) (lf 126454038577176)) (node (lf 2214830097) (lf 13893189774) (lf 136905641238745) (lf 119860592590926))) (node (node (lf 2080514063) (lf 401425) (lf 136903762043081) (lf 3408193)) (node (lf 30238650327059) (lf 3422904347) (lf 860261) (lf 3424627)) (node (lf 981871590655615122) (lf 14564270217) (lf 1657386792527921200) (lf 131951865233436)) (node (lf 434221) (lf 50033618214931) (lf 139104664395965) (lf 14630559834)))) (node (node (node (node (lf 11208302727) (lf 138554169589866) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 5973385299) (lf 3383707)) (node (lf 927828394321764486) (lf 133602810945683) (lf 120960977617050) (lf 3178833)) (node (lf 118208171532423) (lf 1491102) (lf 136905372803303) (lf 3473791)) (node (lf 8117414157133615939732) (lf 1053962173398221003) (lf 68727597867123) (lf 14630469667))) (node (node (lf 900812294652502150) (lf 11544125578) (lf 1761367) (lf 3195173)) (node (lf 5570224147) (lf 12685058197) (lf 139103053766813) (lf 3318163)) (node (lf 6789122479188201341064) (lf 1630279) (lf 15906726091) (lf 133050571571216)) (node (lf 10671579279) (lf 14832738445) (lf 139104933028021) (lf 136351656640566))) (node (node (lf 7453250302387237781643) (lf 8707709976289488486540) (lf 5973401685) (lf 3359031)) (node (lf 99516071190675) (lf 101717107974297) (lf 6376054815) (lf 3457387)) (node (lf 6107160603) (lf 963883583378350214) (lf 139104127639725) (lf 136349643374616)) (node (lf 270361) (lf 647241) (lf 136905574121688) (lf 131955220676686))) (node (node (lf 5301723147) (lf 7583703081) (lf 136903761928345) (lf 3522881)) (node (lf 47830836371463) (lf 172626681348122) (lf 196819561537606) (lf 3342709)) (node (lf 1286173) (lf 50033081294923) (lf 132506990739632) (lf 10603487262)) (node (lf 1482925) (lf 102158438002440724053245970) (lf 139104597278908) (lf 133055537627226))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 133605361361107) (lf 3162371)) (node (lf 81605370651179753903570950) (lf 131953275011216) (lf 51133398278171) (lf 3293509)) (node (lf 87421443301523) (lf 1024061) (lf 15638257831) (lf 3187075)) (node (lf 86322065875085) (lf 99740291179273090748661770) (lf 64329148424243) (lf 119857371365406))) (node (node (node (lf 11208417415) (lf 138554706460786) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14564368595) (lf 3277079)) (node (lf 97316511015049) (lf 1482805) (lf 6241869901) (lf 3293523)) (node (lf 7896026202252887867526) (lf 21475229728) (lf 136905372803273) (lf 86871082516496)) (node (lf 18144022454287) (lf 1679437) (lf 68727597867093) (lf 16643981347))) (node (node (lf 2885902347) (lf 7315365933) (lf 12617996333166656798742) (lf 3162407)) (node (lf 14161191059) (lf 170427993702422) (lf 1135028616763703452) (lf 3514795)) (node (lf 7969822190145161560200) (lf 56630687883271) (lf 62129722712141) (lf 10200834072)) (node (lf 2214846493) (lf 5302214671) (lf 1135043461982617780) (lf 15435874371))) (node (node (lf 112710479126669) (lf 166029477363750) (lf 8120901717) (lf 3359035)) (node (lf 954862087250813074) (lf 136901614280857) (lf 761889) (lf 3342701)) (node (lf 87421711769739) (lf 7047028807) (lf 1080994218401956012) (lf 10469531676)) (node (lf 88521223381137) (lf 925769) (lf 2072701) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 88859811120682653817520134) (lf 120410953375891) (lf 3293443)) (node (lf 113809185431687) (lf 7717953587) (lf 12765570287955624935450) (lf 3342663)) (node (lf 118208171548823) (lf 8389107757) (lf 66528037642343) (lf 3416479)) (node (lf 121506572230797) (lf 113813212455051) (lf 203417369329714) (lf 131951999451166))) (node (node (lf 84122371432583) (lf 15637881001) (lf 14832836821) (lf 3359007)) (node (lf 792713258540826760) (lf 12416622771) (lf 8389369933) (lf 3424599)) (node (lf 101715631349911) (lf 630857) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 10551960966121102983182) (lf 761933) (lf 112434676557187076642734132) (lf 117659958689846))) (node (node (lf 13624254603) (lf 15906218155) (lf 119311441649815) (lf 3359023)) (node (lf 12013756563) (lf 101717107957911) (lf 778327) (lf 3457383)) (node (lf 1946378259) (lf 113812943986823) (lf 68727060930605) (lf 117657945423896)) (node (lf 270367) (lf 13893189830) (lf 206716307144808) (lf 16643981379))) (node (node (lf 918828892453707914) (lf 1450033) (lf 8120901657) (lf 3522875)) (node (lf 30238650343447) (lf 4094058539) (lf 1917158) (lf 3482023)) (node (lf 120407194820755) (lf 15638012103) (lf 7584194665) (lf 10469810204)) (node (lf 352291) (lf 50033618231379) (lf 1711436585662906428) (lf 133055269191766)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 100066833784966) (lf 981902380739747986) (lf 3482023)) (node (lf 711647915559436422) (lf 92487031301390908245950482) (lf 120410684874907) (lf 3342667)) (node (lf 100615985488019) (lf 103915929829532) (lf 66528037642313) (lf 3383707)) (node (lf 121508719730837) (lf 120410416439435) (lf 16309182643) (lf 12214255651))) (node (node (lf 92919001391241) (lf 368683) (lf 14832803989) (lf 3490079)) (node (lf 1204243) (lf 12685090997) (lf 121510733455517) (lf 3391835)) (node (lf 119309428007063) (lf 1745097) (lf 199018853261354) (lf 126453501706256)) (node (lf 10805829783) (lf 15906480331) (lf 139104664576213) (lf 128655075131446))) (node (node (lf 11476885643) (lf 12684992653) (lf 118761685827734) (lf 3522863)) (node (lf 15944596496403) (lf 12282388631) (lf 6376087631) (lf 3342697)) (node (lf 50029859659795) (lf 118211393151111) (lf 132507057873101) (lf 128653061865496)) (node (lf 270365) (lf 13893157006) (lf 136905641238713) (lf 13825253454))) (node (node (lf 5301739535) (lf 925745) (lf 119311441666201) (lf 3440961)) (node (lf 47830836371475) (lf 172627352502314) (lf 893029) (lf 3539315)) (node (lf 981871590655615114) (lf 15638012041) (lf 132507057856689) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 63227757748243) (lf 139104127525053) (lf 126458467762266)))) (node (node (node (node (lf 13355786375) (lf 133057014022256) (lf 13355786375) (lf 13355786375)) (lf 7046766631) (lf 6241820755) (lf 3162383)) (node (lf 927828394254614662) (lf 133602945163411) (lf 120960977551514) (lf 3211601)) (node (lf 118209782210711) (lf 4094042145) (lf 132506789404873) (lf 3506559)) (node (lf 8117414157133615939724) (lf 981897982156300426) (lf 66528306159701) (lf 15435874339))) (node (node (lf 1138699) (lf 15704883371) (lf 48934106587159) (lf 3227941)) (node (lf 3422773267) (lf 16443220149) (lf 139103053717661) (lf 3375457)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 15772246187) (lf 136349106503696)) (node (lf 10671546511) (lf 15906480269) (lf 136905641074869) (lf 138550679928886))) (node (node (lf 1155085) (lf 3288686631) (lf 5973401673) (lf 3408183)) (node (lf 99516339626131) (lf 136901614297269) (lf 6375989279) (lf 3506539)) (node (lf 6107127827) (lf 1035941177416278150) (lf 139104396091597) (lf 138548666662936)) (node (lf 270353) (lf 925775) (lf 136905574121656) (lf 133054732320846))) (node (node (lf 2080497671) (lf 132503030833297) (lf 1117012018962530504) (lf 3547567)) (node (lf 47832447049751) (lf 1548349) (lf 196819561537574) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 16175169712) (lf 100066161770526)) (node (lf 12081004712) (lf 102158438020455122562727954) (lf 139104060407996) (lf 136354072559706))))) (node (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 3691307015) (lf 120410819158163) (lf 3187075)) (node (lf 87420906365067) (lf 131953274978448) (lf 50033349713947) (lf 3342661)) (node (lf 100615582834835) (lf 8389107765) (lf 128108608413863) (lf 3219847)) (node (lf 103914386186389) (lf 99740291233316286277107722) (lf 203417436708946) (lf 10604027934))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 14832804051) (lf 3293463)) (node (lf 97316510998665) (lf 4094074931) (lf 8389369947) (lf 3342675)) (node (lf 7896026205551422750854) (lf 581699) (lf 136905372803241) (lf 9663963152)) (node (lf 18144022421519) (lf 630859) (lf 68727597867061) (lf 16912449571))) (node (node (lf 5033385995) (lf 90673421238059478307651596) (lf 12617996332616565440534) (lf 3211559)) (node (lf 10403111059) (lf 170427993604118) (lf 1135028616763637916) (lf 3539297)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 68726792478797) (lf 100065759117336)) (node (lf 2214846489) (lf 5302181903) (lf 2039929) (lf 15704342595))) (node (node (lf 112711552868493) (lf 166029477363726) (lf 5973385241) (lf 3391803)) (node (lf 954862087519248530) (lf 136901614182553) (lf 729121) (lf 3285391)) (node (lf 120407194837147) (lf 729161) (lf 1135037413930401964) (lf 113260167282716)) (node (lf 88521290514584) (lf 925713) (lf 68727329235005) (lf 126458199326806)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 133605092909203) (lf 3326211)) (node (lf 113810124972175) (lf 3691405331) (lf 12765570287405265141786) (lf 3162443)) (node (lf 100615582834823) (lf 8389107741) (lf 62129454243881) (lf 3441021)) (node (lf 121508719730843) (lf 129207314784459) (lf 16443662547) (lf 133051511095326))) (node (node (lf 92918464454791) (lf 15637749897) (lf 16443449557) (lf 3408159)) (node (lf 792721505079378060) (lf 12685058227) (lf 8389369885) (lf 3490135)) (node (lf 119307817394327) (lf 696393) (lf 1117024664621220008) (lf 117657408552976)) (node (lf 10551960966121102950414) (lf 893005) (lf 139104933028083) (lf 119858981978166))) (node (node (lf 10403045515) (lf 12685025453) (lf 118211661586583) (lf 3408175)) (node (lf 14161240211) (lf 12416639143) (lf 778319) (lf 3506535)) (node (lf 50029725442067) (lf 127008023060679) (lf 110016382146554406048989228) (lf 119856968712216)) (node (lf 2214830105) (lf 113813011087502) (lf 206716307144792) (lf 16912449603))) (node (node (lf 1171471) (lf 401453) (lf 136903762043093) (lf 3350935)) (node (lf 47830836387863) (lf 4094058523) (lf 1982694) (lf 3359091)) (node (lf 120407194820747) (lf 13490512009) (lf 7584194609) (lf 126454307012636)) (node (lf 417827) (lf 63228026200147) (lf 1711436585126035516) (lf 136353804124246)))) (node (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 126455112851590) (lf 1089988771796639890) (lf 3514795)) (node (lf 927820697673220230) (lf 100617462112403) (lf 120960977617098) (lf 3457359)) (node (lf 118208171532435) (lf 138551150149804) (lf 66528037642281) (lf 3408255)) (node (lf 6936696433977169445004) (lf 129206509461643) (lf 134156727763122) (lf 13825064995))) (node (node (lf 110511187435657) (lf 352267) (lf 16443416725) (lf 3522847)) (node (lf 1812127763) (lf 12416622741) (lf 139103053766861) (lf 3490139)) (node (lf 119307280490633) (lf 1745101) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 10805829775) (lf 13758980237) (lf 139104664576181) (lf 131953610063926))) (node (node (lf 13624369291) (lf 15906349229) (lf 118211594469526) (lf 3162419)) (node (lf 46731190542357) (lf 12282290327) (lf 6376087583) (lf 3359083)) (node (lf 2080595979) (lf 127007486173319) (lf 132507057873069) (lf 131951596797976)) (node (lf 2214797329) (lf 113813011087502) (lf 136905641107641) (lf 126457662455886))) (node (node (lf 2080497675) (lf 7583703085) (lf 136903762043033) (lf 3473729)) (node (lf 47832446984211) (lf 172627352502298) (lf 958565) (lf 3277173)) (node (lf 981870491076804746) (lf 1044953874296258696) (lf 16175169768) (lf 136349911810076)) (node (lf 1417385) (lf 63228026183699) (lf 139104597410012) (lf 128657491050586)))) (node (node (node (node (lf 10134610055) (lf 136355548954736) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 7852433491) (lf 3211535)) (node (lf 1187857) (lf 100067639189650) (lf 120410617757850) (lf 3244369)) (node (lf 118209782145159) (lf 21475328048) (lf 132506789404841) (lf 3539327)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 66528306159669) (lf 15704342563))) (node (node (lf 1812062219) (lf 1417261) (lf 47834326425623) (lf 3260709)) (node (lf 5570256915) (lf 16443154581) (lf 139103053652125) (lf 3408225)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 129758144315562) (lf 138548129792016)) (node (lf 720663361889681550) (lf 1062970472097464460) (lf 139104664330421) (lf 13825065027))) (node (node (lf 86321394720907) (lf 3288686607) (lf 8120901719) (lf 3424567)) (node (lf 117108525670547) (lf 101717107875993) (lf 778273) (lf 3539307)) (node (lf 6107127819) (lf 1035945575462789254) (lf 139104396091565) (lf 86871887822876)) (node (lf 88521357631641) (lf 647185) (lf 136905573990584) (lf 136353267253326))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 977398781112287384) (lf 3178821)) (node (lf 47832446984199) (lf 499765) (lf 1612345848116068390) (lf 3375481)) (node (lf 85837127663781805736280076) (lf 50033081278475) (lf 16175136944) (lf 10603749406)) (node (lf 1368103) (lf 120410953392339) (lf 1139544861982818492) (lf 138553095848026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a414c40b08a1 0x13f2415c81f07ba 0x1c54364482d83d6 0x18b638a862c8d93) (w 0x20c60d5882f8ce2 0x1b2c328c7030ca1 0x20d602883d29067 0x1d5a41bc7150ce1)) (q (w 0x6aa41cc81f08da 0x132c0e6883b82b6 0x19ea41ec7fd0f22 0x20fe192867b8c32) (w 0x18d419286170cf1 0x210e38187009083 0x7c1ea48458cea 0x212623a8338908f))) (q (q (w 0x1b02425c7150c99 0x180a380c7010e06 0x1c4a426c61b0e26 0x180c35e884f8e2a) (w 0x214e36486fe90a3 0x1c92332c7150cc9 0x190242ac78d07ce 0xcc40fa86850d76)) (q (w 0x216630a86cc90af 0x213c37f485b8a02 0x193242ec603109f 0x217e192864d906e) (w 0xf32430c393092d 0xd4c1e648638676 0x219e02783d290cb 0x18da434c38b07a5)))) (q (q (q (w 0x2341ea486b8c32 0x21be104826490db 0xf52374c84b0dd1 0x9d419248718042) (w 0x1fe4254877290e7 0x21de38e860290eb 0x18dc30186190e3d 0x194c37686328c6f)) (q (w 0x217e42f826490f3 0xf5243dc3030ee5 0x23c1ea487d8676 0x2206088845490ff) (w 0x220e26584cd0fc5 0x734442c15b0359 0x132c2688784910f 0x222e11c82669113))) (q (q (w 0xa5431c87050cad 0xc1418f465783ea 0x223e43c81ac911b 0x17e2448c2ad053d) (w 0x19c2126c24b049a 0xc8417a88938cca 0x225e2a98576912b 0x178a44cc5530a7d)) (q (w 0x16bc2cb489b88ee 0x1c2c38686be913b 0x228629285da913f 0x228e08684750279) (w 0x1b0a452c2df0275 0x229e33c86c38d8a 0x1a6234bc6ed0d2d 0x184c32f46998d8a))))) (q (q (q (q (w 0x1c2c38686728c27 0x22ae38a86b29153 0x185c33548ad8d7a 0x199e3868666915f) (w 0x22bc35b48b18c5e 0x1c6638c8602915f 0x22ce25b83890939 0x1f4a424c4711091)) (q (w 0x194a45ac00b0122 0x19dc13488b78c2a 0x22ee048800a9173 0x5ce0ba800902e5) (w 0x196a0bac4cb0ffd 0x21142e7465b8e2a 0x22fe32d8670917b 0x1ab2460c28905ed))) (q (q (w 0x18c631886ad8e06 0x1c6a354c7150d51 0x194e30186530dda 0x186432a48c384d2) (w 0x231625b83388cab 0x231e3d6845f0f75 0x1c2a464c6a90d79 0x185c31a48cb8e1a)) (q (w 0x18d623b85de8c2f 0x190a466c67f0661 0x126a308c1f50c22 0x16bc2ef46438196) (w 0x23464538322919f 0x15da469c40d08a5 0x1c3435a48d58aba 0x205428d882091af)))) (q (q (q (w 0x236e1a983d491b3 0x176a46ec34907a9 0x1a5c31948df8b5e 0x1fac28d87e691c3) (w 0x23962ae857c91c7 0x252328c6510cbd 0x197e1ea83cd00a6 0x1de2473c395092d)) (q (w 0x1c4a474c3050606 0x1c4e3018323106e 0x1e0a41bc3030edd 0x39a475c4cd09a2) (w 0x12e40cc48ed8562 0x9a443c81ae91df 0x11c4201845291e3 0x884111857e91e7))) (q (q (w 0x1c76362871c91eb 0x15fa47bc637035d 0x14fc27848f986e2 0x14741bb48fb80ae) (w 0x92c12b853e91fb 0x1b5e38a86d691ff 0x15fa480c35707a9 0x8e417c49038a16)) (q (w 0x9cc19249058612 0x9cc45c8324920f 0x24261f5849e9173 0x1bca374c6e90ae5) (w 0x1c5437746f38e06 0x15f238ac6710ddf 0xd541ea490b8a82 0x7dc0fd82ea921b)))))) (q (q (q (q (q (w 0x82445c8730921f 0x133c26587d3011e 0x82445c491180de 0x245636b87089227) (w 0x1976378870d0cb9 0x174248bc22d06ed 0x9c1ea49198dfe 0xc8444982f69237)) (q (w 0x22e60ee88b8923b 0x18e448fc7050c09 0x173a490c1f50006 0x11b42e749238b3a) (w 0x249e2cd8790924b 0x15f2378c70d0de1 0x8e4135492984da 0x24b61b980389257))) (q (q (w 0xc8a493c9270f25 0xc14326c2670c9a 0x1814001492f84e6 0xe541e946058c0e) (w 0x24c62cd858a8c0f 0xbe2499c70d0c9d 0x24d619088939126 0x1eaa49bc4cf0fb9)) (q (w 0x133c3e94939899e 0x824163493b8996 0x186630c866c927b 0x19b625783090bd9) (w 0x198249fc2090a01 0xe4c1eb46618c2a 0x250e1c983d29283 0xe4c4a2c4cd0fa1)))) (q (q (q (w 0x1f6a4a3c4cf1106 0x143448c494987ce 0x185630a86769233 0x19de26784d10f01) (w 0x24724a5c8890726 0x1854375491d8606 0x1bae17e85fa8c2b 0x154c2fb494d8b32)) (q (w 0x2546148891c929f 0x1df24a9c4d10e85 0xa442c6495589a2 0x231625988c492af) (w 0x133c4a24959892e 0x1ba63748266928b 0xb124adc42f0b81 0x17ea4aec321117e))) (q (q (w 0x1bb436d495f8b32 0x17da4b0c6690db7 0x1b324b1c5fd057a 0x198628082c30cc2) (w 0xbe2366c2390a6d 0x1b624b0c53712c2 0x10a420b49658e1a 0x25a61a583d492cf)) (q (w 0x25ae17e85410bf9 0x15da4b6c61905e9 0x24cc36c496f8a3a 0x24c26588b48db3) (w 0xb0a45ac93b0782 0x9b42bf49338412 0x25ce26587f492e3 0x1f5a4bac4cb0fed))))) (q (q (q (q (w 0x1c143514977899e 0x1c1434746a38cfe 0xcc41c1867f0d1f 0x25ee1c9849e92f3) (w 0x25f613a82730e71 0x17ba4bfc5430bdd 0x25a419c4915922a 0x260e205849e9303)) (q (w 0x13fa365c7030d95 0x115a381c2651066 0xce2419c0250052 0xdac2294985885a) (w 0x14b24c4c35d130f 0x262e2bb857d0452 0x126a4c6c35508ad 0x9924c7c339085a))) (q (q (w 0xce2328c2c70ca2 0x1504494499186d6 0x26561d9849a9327 0x170a4cbc4270671) (w 0x26662ed85e30572 0xa12231c4630b9d 0x14aa0fbc28703ee 0xa162ed85df045a)) (q (w 0xf3a143c6db0a6d 0x1c242f7499b803e 0x247c33f461b8c36 0x248233fc3310006) (w 0x171248fc28b051e 0x16024cec5f3057a 0x10bc2fb499f84da 0x268e21284969343)))) (q (q (q (w 0x13a24d2c4cf0fb1 0xcdc26348d191a2 0x102c22944c5898a 0x22064248880898f) (w 0x177a4d3c3930799 0x115a4d4c5db045a 0x22fc1924987930e 0x265424f49ab858a)) (q (w 0x136c07781aa932b 0x26be386862e935b 0x213e301884f0b9d 0x214427449b18b36) (w 0x26ce46b871690a3 0x129c4dac6030912 0xdfc33f49b78996 0x22c417c49b986f6))) (q (q (w 0x125c02b839e9377 0xc3c19049bd8936 0x22f645e8320861f 0x1aca4dfc3b90acd) (w 0x10e230dc4890c36 0x172a226c44f089a 0xea359c50b0b32 0x8ac4e0c01d06de)) (q (w 0x271628d857e9387 0x19fa35ac9af0d69 0x240a1f9c3f307da 0xc942e889af84da) (w 0x15dc12989be938f 0x5240d549c98afe 0xce41ff839c9397 0x2bc00c803a939b))))))) (q (q (q (q (q (q (w 0xd4c22b40198166 0x2746253848c939f 0x13a2433c05710cd 0xe2456c48b115a) (w 0x19bc34a49d38456 0x275600183850c1e 0xcc21e8c06f07a1 0x2aa4ebc68707b6)) (q (w 0x276e04389d980be 0x1c76301871d0d5d 0x13a24eec6371075 0x1c5c30149df8d7e) (w 0x278e253885093c3 0x180c385870d0e2d 0xcc238bc5e90e17 0xb409d46878d0e))) (q (q (w 0xb5616a845293cb 0xf4a4f3c8a90bdd 0x1b1435749e98112 0x1c6e38d86028d5f) (w 0xbec4f5c6190e3d 0x19f433149ed8c06 0x180c162871f0cc7 0x114401384528cfb)) (q (w 0x27c60ed885093df 0x27ce1e980230799 0x266e4c683551335 0x27d64f7835d08a1) (w 0x27de1e689f306bd 0x11024fcc0fd0355 0x143427d471d8e3a 0x1b04356844293f7)))) (q (q (q (w 0x1a0e34183308d83 0x17da4fec51b0bb5 0x20d429f49ff8b5e 0xbee0ad82fa9403) (w 0x165a501c38b13ed 0x11fa502c5b30532 0x56c2464a0785c6 0x115c08984809413)) (q (w 0x1a141984a0b88a2 0x217642e85d08d0b 0xcc2506c2490af9 0x11e42ef46a38d46) (w 0x28462858576941f 0x1b1435b4a1389f6 0x1b164f586028d6f 0x13ea4f5ca0d0a7d))) (q (q (w 0x3f41624a0d8a16 0x67e035819e942b 0xbda50bc0e30871 0xe5c50046c58d8a) (w 0x180c4d9848a9403 0x28661a984509367 0x23b250dc51b0aed 0x22d444448ed8186)) (q (w 0x2676219899c916b 0x16aa28cc4f30a31 0xca41c345ab89ee 0xe161948384870f) (w 0x16b21c1c3290705 0x13dc2d445ad89ee 0xa560f782948b53 0x153a2a8c4f50aa1))))) (q (q (q (q (w 0xcac1fe454f89ea 0xfe619583f887fb 0x8321fdc32b07f5 0xc9c1a3420d83d6) (w 0x23ce08488f2868f 0x20ea47ec34b11f9 0x132c4e8483b89ae 0x221e268888693a3)) (q (w 0x275232bc1ef0cad 0x244444449d58652 0x26e619489b89223 0xfca4f1c4cb13c5) (w 0x132c45643f38656 0x18363068002915b 0xa307c60f0005 0x182c00146098c12))) (q (q (w 0x182e31c81f48007 0x7d231cc63b03e9 0x18fc0fa463b8c7a 0x7d632081f48c7b) (w 0xcc2123c64b048d 0x1c7c30143318d02 0x18ae386862a8c07 0x1a22123c6ed048d)) (q (w 0x1c1430e463f8e0a 0x188638286208c3b 0x1822320c7050c89 0x1c1c31c46098e0e) (w 0xcc638383308c73 0x1a0a31dc6fd0c75 0x1b9c00146458dfa 0x18f6373863c8007)))) (q (q (q (w 0x1a4a313c6bb0c4d 0x1aec352464b8d76 0x183635d860c8d03 0x183a341c6bb0d09) (w 0x136c4fc460f8cde 0x1a1602a88fa8cdf 0xc82166c2cd1121 0xee42be46898606)) (q (w 0x1a962ae898a8d27 0x1aee288851310ad 0xbda373c84d0ce1 0xe4424e46ed860a) (w 0x1c160a482f68dfb 0xe244fb47078606 0x1c7e33182c48e1b 0x23ee1e488e10359))) (q (q (w 0xf344fcc0530741 0x94c2b34a1d87aa 0x159250fc5770afe 0x183a2b2c5fb04ae) (w 0x28860d780fb01ea 0xf4a186c30d0c21 0x16c44fe4a2386f2 0x289e3738324944b)) (q (w 0x1052514c9e70645 0x87c3084a2b8196 0x18de31b81aa945b 0x28be19288450ba1) (w 0x15f42bb826d0a16 0x1a9e30786a69463 0xa24519c3eb0b2d 0x28de28d89c8946b)))))) (q (q (q (q (q (w 0x15fc2a0826d1451 0xa02514c51b0aee 0x15f42fe851f049e 0x115a51cc55d0aee) (w 0xfdc4dc4a3b86b2 0x28fe38585ec947b 0x186e2a1837d0c35 0x17ba520c6e70641)) (q (w 0x29161368a439216 0x14c002835f07a9 0xc82523c9f70742 0x3c42214a49905e) (w 0x153c34186e29497 0x1462122c2450dc7 0x2902369c6390da6 0x152c42b4a4d8606))) (q (q (w 0x1a341a34a4f8a9a 0x15942fb4a518c1e 0x1272529c5b90acb 0x17da52ac379028e) (w 0xfac2294a578b72 0x296e15e85c094b3 0x17f252ec02308ad 0x234252dc5f714b6)) (q (w 0x1a8c1fd4a5f83aa 0x1a8e1be89b487f7 0xce24dac10d08a5 0x17f4530c4bd097e) (w 0x2996281857694c7 0x299e2be824f0bf9 0x29a62da8401142d 0x2682535c6110dc9)))) (q (q (q (w 0x29b652d89a1885a 0x1062537c1db0641 0x29c622a84510196 0x1b842a74a73869e) (w 0x1b861b685768a9f 0x142253ac10d08a9 0xd3c2844a778422 0x111405d83fc94f3)) (q (w 0xe6424e4a7b8882 0x126a53fc16b14fb 0x1ae42584a8182ce 0xedc05544b18c8a) (w 0x28ee08f8a3a8d73 0x1142541c5f10aed 0x227c2744a85869e 0x13a2543c5ed113f))) (q (q (w 0x1422544c321114e 0xd3c28e898705ae 0x2a36125823a9517 0x8c2547c16b1305) (w 0x1b042744231806a 0x297e1818a5e8d83 0x1152548c26d0161 0x1b842284a9386b2)) (q (w 0x2a5e1b88896952b 0x17e254ac553152a 0x3640694a998b1e 0x127406784169537) (w 0x2a7e13d888c953b 0x1102550c3050e25 0x9ec18f4aa387d6 0x17b42d385a5149e))))) (q (q (q (q (w 0xcd45394aa58bde 0xccc28e8a1e94e7 0x2aa60748a58954f 0x296a555c3790939) (w 0xe7c24e4aad8aba 0x105c00480cf155f 0x25341904ab1937a 0x2536301867b109e)) (q (w 0xce2559c23305e9 0x2a4a55ac4b9096a 0x154c50d4ab78236 0x2aee1a884549573) (w 0x115255ec55d0bed 0x15da55fc34f08e6 0x149419c4ac18aaa 0x11cc23783389587))) (q (q (w 0x2b1e08f8a92958b 0x2b2623d84790671 0x27f4565c4331331 0x2a7424b4acd8a36) (w 0x156c47f85fc953b 0x2b461828320959f 0xc8a569c1690935 0xa2416c4ad5860a)) (q (w 0x16ec16e85dc95af 0x15be2b785ee95b3 0x2b6e38c86f30b0d 0x177a56ec2250afd) (w 0xaf42e14adf85ba 0x2b8e18985fc95c3 0xb842f14ae58ab6 0x178a574c52315cf)))) (q (q (q (w 0x154c2938579044a 0x2bb601a814295d7 0x170a577c50b112d 0x28f2578c52b03f2) (w 0xc1446843ef87de 0x2b7e2d98ade947b 0x1602579c8c513fd 0xc14514458184fa)) (q (w 0x2bd612b85fa9453 0x2bde1dc83b5092d 0x2b1257cc4b713fd 0x2b1457c840b15ee) (w 0x2bee03180a895f3 0xf3257ec0b70c19 0xde44314aff8716 0x1aa445584410912))) (q (q (w 0x2c062aa833890c7 0x2c0e1e6836b13ed 0xd1a582c42510c1 0x183c4ea868d065a) (w 0x122c00b8047016e 0xcb622184410912 0x1a361aa884708a9 0xe12583c08907ad)) (q (w 0xf32347c8cd0d1e 0x11845254b09872a 0x2c2e13d86109497 0xce2529ca530671) (w 0x127252bc8c514ae 0x5c1a34b0d956a 0xcb21a3c4430882 0xd24538432d87e2)))))))) (q (q (q (q (q (q (q (w 0x10b45824b0f866a 0x2c461a583cc960b 0x17b2589c39310c9 0x1c042744b158b36) (w 0x2c5e19a84c28e03 0x6ba585c2771615 0xfc44314b1981fa 0x1a0c37c85a890c7)) (q (w 0x2c6e03783d48b53 0x16a258ec3b31309 0xf4a58fc2ab0842 0x4642294b21872e) (w 0x2c7c2f44b23881e 0xed42bb4b1f8bde 0x2c9e28d8865164b 0x2ca619c8525143d))) (q (q (w 0x280a595c40f08a5 0x268419c4a038666 0x1b1a4d0c553152e 0x2b742ee4b2d907e) (w 0x21944fc83d4965f 0xcdc23e49f986a6 0x3f441d4b318666 0xccc1a48a1c9667)) (q (w 0x2cde157829e966b 0x165a50fcb25143d 0x154c2be4b258b32 0x2cee1d989969673) (w 0x1af435488ab0659 0xe0c299432d89d2 0x2cf6203849a8d53 0x2b4a59fc2130a11)))) (q (q (q (w 0xd5c2844ad38822 0x109420c4b418426 0x11540658a189687 0x8842844a1986a6) (w 0x33c06389ce968b 0x2ab619b8aac968f 0x2d2629182e70bc5 0x1772110c2210429)) (q (w 0xc925a5c52305c2 0x210c33885d10ae2 0xf522b8c719109a 0xfc42214b4d869a) (w 0x29d64248a74969f 0x11025a8c163037d 0x166c45e4b5387e2 0xd242078450917b))) (q (q (w 0x2466426891896ab 0x1142457c8af05f1 0x28725abc40b0692 0x2d66199836b152e) (w 0x14942bb85f10bb5 0x2d762dd85de96b7 0x17e25afc3b90bf1 0x186417c4b618b6e)) (q (w 0xce41dc857696c7 0x2d9e21785c296cb 0x2da61b882290a5d 0x293e2d385a5149d) (w 0x2a5b5c1510915 0x11525b6c0250196 0xf9c3944b6f86aa 0x28f62538a3c96e3))))) (q (q (q (q (w 0x2a5b9c3dd0f55 0x165c3dc4b7582c6 0x2de61ef872896ef 0x127a5bdc08f16e1) (w 0x2df620684570796 0x1d1a5bdcb7b16e5 0x1eec463846d021a 0x2e06373888c96ff)) (q (w 0x26341aa849507ad 0x2e165b987b69707 0x2dda5bac16516e9 0x1eda5bbc5990b36) (w 0x11b45444b7196e2 0x54c0ab860e9513 0x2e261858320970f 0x2e2e13782710c15))) (q (q (w 0x2e36182889315a9 0xc825c7c4a914bd 0x9c40fa4b9185fe 0x8bc2f14b9384de) (w 0x8824e1c9c11386 0x12a445642218042 0x12740678496915b 0x2e5e18885fa972b)) (q (w 0x28aa45ec3051179 0x219c0054a2b884a 0x2bc11389c09733 0x143451749c18156) (w 0x214c27f4a2f84ea 0x682429c50d0ba2 0x62060c19d0182 0x66059822f06ea)))) (q (q (q (w 0x2e6e12782530bf9 0x1aa5cec24f0af9 0x1ae0cc819b04aa 0x2e7e0a584d70359) (w 0x22cc5d0c34b0671 0x2e9627c84ec9747 0x211c0054ba79296 0x1e244e78b4706a6)) (q (w 0x23ac1ca8495174e 0x211e26888890cee 0x2e9e33b886511d5 0x13b25d4c0c70015) (w 0x2341e74bab8a62 0x1c2433643cf86aa 0x165c17c85990cca 0x19b629f84ef0466))) (q (q (w 0x126a436c35510d9 0x1bfc4924bad918a 0x46408f800a975f 0xf325d9c8eb1763) (w 0x2b2c2ed4bb58712 0x2ede14885889597 0x2bc64cc8af10509 0x23ac5dcc40b09dd)) (q (w 0x2bdc3364bbb9112 0x114c21683090672 0x219c00580c7019a 0x269c1a48ab50ebe) (w 0x21844cd849f028e 0x1e4c5d2894b1776 0x13e4444867711d6 0x269c1a489588cdb)))))) (q (q (q (q (q (w 0x19dc475894b1772 0x18ec34848619112 0x161c32e82c69337 0x13b232ec5db0b32) (w 0x19b627c866d10c2 0x2eba430c94b09e1 0xb1c2cb865b0b32 0x142400581ff0192)) (q (w 0xce41ea8371003e 0x1e444a9842d12aa 0x212424d80e91766 0x20a44e78847158a) (w 0xe241ca88610816 0x19b43c483531112 0x1e245d388eb0cee 0x99a336c4d10cda))) (q (q (w 0x224c19146778caa 0x2186181895c908f 0x2a444cb4308a9 0xdac1ae48938192) (w 0x252e4c4845691d7 0x5b40054953881a 0x255649d866d02de 0x2a4c4c995131d)) (q (w 0x2e9e08d898f822e 0x2ebe2c6883f0de9 0x1fec0ee82730522 0x22d4047840f0e62) (w 0x19b44e783eb07aa 0x1ebc441893b06a6 0xa3c103860c916b 0x2e4416282c71726)))) (q (q (q (w 0x1b7c33d8663064a 0xe5c3fb82390a72 0xf41eb81db06f2 0x4345d381bd0e9e) (w 0xc643d788b501d2 0x220c49d866d06a6 0xe5e3e1879b0fe6 0x23c39881dd1225)) (q (w 0xc643d783d500de 0x23c45c8730916b 0xed41e94bb380de 0x28ba5ddc98b1773) (w 0x2ecc5dd87f909be 0x82442484770ffa 0x248226fc4590692 0x3c05c828b0a26))) (q (q (w 0xb0c27f8235046e 0x1b241328269058e 0xc94338884b0cb6 0x8bc0584a2f8412) (w 0x2ece2bf87310a5a 0x1fe4517826d04e6 0x1e6c3f987fd10a6 0x2702429c2090f86)) (q (w 0x9cc39883d3076e 0x2eee3648500945f 0x28bc5dec3250ce2 0x76c4888853158a) (w 0x82422c84df0e9e 0xd2419d83190f5e 0x8245de44df916a 0xce4479800a90a7))))) (q (q (q (q (w 0x2c41da804d1386 0x1cc41e9857d015e 0x9b413a82730ff2 0xd5419d891110a6) (w 0x59400549c38692 0x4344da81bf019e 0x1cc43a7876b011e 0x28be0ee81db03aa)) (q (w 0x9d41398bb30ff1 0x270c488885304da 0x137c51783490676 0xc643d788b506aa) (w 0x25cc441893b0cda 0x76c3a74397872e 0xc0c0e9832289bf 0xe5e265839683a7))) (q (q (w 0xd544c6842508a9 0x9cc0eb8852916b 0x2446049890090a7 0x270e22989871311) (w 0x8dc3064a2f881a 0x186418f82f91726 0x1b44147828b0cf6 0x198610485010cc2)) (q (w 0x1932368c6d90a6d 0x19b25d9c2390606 0xdc42844bbd8376 0x14fc1dc84ef0672) (w 0x244c4bb4bbf893a 0xe3c4e683710a12 0x8cc11c89a5177e 0x257a5e0c3ff0816)))) (q (q (q (w 0x1bc43b3858b0976 0x193c3f082fd0606 0x2f04133892f0c9a 0xfac20589370522) (w 0x115c22a81dd04e6 0x22c01080230e5a 0x1f440378397000a 0x2ef418c8939099a)) (q (w 0x1d9a327c4cf0cda 0x19343f083030976 0x11525e0c273125e 0x13bc19c834f177e) (w 0x8e44d2853f0772 0x1cb424e81dd1782 0x2c043805300a2 0x1bc1cb83ff081a))) (q (q (w 0x19b45de84cd0fa2 0x22e25dfc64f099e 0x102c5df48b983fe 0x2c043872d1172) (w 0x19b432789c3081a 0x133c3e8806f072e 0x26aa327cbbd099a 0x6f432747d184e6)) (q (w 0x263c3a6464f8cda 0x22ee04988ba9173 0x193a4c7c1bd0cd9 0x1fc245dc66d1176) (w 0x19c45d186ef1262 0x1fbc48983250fce 0x1632489c2730f5a 0x9cc56a86710dde))))))) (q (q (q (q (q (q (w 0x2b241b7813c9263 0x24c43f888b3118a 0x3143f682911226 0x127c21383eb0822) (w 0x1eb403783cb172a 0x1fa45d987688797 0xf34248839300d6 0x1ae062872f04e6)) (q (w 0x1fc418184bb0ed1 0x1fa411c892f0c9a 0x9cc24f849b0726 0xf2c5da806a9167) (w 0x1cbc0ee88b30e9a 0x22ec0b6831916fa 0x24403784cd072e 0x263c336864f011e))) (q (q (w 0x1fb4377895680d7 0xc941f584110ce2 0x1eb40ec82731166 0x5b418c8b7d0e5e) (w 0x23c03784cd072e 0x1ac4c7866d0c9e 0x193c04880930016 0x19844bb406b8cda)) (q (w 0x102c22b833b06b2 0x24e40068951126e 0x1e5c3b381d50606 0x2c5c187d50f7e) (w 0x59c0a38319099e 0x1ac1cb81bf02de 0xcec28041d98cda 0xf5c3f382010797)))) (q (q (q (w 0x18341c984eb03ea 0x8e411a82370fd2 0x19c433286c905f2 0xc843f6828b051e) (w 0x7541818951123a 0x2c3d68769001a 0x25143cc87c10fca 0x51c0b3816f03b2)) (q (w 0xe5c33681bf0632 0x246a0ecc06b099a 0x181c005894500d6 0x7640358397128a) (w 0x46c303800a87af 0x82428489768c9f 0x1cb4139865103fe 0x8e41b883730156))) (q (q (w 0xe6421689a50672 0x127c24d8995009a 0x255400580e908a2 0x193c49c84cf0236) (w 0xf5c08e839700d6 0x672328c1d90cda 0x1cb402f87e10976 0x1f443b382fd060a)) (q (w 0xce2330c86112ba 0x13b421986ef869e 0x126c4ca86510732 0x24dc20589830b2e) (w 0x76c33082890522 0x2c4aa89390e96 0x474086811b0c9e 0x19b40ec80e907ae))))) (q (q (q (q (w 0x76603584cf072e 0x165c27684331301 0xc1425d87f087af 0xa44430895d0ed2) (w 0x76c1c983d70fda 0x1d3424f849b132a 0x32406589450f5a 0x6fc0748117020a)) (q (w 0x1ac0ec816d0632 0x1ae26683970cda 0x76610582031241 0xe5e03581b30cd9) (w 0x17ec2fc83b90985 0xde42a0853e87af 0x1ac0da866c8ca3 0x1b241e583d48cc3))) (q (q (w 0x70419286710412 0x193a364c27500d6 0x1b2426587af022e 0x2a327c66d0632) (w 0xf4c20687d1872a 0x193c430c9c3121a 0xc6426586c90f5e 0x162a327c66d072e)) (q (w 0x195413246c98de2 0x22ee0da806a9167 0x2182489c2910585 0x19b41cb806b036a) (w 0x248626587ae923b 0x193c48e88db12e5 0x247622483d48c9f 0x217a497c4cb0ff1)))) (q (q (q (w 0x25d42be823904da 0xce41e9838b076a 0x193c497806b0382 0x248446d89730412) (w 0x19b448e89870632 0x24c626587fa90bf 0x5d24a8c2091775 0x5d617e83050bf6)) (q (w 0x10bc4a886710642 0x115c19d885f085a 0x248403581c1123a 0x19b446d89730632) (w 0x1ac0e0832090bf 0xb0c148893092a3 0x5d44a886710cb6 0x8242008429084e))) (q (q (w 0x9b4285870282eb 0x25d42be85770472 0xce41e9838b076a 0x115419d834902ea) (w 0x25cc104885f08a6 0x19b418c892111b6 0x1ac0da864f125e 0x198443041758cda)) (q (w 0x11520bac39702ea 0xbd21cbc37106da 0x1994161864f84ba 0xc0c19086710cb6) (w 0x9cc39681e10ece 0x133c1488baf0382 0xfac18c89390382 0x6cc4e1840b126e)))))) (q (q (q (q (q (w 0x5d449d866d00d6 0x133e0b68a2e82eb 0x5d633688bb02e9 0x23aa32dc5f315c1) (w 0x198622b84530046 0x2b52381c8f90671 0x6dc0ba485f84e6 0x12720bac06b0cda)) (q (w 0xf4a430c1670976 0x8e43f488bb928e 0x1ac0e083030c9a 0x23ae13a8175128a) (w 0x22ee0ba88bb1289 0x23c0f088eb0ed1 0x1ac33683e70e5e 0x23ae2668175128a))) (q (q (w 0x49600280090249 0x8e43f4894713e5 0xc8c338866505f2 0x5b43b4800b0606) (w 0x7040a3816702de 0x133413a8883128a 0x24860ba866d00d6 0x24045d184070015)) (q (w 0x1cbc24d88530fce 0x77c0f084bb0e9a 0xc0c18287690fe2 0x1cbe18c87ad0676) (w 0x214e33886d70a71 0xe541ea872f0646 0x25140e083d306f2 0x22ec3f482391106)))) (q (q (q (w 0x9d4475806f1242 0x5d4336806b099a 0x23ae21384168e5f 0x1cbc0ba84cd0fd5) (w 0xa440e088948e5f 0x157c062819e912b 0x17ec24d85fd12ce 0x1fc43b481e10976)) (q (w 0x225417e83050606 0x3940cf48958fda 0x2b4c21485b70abe 0x12ec2fd849b0bfa) (w 0xc0c3b481df03c2 0x214c4a8419f85fa 0xde445d87e90472 0x5d44a281b707a6))) (q (q (w 0x1fc2429c66d00d6 0x22544298305033e 0xe241ca87e90472 0x1cbc3d683d31176) (w 0x6cc0db8319128a 0x5d4441866d00d6 0xce42028bac80d7 0x1ae266806a82eb)) (q (w 0x67e145830705e9 0xd7a0d9ca0d0bb5 0xdac1af41b786da 0x53c06a817c860f) (w 0x53e292857681ab 0x1ce2336c2750dd1 0x20c39246e987be 0x1cc396472f80ea))))) (q (q (q (q (w 0x23da397c72f0f02 0x19405948538106 0x22561ee87809107 0x22ee3eb83dd101d) (w 0x24863c081490ecd 0x24be3c681490ee5 0xf2244ac8950f19 0x24c63ed880f0682)) (q (w 0x180a2b9c2750ae5 0x24e6182893792da 0x106249dc57d0f6d 0x173a249c493084e) (w 0xd5c01547018e02 0x251e2138414928b 0x25224a8caf50bed 0x12a43bc494987be))) (q (q (w 0xf743fc4955894e 0x1d024b3c7d312bb 0x1d3a4b6c77708da 0x15e24b9c7fd08da) (w 0x103c4a549758aa6 0x26061ee873892ef 0x263e24f8995073d 0x1d2a4d2c57f0f6d)) (q (w 0x12bc3ff49ab87ba 0x1f4a4aac9550ed6 0x16bc2fc4a0d87be 0xdfc1bd83f295c3) (w 0x2bd62cc8a3286ff 0x25264a489810e59 0x48622989ef0241 0x17e24c0c16b0939)))) (q (q (q (w 0x2340054b7d8626 0x7f25d7c0891707 0x2ed613e8bb384fe 0x15e25ddc0370279) (w 0x15c0b84bbd8a36 0x2f06379858c977f 0x13a25e1c06b13e1 0x2b243a181db165a)) (q (w 0x16ec03585db08b2 0x149c56e4b2d8942 0x2f1454185dc978b 0x2b742f14a838a4e) (w 0x16bc57584f095bb 0x16ec2ed4bc79352 0xd9c23083fa9793 0x13a414883b101ae))) (q (q (w 0x2dac06a817f02fa 0x22ac31586c305ee 0x19c433986790cca 0x1d7c18181510642) (w 0x12844628a610f0a 0x1df403581db0bf6 0xad417282dd0e86 0x14942dd87870efe)) (q (w 0x35e2a985f881ab 0x16ec5e480d50bbd 0x290206acbc703fa 0xbf4188875f039e) (w 0x157456487430bf6 0x5f62e9806b0bee 0xce42ae8929171d 0x298421687850ebe))))))))) (q (q (q (q (q (q (q (q (w 0x7f4035817d118a 0x35422c85270a4a 0x15fc1368b2c81ab 0x7f20bec5770aba) (w 0x5f606a817d1506 0x225c59785af09e1 0x17720bfc0d503fa 0x5fc2dd85fb056a)) (q (w 0x123206ac0d502fa 0x232c355417d86fa 0x29c4003835c82ff 0x1ac51e43b18832) (w 0x1aae25b85f68c57 0x176411683710a5d 0x8340f882948a5f 0x2f430686490cb2))) (q (q (w 0x99c17a82f90022 0x19c4425866504ca 0xbe20f8c239063e 0x212c3328267007e) (w 0xc7c0f886710c93 0x8e432441f18472 0x28f611c85348c93 0x1c72538c4a70f09)) (q (w 0x1c20a4a8380d6 0xf743c6435b86b6 0x2cbe37d85aa965b 0x11525e4c05702f1) (w 0xc4c30042d785ae 0x76c5134bcb94c2 0x216e42d871a979b 0x2f3e22f84610eb5)))) (q (q (q (w 0xa8a5e8c46d0e85 0x164e159859301a2 0x2f4e228836d13e9 0xe125eac3dd0ead) (w 0x13ac3c743859336 0x2f5e1d083d29337 0x149c2bf4bd98666 0x26961ee89a497b7)) (q (w 0x2f760e681dd0e49 0x269a5efc0e10289 0x1dc3074be18696 0x16fc19c4be38d0e) (w 0x2b241728bde8b7f 0x414085800a97cb 0x19418a85fc97cf 0xdd40a24be9877a))) (q (q (w 0x11fa5f5c52d06e2 0x28aa5f6c333066e 0x10cc32d4a2b8896 0x124e06784928cb7) (w 0x2d3a504c4d71411 0x11c45344b4f89a6 0x221626b888494d3 0x21da58cc4db1631)) (q (w 0xcac1fd4bef89a2 0x16a627b85a887f7 0x1c32347c3290d1d 0x13d4527470d8666) (w 0x7660f581d8949f 0x288235dc4f30d75 0x19c5f444db89b6 0xcb6265832c80cf))))) (q (q (q (q (w 0x26604c80050135 0x292a04dc4bd14d1 0x134c5a944cd899a 0x292e2398b0e9443) (w 0x1a8a534c4cb171d 0x76c54446a389aa 0x19e1dd80669513 0x1c4a269c4d310c5)) (q (w 0x7c52e48638606 0x2c3e250849a94bb 0x1cfa5a9c6c309d1 0x20525c7c7e107be) (w 0x11525f4c7e10682 0xf743eb4bf186ba 0x2054286882697e7 0x5d446286fc97eb))) (q (q (w 0x1bf60498b4c82eb 0x17725fbc33f07e5 0x14344114bf9857a 0x166c3f848119022) (w 0xdf429c4bfb8fda 0x2ffe1c989f297fb 0x114a600c55f0af9 0xdd401d4c038852)) (q (w 0x1b61de806c980b 0x170a603c3f10b0d 0x166c40e45c38852 0x10cc5784c099042) (w 0x302e20589ee95e3 0x188e30486230201 0x114c22b836b1309 0x2c3e1f58b0e981b)))) (q (q (q (w 0x17b2607c70b1629 0x1c2457ac48b15ea 0x304643b884d0d6e 0x1e2a609c51f0afd) (w 0x178a60ac78f09d6 0xb125b3c5dd16ce 0xb840fe4c178522 0x46c45c4c1985ba)) (q (w 0x8243d54c1b8876 0x5243b54c1d8fae 0x30860d68885183f 0x1b4611c86d11115) (w 0x2582611c5af0bb9 0x56c60f49618472 0x17562ea85f8983f 0x1d32612c99713dd))) (q (q (w 0x1ed2613c0fd01da 0x56c3af4c298472 0x3bc3d64c2b82a2 0x2212613cc270e8e) (w 0x14da43cc26710f2 0x21e2616c54106f2 0x22cc301487980e6 0x204a617c2091167)) (q (w 0x270a618c7bb0412 0x137447d4c338816 0xd0404183c891f7 0x30de13a8322986b) (w 0xb2261cc1c70641 0x2de05b8c3b851e 0x66c0cb80650981 0x1ed4104880c987b)))))) (q (q (q (q (q (w 0x206a61fc2691116 0x279c4464c41911a 0x310e112828293cf 0x2bc05582270505) (w 0x96412980ae988b 0x56c03981ac988f 0x21e611c88789893 0x1a0a625c67b14dd)) (q (w 0xc2c1864c4d8956 0x12b425586868617 0x31362568c4c861b 0x99413380110419) (w 0x12ac1ee8978989f 0x25fc1f284a7095a 0x25e619186731196 0x250a628c05f032d))) (q (q (w 0x19046274c5380de 0x2fec5db46418c16 0xe544f44bfb8fda 0x31560468900989f) (w 0x2e5262bc6db0a69 0x295429c4c598726 0x295633286d705f2 0x2a8262dc1570c09)) (q (w 0x146c2ee4c5d84da 0x153e31d854e98bf 0x18ee3f588e30afd 0x2902471cb630c05) (w 0x14fa268c4d1039a 0x31862aa8b638716 0x2bd2631c5411435 0x15fa57ac8cb11ae)))) (q (q (q (w 0x1ac3014c658a3a 0xc8c634c67b18cf 0x31b607c860498d7 0x15fa4bac51f12e9) (w 0x12a45b545298a52 0x16b620f85ac98df 0x31c615782b30bf5 0x253a639c5250afd)) (q (w 0x57c4f64c758b32 0x31e621881a098ef 0x193263dc5af0bf5 0x5c2804c7d8106) (w 0xa3c5c586210206 0x82416182c70516 0x1bcc2758bfa98ff 0x19ec5378c7f0fce))) (q (q (w 0x198c38c86cb060a 0x1ac3f88b810c06 0x1fbc3f287990346 0x28f25fdc7ad0636) (w 0x1fac5fd87e91216 0x2e044b2826d04ea 0x242e03587f113c2 0x2b425fdc67b0641)) (q (w 0x320e3018c818cf6 0x198c14780b70d89 0x31fc5c040b78c06 0x1e643f28c8303b6) (w 0x1b2c30186630346 0x18ea642c7e70e32 0x223231dc26d04ea 0x18ec5c04c8784ea))))) (q (q (q (q (w 0x242c3f88c8509f2 0x18ee18d87ad00d6 0x15f447c83b90671 0x2e0610082c29217) (w 0x31b262dc15318b5 0x8e449b4c6d81e6 0x29bc63f831e926f 0x1c6433d86630d96)) (q (w 0x2ce43f54c858c06 0x322618f826d04ea 0x1e643f284d11909 0x1fa2642c7ad00d6) (w 0x3c135823909d6 0xa2c0fa86270206 0xb0c163827104de 0x19543318a6f063e))) (q (q (w 0x180c26880b70cf6 0x1ac3d687990fca 0x244c3318602816f 0x1ac3d680b70fda) (w 0x322429c87e8816f 0xbd417c891f008e 0x19ec18f826f04ba 0x2784301866712ca)) (q (w 0x18ec3cc87e50f82 0x1eb4100820700d6 0x2de64287e7016e 0x1bec2c485ad0b19) (w 0x108c2d5425d8c22 0x31fc236892513e2 0x247c30880770df6 0x9ac132800f04e2)))) (q (q (q (w 0xb0c163891305da 0x195433188430d96 0xc0410486030e32 0x11b44e345ad85fe) (w 0x1fac31080770206 0x9c45c5831d123e 0x9ac132800f04ea 0xb0c163828f05da)) (q (w 0xc043cc87e50f82 0x9d4445462185fe 0x14d41d580430aa2 0x247c27587e90a72) (w 0x184437287c105da 0xbfc3cc83010fca 0x27b40238afc8a6b 0x13ac3f482390a72))) (q (q (w 0x8040fa85350cfa 0x198c4218621040e 0x1c644b2867b0caa 0xbfc18089e10c06) (w 0x2dc3f785ad0fce 0x1eb431d85e500d6 0x14d63e087e50f32 0xfe4306823718ed)) (q (w 0x16242c6859d0176 0x7d434089e10de2 0x198c4898b81040e 0x1fb414886030cfa) (w 0x1e643f287c10a6a 0xbfc180806b0f5a 0x1d321fcc7ef016e 0x176c13a8ac9179a))))))) (q (q (q (q (q (q (w 0x13f42a9850b0fd6 0x2b8463d84bf09da 0x82427c806b0b5e 0x14d448987ec8a6b) (w 0x180c38c86630d96 0x1da417e806b0412 0x2d4c36e45358606 0x1fa43a68a3d03b6)) (q (w 0x176c27584591592 0x128453084bf0a42 0x16bc5708c7b0a82 0x9722d6c7e700d6) (w 0x1bc433189130402 0x1fb414889e10c06 0x1e643f285350b5a 0xc0417e806b0bca))) (q (q (w 0x171c181876905fe 0x18ec3d680b707f2 0x7d42cf8588816f 0xfe646285fa84bb) (w 0x14d603e80770c19 0x17ea2d6c23504c9 0x309c3c146218b6a 0x18ee216890a8c4f)) (q (w 0x1b76253815b15e9 0x1fc43d6c30509a1 0x242e18c87828fcf 0x2e4a3f3c0b70fce) (w 0x230436e4925989a 0xdf450446dd82b6 0x2bd60358c5c9183 0x195c0ec827104c9)))) (q (q (q (w 0x924129853e95fb 0x19244bc853696a7 0x19c436b82390a86 0x192618282750646) (w 0x15f42bf85611585 0x25e611c82f48ac3 0x16a40f982a90dc6 0x17bc2f683af0842)) (q (w 0x19cc1b386651196 0xc14191862b0ce2 0x232c52141f3894e 0x18c057462b8ce6) (w 0x31de136871298bb 0xc1463fc06b1481 0x32260358aa0990b 0x17e2485c1cd1215))) (q (q (w 0x1802645c2b9056a 0x41c005460185fa 0x14ac1b885de991b 0x289a1b8cad90b76) (w 0x323e2a9857d04da 0x1fac648c6e710e5 0x323e0358c8f1927 0x1f9a64ac229112d)) (q (w 0x1ac5134c8f991e 0x16aa64bc275144f 0x32662e685d10842 0xbfc30886fb1206) (w 0x29ac2a84c9b8642 0x14e41d5855094d7 0x53432b4551947a 0x15420a6c2f505f2))))) (q (q (q (q (w 0x1b940a686690db6 0xa9418886110ed2 0x2dc16087990fca 0x5362c182390bca) (w 0x17e42fd855d132d 0xa642db814d0b2e 0x15ac05b8c1303fa 0x16d419c414d98ca)) (q (w 0x29842fe85fb0aba 0x154617e83030ed2 0x31942a88c010299 0x9b4138826f09e2) (w 0x53627687e9144e 0x324a2a8c2750e25 0x1f9c0358c8f029a 0x19a61368b38829b))) (q (q (w 0x298a372c36b0a11 0x11ec2f1476992de 0x14e223dc2e30a42 0x5323ccc9e112ca) (w 0x316a0a6c0b71216 0x9ac0d688f7002a 0x22dc43b86170106 0x9d455047e78e36)) (q (w 0x242e04188848fd3 0x1b32531c5351725 0xb6c5ef46cd86fa 0x324e3068b92991f) (w 0x32760fe85270f6d 0xc9233bc6770c05 0x129c2f6427984f2 0x32861ee8816993f)))) (q (q (q (w 0x2f6a651c341127d 0x93c5de4bdb84fe 0x116c33f4bbd84ae 0xe2652c3db07b2) (w 0x129c506403986ea 0x129c51f4a0d89d2 0x329e1ee87e0947f 0x3c43a14ca99042)) (q (w 0x6ba655c43b184e 0xb942ef4cad8106 0x15645b14caf8b76 0x1adc21e848a96c7) (w 0x32ce13e8c009963 0x230a1d4c3a913a9 0x1f45f148c38412 0x2e7c1fb841b074e))) (q (q (w 0xd9c435848b091a 0x2784301885111ae 0x18da0a5c14b0952 0x2e7e42888771962) (w 0x18dc35784850885 0x1932242c87710a2 0x15da5f1c27300ea 0xf7440f4cb18a4e)) (q (w 0x1cfc2538730996b 0x10de21b88ec996f 0x1f1a476ca710f25 0x29c619587c30d46) (w 0x123424480bf0c09 0x32e6040807b078a 0x1b1265dc15b173d 0x5443b34cbd8512)))))) (q (q (q (q (q (w 0xd8c53d4cbf8fa6 0x185c12f888494f7 0xc1443b8aa111c6 0x185c5f74cc182b6) (w 0x6b417886769987 0x13cc2e546779986 0xbc41334cc389ee 0xc8c12f82f8998b)) (q (w 0x178a663c6790cd6 0x3f43d74cc98a36 0xebc12247e38fc6 0x3172122c5e90bda) (w 0x19405545e984fa 0x332e1d3848c98bb 0x333625289e111ae 0x2aa667c55d1889))) (q (q (w 0x84c4a24cd180c6 0x2516016810f011a 0x672669c1850155 0x2240554cd580c6) (w 0x93c0574cd780be 0x31de17e8c7699b3 0x336e07188f908f9 0x5e266ec30b0619)) (q (w 0x208266fc005000e 0x1940cc4b8d971a 0x33561898cd499c3 0x3061df80c11791) (w 0x338e25a80e30331 0x21e2672c0e10275 0xc440cd487984e6 0x5a40054ce781c2)))) (q (q (q (w 0x129c65d4ce982d6 0x2062675c7fd104e 0x73433b4ced8472 0x20143e48c928cef) (w 0xb7c5764c9384ea 0x33be181872295db 0x33c62ad831315c1 0x2e2c0d682f10fcd)) (q (w 0x7345f786770c2e 0xc3233bc2ff0106 0x9fc60947e787b6 0x14a613f852899e7) (w 0x1b12060c0c10339 0x4ac0554cf58522 0x7540ee872299ef 0x12341f7848a99f3))) (q (q (w 0xb942d985de87df 0x33f622f85d099f7 0x33fe21684350279 0x9aa680c3410a01) (w 0x150c3ed4d0380de 0x1c245214d058fb2 0xf743b94d07909a 0xb9c29185dc9a13)) (q (w 0x11e4071813e9a17 0x343e0ea87669a1b 0x344614883f10b19 0x215a689c1d510c5) (w 0x215e3d088050f92 0x1fda4ecc03713b1 0x66268ac81b094e 0x300268bc31704aa))))) (q (q (q (q (w 0x1840544d19849e 0x1f7268dc1331592 0xf6c1f947dd87ba 0x347603d808107b2) (w 0x6a43078ccd0d0d 0x188a68fc07700fa 0x188e22284410176 0x2fde2218bf70889)) (q (w 0x1a1c690c5110ba1 0x3d4428860f0946 0x1f403b8bf7034e 0x1ab442686ff08be) (w 0x69466541a78e32 0x235c0d384a510a2 0xbea0d2c45f13c2 0xe0424741a78472))) (q (q (w 0x117c42742fb82b2 0x1e2c62487368703 0x1e440a4890497ef 0xefa482c8270eee) (w 0x8e440b40a7814e 0x348e44287929997 0x1fda692c1c51395 0x1c244bf4bf797ee)) (q (w 0x34a60ed87569a4f 0x34ae0e681db0e85 0x121623080ef0909 0x34b63a5846d0fbd) (w 0x1fe2697c83907ba 0x11b43904d319216 0x13a469683df0e7a 0x34d616e8b5c9a67)))) (q (q (q (w 0x34de3ae846d104d 0x12be3b384af0fc1 0x2e3a69ccc490e7d 0x34da69dc4e9094e) (w 0x34ee69d8d33094e 0x1cc2697cd2f09d1 0x17ba69ec7d300ea 0x283269fc7e11a0a)) (q (w 0x34ec65b87ff12e6 0x348c3ff4a0d9a66 0x34ce0ad87fe9a47 0xf52692cd2512d9) (w 0xcdc2404d3b8112 0x241648288189a83 0x20726a1c39510c9 0x206a6a2c8211362))) (q (q (w 0x351440f4d478472 0x35261a984549a8b 0x1f4a6a5c50b10b9 0x6ac0418d4d82b6) (w 0xdac2404d4f835e 0x17026a8c45308ae 0x282a2e0c95b1806 0xa410b495b8676)) (q (w 0x282e0ec88b28053 0x300e4e5883b0ed5 0x99a38bc5430e2d 0x11843f5488f911e) (w 0x1b343b344618eae 0x30ca6a9c76b0ee2 0x8bc6024d5582de 0x1b612c806c980b)))))))) (q (q (q (q (q (q (q (w 0x32aa12cc10d1835 0x132c6374c1b8582 0xbee26b82fa98df 0x1b8a26cc4d91869) (w 0x13d42a746e389ea 0x29ae27a8a6a8a9f 0x214a48fc1ef123d 0x135465c44dd89ba)) (q (w 0x1b7626586dc90a7 0x5f20a5c4cb0295 0xc144f3417d89aa 0x135e26b8c4893cf) (w 0x28fa2b0c27d0ac1 0x4bc68d44cb8996 0xfbe26a83ee825f 0x2aba0a5c1c50295))) (q (q (w 0x263c20b8427066e 0x29740118888882f 0x22260a888ac89ab 0x1dc2456c5411479) (w 0x28fe49b86c502a2 0x2fd24b8c51b12e1 0x1fda557c85d1362 0x204251fc937147e)) (q (w 0x20466a2885d155e 0x20523f8c45f0fe1 0x1a541c14aaf9232 0x1a561f387368707) (w 0x22ac17b8a3516d5 0x102c24b4a358cca 0x1c16184870497eb 0x2962542ca850671)))) (q (q (q (w 0x41064a5988b2 0x7bc31c86570c8e 0x427a8a3c8003 0x9ac12082a70436) (w 0x8e444581a705f2 0x199c4b288b70003 0x8360ad862f0c66 0x1faa10dc88b0f15)) (q (w 0x242a323c81f08be 0x2ca61ac083041a 0x10bc6a84c4980c6 0x2c8c14e81190b2e) (w 0x4644694cab881e 0x99613a826491a7 0x2aba65cc3191a55 0x169c35d4aaf8fd2))) (q (q (w 0x217413783ad0956 0x1d5c55089f1109e 0x1e843e48821101e 0xc145374d1b955e) (w 0x165a6a2c8210eae 0x34ac68d4d578866 0x2e245854d1b8632 0x2a9434384e31542)) (q (w 0x2134338870907c2 0x1d443a28749060a 0x11942348d371072 0x1c4a585cd1b08da) (w 0xc34626830b1726 0xc643c6430b90a2 0x139c648430d839a 0x2c5414689249a37))))) (q (q (q (q (w 0xc142c581cd0646 0x2084604881d0f1a 0x346c3d087c9100a 0x44c22983eb0632) (w 0x116422f8469029a 0x19c438486f11022 0x162e585884d13c2 0x73448c83190f11)) (q (w 0x2245904aaf955e 0x35660b58b0c9813 0x2abc410830d1905 0x215a68dcd1b155f) (w 0x223412183ab0406 0x17242d385ef09fe 0x132c33887090d96 0x11944db884d0e32))) (q (q (w 0x129c182880f08d2 0xcec68d88210ff2 0x114c22a83eb0816 0x116422f814d0226) (w 0x80e585858b155e 0x1b0227fc1e518a1 0x127c24e83eb0942 0xdc5308cd48b17)) (q (w 0x79402f80ab188a 0x79409d45c98112 0xc440fe46c181b2 0x298466a819b10af) (w 0x2abe06c8035006e 0xc643c484e71231 0x532585cc91039a 0x314622c845f08a6)))) (q (q (q (w 0x2e41808c931415 0x332c0d382f9054e 0x20143e487a1102e 0x282e0ad86030c32) (w 0x1f6c03e87391812 0x27744438c9389ae 0x185c01e87f91a62 0x332c29c4d1b90ee)) (q (w 0x356e1bc8399102e 0xc0c689825f11c5 0x24bc6aec773035a 0x346c6ad849d0976) (w 0x185c4b283190f1a 0x203c101887713c2 0x34c464942039616 0xc643c68637035a))) (q (q (w 0x185c0a3803d0ff2 0x1e32649c80f10ee 0x324c0b7816b1aba 0x80c0a388770c2e) (w 0x314469042039616 0x123c25183eb1a3e 0x282c29889d51412 0x3a403e8077199a)) (q (w 0x34c44ee888702b6 0x1e843fc83190f1a 0x1bfc05a88050f92 0x21dc35b8617109a) (w 0x205c665879893ab 0x136419d87db134e 0xfac206814d0882 0x128424e849b06f2)))))) (q (q (q (q (q (w 0x21dc357869910a2 0x32342068c509417 0x1e3450588390c8e 0x275600589d50632) (w 0x282e0b6816310e9 0x1a6c1f4851110b9 0x20c03e80770c0a 0x282c3c681ad00e6)) (q (w 0x21dc4288617075a 0x51c05a87c90f42 0x275406380cf18a2 0x2c2c40782030016) (w 0x1d0a101cb0b061a 0xc3607481131a4a 0x44c3a1883b12e5 0x10042cb451181d2))) (q (q (w 0x27560f281968d37 0x282e0ea81cd0ebd 0x126a585c1cd0f01 0x7343c44c938976) (w 0x4fc496813a9a37 0x348601b80aa925b 0x207a692c07107d1 0x15ba698c2031922)) (q (w 0x1c245508305094e 0x12ec3bb456f909a 0x214452c848a9ab7 0x3a452cc8770d6e) (w 0x2e7c3f74d5d8c6e 0x357e17f8294973f 0x34c40e683190f21 0x1b9c48342038406)))) (q (q (q (w 0xcd42128bf08dcf 0x7bc2c64bf18832 0x16602c88349a63 0x252a288c11d0a21) (w 0x694691483597e2 0x2e4c19241a58f26 0x1a9419c4bf18d06 0x2fc259acb351ac3)) (q (w 0x19c45c489b7074e 0x1dec2348465109a 0x26dc19483190f0e 0x314452c83eb02b6) (w 0x129c43b86170a22 0x278c22f814d08da 0x202c18c81a4874f 0x1f820d2c7cf0f4e))) (q (q (w 0x1e4c4858d391812 0x13b443b86170632 0x1acc44b43a7874e 0x214442184a1129e) (w 0x28041ae46b38e32 0x53428884550dc2 0x185c22c845f08da 0xe9c2a988770d66)) (q (w 0x271a1d3c4ed0406 0x17da4e3c6ff0ce2 0x100c0054a59915a 0x185c0d2881497e3) (w 0x1acc22f887713c6 0x13b4101814d08be 0x11d42aa898a834b 0x6945918cab1092))))) (q (q (q (q (w 0x80c27684ef0016 0xed44c541a5874e 0xe9e50e83cd0666 0x2e4c185868114f5) (w 0x2a842558b8904e2 0x2134338845f10a2 0xe02185c8770d5e 0x290417e85fb0b32)) (q (w 0x128418587ff0703 0x1e6c3f987c310a2 0x1a060a6845f0b06 0x1284641894d0ffd) (w 0x20c44546b390a2 0x15fc3e987f704da 0x1e141cb8349112e 0x320c3ff83191ac2))) (q (q (w 0x144462884550802 0x1954359845908da 0x1a0443b86030c2e 0x6960d284ef0406) (w 0x2492288c59b150d 0x1e7440a8ad51712 0x1ace18285ec8d03 0x234c24f83990015)) (q (w 0x249622c845f029a 0xc32520c8f5042d 0x11b424d8c510976 0x502186c45f029a) (w 0x1a0253dc36b06de 0x1a06193814d0682 0xc9c5f487970615 0x11041b186810fa2)))) (q (q (q (w 0x19c437f86af1986 0x120c426887710a2 0x1044205814d08be 0x160c24d849d07d6) (w 0x13b2185c1a509de 0x117c0a6840b124a 0x12840d284ef10a2 0x9b456a430b8616)) (q (w 0x102c1c0814c8fa3 0x694277830b0936 0x114c08e830c8703 0x116422f814d0816) (w 0x128443b88510c2e 0x694277830b0702 0xc3653d835e8617 0x2a8a1c0c2b50629))) (q (q (w 0x330c24b83db0d02 0x1ab433d84a1095e 0x1c6430188511086 0x12be590814d08be) (w 0xcd4216894313e9 0x12bc20584970992 0x5ac29f85530aaa 0x2c02b804f00aa)) (q (w 0x13bc27682030616 0x166442741a5834a 0x31c067859718a2 0x13bc18581a5019a) (w 0x7740ed8720834b 0x1e2c0be87808617 0x152435d885c895f 0x82c13785ac8d03))))))) (q (q (q (q (q (q (w 0xd041ed86230dc6 0x1a043c58c090f02 0x17bc2d385a5075e 0x23b43c983050996) (w 0x1c64356884d0e12 0x117c01e86030caa 0xebe3bd877f0f0a 0x110414c85b71465)) (q (w 0x1e042be8341176a 0xebc27685531812 0xb040a6845f039a 0x34ac0948bdd0ad6) (w 0xebe68d87190d5a 0xde41f589e91295 0x16b625389d10916 0x8e449b854915f9))) (q (q (w 0xd0c2804623860a 0xf6c24489b90416 0x30244a5878107d6 0x169c2d286230f16) (w 0x16b426585ef02ba 0x160c4768793060a 0x1c64365884d0e12 0x278446b86030caa)) (q (w 0x1dfc3c38785007a 0x139435143438ef6 0x252c3c083eb0b5b 0x188e3c2878b166a) (w 0x1a066b08397112d 0x7341a1809b0c46 0xb0400583af0226 0x282c5ee8d2b0406)))) (q (q (q (w 0x1c860d283191a36 0xc1bc815f091d 0x4043c08625079a 0xd040e687850ef6) (w 0x110c193833b068a 0x103c0a6845f0882 0x41c06c80d307d6 0x235c39080b5053a)) (q (w 0x4a438c89e10d5a 0xc646958a0b1a36 0x1c8627781a50582 0xd0c04d88990c45) (w 0x1541d78113039a 0x80c160800b1792 0x346c5058bdd1a56 0x2c942e74343834a))) (q (q (w 0x33406380cf18a2 0xc6442686ff0686 0x1e02066c4ef0e42 0xd0e19d83411612) (w 0xebe24f839909d9 0x117c0e683430e39 0xebc1f5840b029a 0x41c54d43439a36)) (q (w 0xd0c0058411053a 0xc645058d2b09de 0x282c67481a5019a 0x3360d280cd0632) (w 0x1cf43ef8c0909d9 0x21dc30b84d71216 0x1ff418c8791039a 0x1b720d2c0cd0016))))) (q (q (q (q (w 0x1c4a1a1c667060a 0x1bc13981ad198a 0xe5462783d30e7a 0x180c32a88770c2e) (w 0x1f7c33b84d0875f 0x20243e687a5075e 0xc643c881a5039a 0x35820d2c0cd0016)) (q (w 0x347c06983610812 0x1d6c3bb888701b2 0x12a4251861701d2 0x21dc4ee8ceb090a) (w 0x1f343d287ef173e 0x56c05a81cd1012 0x36c2e243af8ffa 0x10c465585971ac2))) (q (q (w 0x46459180d3130e 0xa7410183af081e 0xc643c881a509de 0x1a6426c40db819a) (w 0xebe40987ef10ee 0xebc26bc1191865 0x13b41bc83930fbe 0x13bc06d8411093e)) (q (w 0x69406683190f22 0x6964d384f081b7 0xebe4a0835709dd 0x8ea26cc38913e5) (w 0x188e2be853f16a6 0x1c45a84191319 0x135600384d48cef 0xb62389c38b13e5)))) (q (q (q (w 0x14be2ca85090a5e 0x125a34dc5b50d35 0x10ac09e471d8722 0x1fbe0b68b3c8e43) (w 0x226619b83b51539 0x254a45accef0641 0x24459049258232 0x254e50c800a9283)) (q (w 0x142238ec71d1379 0x125a4dcc34f05ae 0x189a4e8c9bd0732 0x6c10a46279836) (w 0x1474284837711ea 0x21941d989f88037 0x2866578828493d3 0x26f619b84051379))) (q (q (w 0x203a519c091037d 0x2caa53dc7b71266 0x141d04a87822e 0x13b4488800a9543) (w 0x2bc665f82f89547 0x20a253ec16f14f9 0x13ac4fa46ef8dde 0x50c15b80e695fb)) (q (w 0x5f43ff4b09827a 0xe6a590c81b0fc2 0x7c22a439b8766 0x1a8c3c54b258046) (w 0x122a595c7850f02 0x1ad459ac06b02b6 0x1b0c50646b59076 0x28360358ad50cf2)))))) (q (q (q (q (q (w 0x2834190826d0c55 0x25cc5e1462b860a 0x2c941ae4a0d8e9e 0x307411c88b2967b) (w 0x1cb25a9c06b0fb2 0x7743984b9f83ba 0x306e0ee873697d3 0x1e1260ec1cd1659)) (q (w 0x7343c54c51839a 0x32ae60e8b0a9907 0x1b42675c3dd1041 0x71c3a04cef84ea) (w 0x1ac42e87769a3f 0x5f4178897e9a73 0x1b6c35b87090a6e 0x150c38d8877109a))) (q (q (w 0x76c3aa4d6380d6 0x13a464086c69acb 0xf746944d6780d6 0x35ae03588509ad3) (w 0x23063fc88c10f19 0x30460358cbd1821 0x3b44184d6d82a2 0x3042418c06b1872)) (q (w 0x9cc0f94c39860a 0x7843a5872d1512 0xc143df87d503be 0x21c00541f380d6) (w 0x159c6128c471adf 0x1cb42b3c57d0772 0x2a1c644826d04e6 0x15ac26287d303e6)))) (q (q (q (w 0x13020f9c4a10b06 0x7cc612c333066a 0x9b42818b5283e7 0x2a1c18c89c90ace) (w 0x76c3a5810d08aa 0x30940f981c1173e 0x18ac51b84ec83e7 0x13140f081df0942)) (q (w 0x1cc411c8be28c57 0x245436649c98fee 0x9cc2be87370a82 0x27241828c8904da) (w 0x14e248ac3050942 0x1b5c4e4c37d0472 0x2a1c612856696a7 0x7cc48a8af50acf))) (q (q (w 0x19c418f462b8c56 0x2d4c3848a45122b 0x291618284a11836 0x2456136884d1229) (w 0xc140f98a450ace 0x7ce035862b0382 0x159c03583051229 0x18ac0e081f317d2)) (q (w 0x18ae2d989fc83e7 0x15f2522c3eb0d45 0x109c26083b9122a 0xc140f98c2515fa) (w 0x9b461741f380d6 0x26d43ae49158466 0x9b43518bcd07d6 0x206c5c781e10ace))))) (q (q (q (q (w 0x1f843ff84c50942 0x20522b3c06b03e6 0x13ac29f857d122a 0x109c59d84c10772) (w 0x159c18c87bd15fa 0x7ce03581f3184a 0x159e136823918f9 0x1ac104865304d5)) (q (w 0x1ac2508d06922b 0xf6c2a383fa95eb 0x44c522845287f7 0x12843c58d2b0636) (w 0x7340f98c851616 0x7cc6428c51190a 0xf6c5c485a88a8f 0x278c33d842107b2))) (q (q (w 0x108603586030996 0x15f4293855703f9 0x15044c54a458afe 0x278446585ef15fb) (w 0x2f8e03583050942 0x2bd45da8adf0635 0x151c2758c2517c6 0x7cc6428bdd060a)) (q (w 0xf161e28a088a8f 0x17ba57ac27d03f9 0x232c0ae85a507f6 0x27845958c110996) (w 0x1ac3c587870b06 0x56c4578b3487f7 0x56c0358d5c915f 0x31f61dc898a97c7)))) (q (q (q (w 0x21ac46b83c51a45 0x1e4c3ff860313c2 0x149c57343c580d6 0x12840e683c495cf) (w 0x151c0f987930fc2 0xf161828d3e83e7 0x1dc42a3c37d1ac5 0x1ac30d4d078ee6)) (q (w 0xfac4da8d288c37 0x2a926b1c6a30a86 0x205c40c8aa587b6 0x35c62f784f50f3e) (w 0xfac3c689b51a89 0x17bc6b886a30a86 0x56c1e28a71060a 0x278461c867b1196))) (q (q (w 0x259c250806b0c06 0xc246b64d7383e6 0x35d659a8b2a9adb 0x6fa2a3c5471181) (w 0x4340ef8455167a 0xe12460c78d1a8a 0xf6c52743858f2e 0x293a59ec79d149f)) (q (w 0xe1459e850d105a 0x27d41f584890652 0x15342d384f502be 0x230454f806b0a96) (w 0x17bc2f6814702b6 0x235c301867b1822 0x1c6436589e11196 0x13ac415830500d6)))))))))) (q (q (q (q (q (w 0x7cc25084c5184a 0x2a921c2cd730a62 0x180c4f0867b1196 0x1e6c3f987c30942) (w 0x1fe403583050fa6 0xe140f9854b8ffa 0x205c6b18420870b 0x278446585ef0b06)) (q (w 0x35bc0df442180d6 0x1d540868a930a9b 0x10842a1856f03b6 0xc142f78a8703c2) (w 0x108603589e11196 0x252421085470f15 0x232c1e28a711a0e 0x35b40a3815b11ae))) (q (q (w 0x7cc2508c3913c2 0x13ac03583850b8e 0x17b42cc82848843 0xc1403589e11196) (w 0xe142108c250942 0x324166438583e6 0x26604c805a859b 0x18bc210c6670db9)) (q (w 0x661dd80188a8f 0x15be22885030bb5 0x32a40f9838512cd 0x70c68f41f383e6) (w 0x1b766a58576870b 0x1ac3ef882d88b2 0x230438583c49183 0x10b426083b90942)))) (q (q (q (w 0x1c2e03584eb03e6 0x6fc037888b1881 0xfea460c1df021a 0x56c4608791060a) (w 0x30e433d8655028e 0xfee035843b0c06 0xfea460c709193d 0x120427584c50942)) (q (w 0x18ec136870b184a 0x35c21fdc1f3085a 0x2594465867b1392 0x27843018a71060a) (w 0x128438583fb00d6 0x20b43fe43fb89d6 0x1f4c4ae870b80d6 0x10b426083b907f6))) (q (q (w 0x76c44f43fb83e6 0xf16035874b078a 0x359c5a98d271a51 0xf144ae83051942) (w 0x13ac1fd8477146e 0xf160f984590942 0x2a1fdc6a31941 0x1984043808b081e)) (q (w 0x21440a38b9f037e 0x1ac18284a11822 0x277a330c1df021a 0x19843c08b0b0686) (w 0x14fa330c06b0942 0x21c11f882d8476 0xf6c0df87390dc6 0x51c0ee85a50bde))))) (q (q (w 0x214426587c91196 0x14c41ee89e11822 0x32d4182845900d6 0x12840ef810d1316) (w 0x1e3211fc42d0902 0x262c1ee89e10686 0x1164330823f00d6 0x12041d983b9074a)) (w 0x23f885a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,492781045625923436017268661062685419585550),(1,14794586003383372562438),(12,70428083376767420421308561),(13,8892371093802672767158),(20,126457193234599),(28,1049431081818857606),(44,13892935819),(51,1139523417747366029),(53,95),(54,130302598029450),(76,510092353212071850506194092171),(77,9335146994218279608473),(83,71334740848004539675189385),(91,14362787926),(96,4787193425973100968204719336169612),(102,9150620989088540336222),(106,9335174030106943537182),(107,1139544862318485692),(109,9150620989089882619998),(144,65289927304997658451706002),(146,963870386017198219),(151,616559730283776518244101374091),(165,34760307072599182939512861),(166,1753174),(167,136905372827849),(185,119857371906203),(186,9335146996416430424203),(190,12765628834750780792858),(191,3121495),(207,1414199006162493482),(210,133055605498054),(211,1414189112973738015),(217,13208990287238169157702),(219,1049465171377447046),(233,175925081907217),(236,255045873673483131460744527882),(248,282282671486174455608551800866),(249,76171292748756839762157774),(250,14905419600110310195234),(251,16107577488),(257,9150666050926625734750),(262,710612040883729943690815463438),(269,11142887349698013937678),(272,100067437764751),(280,70124486732194071539032209),(287,22655985239074261396379636855223433943655650402395),(290,63140865388219903370051416335550316610),(291,128452353101016640017219596),(294,139104596893867),(300,968361341193633816),(302,8195009592078595277545054084071458),(306,166033839439910),(316,175924612169745),(322,9187577558973267247304),(323,1914089222441615402),(330,11289920813158069854226),(358,12416606359),(362,972895731106373811),(363,972895730301067431),(381,12765628834200420605963),(387,1035947225669755014),(389,10201727009),(390,569517102945257196904988704902),(391,175930249314333),(406,156547503123609431374476603121202731696160),(408,14499591248083033849922),(419,6937391252185562137352696987500616),(429,65894353330339971014918343),(440,626472924366146514227314466984),(447,2028466291749516073564784185065478),(448,103916265373852),(449,15052948530999511834634),(450,85772107784223),(451,12175328519691929477130),(459,128107534688406),(461,1053963823470985419),(467,74962293200719308108980422),(468,262471398731836522570574807046),(471,8929282597998270988423),(472,4908912642396202648349303235002568),(482,623995230566764424704181256317),(485,196825936879654),(487,968387732895309959),(488,113813011087375),(491,9335151499467107565724),(503,57491443542417847953778846112267059206),(505,2028466291749516060052333485178886),(508,1139544860841803964),(509,8855491048277031927887),(510,12470512453668838203410),(523,599233709255209296722970951818),(528,15385679000908801212447),(539,134702188167317),(550,73752592532275843088703636),(560,1080981568514555993),(561,1693419988130127897),(573,1121523314298642585),(578,3468397761254389964825),(585,133055739748507),(599,856725236946700783730016108570),(600,2515266406971510306941989988876316),(610,138553297944732),(611,1094495120471548054),(613,68727262109756),(614,1540278906819895321),(615,986406526565662867),(616,491551),(617,124829228345221518832894039),(618,8929206034601757237383),(619,8966104026351018393747),(620,120410416455815),(621,8296213655892576140887563882840074),(622,43432857034774),(623,119856968712225),(639,56825306493165181198278795),(648,309521584070562937158926565408),(652,13282160193960348811304),(660,132504641413265),(663,4929219814729685815592343735419030),(666,14942159955973921456143),(675,10589525541744317792287),(677,74962256248677767658315866),(678,48362899542837422411882630),(679,277331515939561726010775109666),(680,62128715694112),(688,1121528812594897041),(690,9335151511563212128460),(691,6530629330688046006303),(695,9187577554024525390034),(696,544997683627753504),(697,202317723697256),(704,1085497268139040913),(709,542278793642907660631004151830),(713,16443400371),(724,297140974714950986839901093940),(725,13724936101522781667380),(726,481935193411280929),(735,1139545409590984885),(736,9150688575523980214422),(737,1135041812513841332),(740,626470203065238493179354947723),(746,9335174027362258354361),(756,8892109854235006476430),(768,1139544861982818365),(769,3539038),(770,14351864145614343323654),(771,120410415939723),(772,14499438098204019736582),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,3023169),(779,3514655),(780,3547451),(781,309519165923766794971811274812),(782,3186959),(784,1139544311153205436),(785,1085497268340605066),(787,7896026205551489114135),(789,9187573055923462799541),(790,3383583),(792,2810143),(794,1121530462063755417),(795,423355959239458838),(796,14499591230488700059682),(797,132505983983792),(798,14794739135668052885538),(799,3187015),(800,50180425894264476946820392258879422498),(801,990912324880752787),(802,14647165200672710262850),(803,1117024663345430617),(804,4612194984015864283168),(805,3318091),(806,270242368740130830),(807,1414163271699013671),(808,129204025663563),(809,2482270),(810,3547439),(811,282280554095039643588122443794),(813,134706416558269),(814,616564265231168424275238764566),(815,932353985121222790),(817,3547447),(818,3383611),(819,3416379),(820,139104396075057),(822,508966138500431886),(823,10551929453568162258970),(827,8929206034605582499975),(829,3547457),(830,51680737902614),(831,2028448957264014187361744988487686),(832,626472622171607642006491922582),(833,14942313105852063088706),(834,133056745922699),(835,15052993570294320398402),(836,21475098653),(838,118761685901447),(839,262473514573395310948597170186),(841,132505983885488),(842,128652525052010),(843,3481935),(844,3514703),(845,1139544310817661106),(849,481935743771099215),(850,9335169526511208865992),(851,12507189738243388162054),(852,896368328807712180498529353738),(853,1139544861982810317),(854,3449175),(855,3514711),(857,208915598835804),(858,3394610782210772688918),(859,3514715),(860,7564079388915934544008),(861,2454431560583041301546289728946210),(864,55616380669045303061651592),(865,3514721),(866,51681073446938),(868,1878064824006098994),(869,3449191),(870,1630362445917413455),(872,486447588594548750),(873,2271889873848535090615370251567138),(875,3383659),(876,2973999),(877,3481963),(878,1085497260689309784),(880,132506990485703),(882,1044962121707233446),(883,6308495377),(884,131951059927119),(885,139104597278781),(886,172631714578458),(887,73450766923757856256327884),(888,3416435),(889,3449203),(894,113812943659143),(896,4464634535077707710496),(897,1085486821436653744),(898,1414199005826768925),(899,172626681258013),(901,9150670557827137478746),(902,1035948325181448397),(905,129206509478023),(906,3039553),(907,4612208498113751269468),(908,3440734),(909,3473502),(910,8634067138824709456011),(911,238047958810646),(912,65289853522512868277403784),(919,113260302041103),(948,9335137998565105172637),(972,58830180925482),(982,1024031),(1000,175933739737120),(1006,133054732320881),(1009,8043744286519219970071),(1011,15053106169082238591042),(1012,68727060807712),(1015,990912328840241299),(1016,1135024762164027481),(1032,623996742129952887595940429912),(1044,1094495120471548102),(1045,136355549659256),(1046,1062978718233100426),(1047,2629919),(1048,2213857004418918203417),(1049,118211594215559),(1050,599232500292500697545736077446),(1051,126454307012669),(1052,1117024659184681049),(1053,1288079523354763286),(1054,10552654622726823018518),(1055,29058531360),(1056,19260637216),(1057,3449209),(1058,3088705),(1059,270242368740130842),(1060,119311441690777),(1061,3383599),(1062,3383390),(1063,66528238878808),(1064,51683221241888),(1065,963221926042033299858917703695),(1066,131951999713310),(1067,1139514621117661341),(1068,3481959),(1069,56631157637158),(1070,66527433572440),(1071,175930249314321),(1072,1139531115805270173),(1073,51680267993117),(1074,127008023109834),(1075,13892804747),(1076,129206509478030),(1077,3547423),(1078,118211392708743),(1079,1360143716006101034),(1080,113812742398087),(1081,21475762208),(1082,1080983767806247005),(1083,3506270),(1084,481935190055444497),(1085,131951865233469),(1086,13892698183),(1087,113812742332561),(1088,968386083359498375),(1089,7563957791726800871560),(1090,1288079523354763278),(1091,157236269932558),(1092,409875950105526301),(1093,166033436835854),(1094,21475860528),(1095,28411527837543640338743310),(1096,101717040849042),(1097,98416425255046),(1098,131955221053470),(1099,139104396075240),(1100,8929291605748087439565),(1101,1121523864993988761),(1102,1139547611231568050),(1104,1121530463808848073),(1105,64987179116067311202762888),(1106,55314591967526261657600136),(1107,2892097),(1108,3121473),(1109,3383643),(1110,24295350379),(1111,3394610782212651827231),(1112,2580767),(1113,51680268075046),(1114,1441237652329463824),(1115,3481903),(1116,48060409819999336426815512),(1117,131956832059494),(1118,563016481593032736),(1119,2629943),(1120,1855551773738754108),(1121,463922442357047310),(1122,139103053766856),(1123,1117010367546597430),(1124,2892119),(1125,3416445),(1126,14315123807345938333762),(1127,1139547611231617208),(1128,3468402265405652336672),(1129,986407080079843475),(1130,139104396050637),(1131,3416411),(1132,9298280537558256320614),(1133,127008023109774),(1134,118211393167502),(1135,1139547611231748312),(1136,2744607),(1137,51681073381402),(1138,139104395829424),(1139,990912328639307915),(1140,16912711741),(1141,1089992620221554834),(1142,1135026963468754974),(1143,66196252509633430609363084),(1144,28411527819529241829228558),(1145,118211795427475),(1146,16174620839),(1147,423355959239426062),(1148,132505715417264),(1149,23879015370781403396653070),(1150,8892371093803075444872),(1151,129206173802669),(1152,127007485706375),(1153,16174678121),(1154,94909975115782900881260664),(1155,21475098641),(1156,120410080493651),(1157,1288079526508888095),(1158,118211392684167),(1159,136351858475181),(1160,127007485845639),(1161,170432020275238),(1162,56628540162062),(1163,7969898772231695442056),(1164,544997684231782488),(1165,113809588076679),(1166,977399330801049742),(1167,247607957162471252242194317318),(1168,927828395126538267),(1169,1693419988063027285),(1170,69521315270132644193656966),(1171,9298275992726473170974),(1172,16175169585),(1173,166033436753934),(1174,455612715245090992391564951686),(1175,1080950782457413659),(1176,6774919088359350094984720541106190),(1177,170431214968882),(1178,32988167667738),(1179,58830180810802),(1180,68725785378858),(1181,1062949579429642294),(1182,170431214968854),(1183,196819494158391),(1184,129206509101195),(1185,129207314800782),(1186,8523328107792261324935),(1187,995415378779332754),(1188,16107815056),(1189,8486470663288824971398),(1190,9335043359741817061408),(1191,1139544862318485724),(1192,139104597278893),(1193,8523368657784717525126),(1194,138553096110173),(1195,203417369329719),(1196,1139531116342493384),(1197,74961333870937287085711431),(1198,131956025802831),(1199,139102986403957),(1200,486447588594647066),(1201,139104060407989),(1202,3416427),(1203,131956026753114),(1204,127007486189710),(1205,139102985756733),(1206,1116978479696125980),(1207,132506990731465),(1208,136905372786737),(1209,1117012564556595289),(1210,9335137998015349260457),(1211,73450730012249808406995078),(1212,172630506700850),(1213,1058466323049865370),(1214,16107307057),(1215,14020088508102268911676),(1216,990912328102027403),(1217,1094495120404332698),(1218,121510599164104),(1219,118211594494102),(1220,986407629500252314),(1221,1117025214578606280),(1222,968389382498336903),(1223,8634062630277010899082),(1224,119311240364231),(1225,16174129201),(1226,120410617782426),(1227,121510196510920),(1228,9298280542513307254996),(1229,1058472916629209118),(1230,136355885326525),(1231,132506990739505),(1232,1139543212648243404),(1233,990912329109119178),(1234,1044935180919889974),(1235,129207314800838),(1236,136905573990569),(1237,113259899133976),(1238,10551929440923711389721),(1239,16174096433),(1240,563016481593081944),(1241,423388948615282714),(1242,972895731106177177),(1243,68725584314442),(1244,8560329700476840386743),(1245,157783945461786),(1246,8966171583096624423118),(1247,1135037413930541228),(1248,7342524800849396482188),(1249,986406529988247702),(1250,136905372786864),(1251,1855615545748684832),(1253,10551960966121103007766),(1254,64987548258139110620332170),(1255,1040449725517127830),(1256,8117553796213143863435),(1257,900821639964467334),(1258,56825306493165181198278796),(1259,15052993570294521757762),(1260,60754426100887966954143883),(1261,5903674262249203130504),(1262,423388394899628054),(1264,3407966),(1265,68725584363552),(1266,55616491349509745386070151),(1267,68726725247024),(1268,8634116679520659103951),(1269,1085497268340605101),(1270,51680402292762),(1271,118761685926023),(1272,51683221241881),(1273,13893189767),(1274,8486475169637500305608),(1275,1035945575932575944),(1276,8634116677871190270156),(1277,1612355194636263494),(1278,1121530463808970968),(1279,1139547611231781084),(1280,129758144356491),(1281,1058472370632253645),(1282,1121529911972389045),(1283,75263639121825537983979703),(1284,1558296054712582175),(1285,10604478497),(1286,1117012564556611674),(1287,1121530461929537689),(1288,16175169641),(1289,1612421173588320326),(1290,1396163716932059167),(1291,73752592536779443454320793),(1292,623997044361407791259945992392),(1293,136905372827879),(1294,1053962173465329862),(1295,1135039612953886923),(1296,12618090910408166268998),(1297,13892698187),(1298,9187573055923462799573),(1299,393248),(1300,9187564043219535364128),(1301,119861331779735),(1302,123616539322239865447612450),(1303,986406526230118547),(1304,1085497260689260576),(1305,7637672709877644050571),(1306,8377239354493023094520142836768794),(1307,9298280541963685781725),(1308,9335137995815588044944),(1309,1040449725516931207),(1310,24294293611),(1311,8634058096983052615730),(1312,132506587553926),(1313,14020610960294868123708),(1314,1121528814138458288),(1315,70730646931632093518201032),(1316,19260735520),(1317,9187568539678377894089),(1318,6308495389),(1320,2068998919981883390543564107759622),(1321,76473745650166570851860680),(1322,15238001517205815525418),(1323,9335174027361318961352),(1324,1630442169705398379),(1325,9335169527061367455956),(1326,118211594018951),(1327,423388948413677597),(1328,139103053611165),(1329,247607957051781775102520213519),(1330,132506990731463),(1331,1139543212715376813),(1332,50033685037085),(1333,307042983687456028022492430370),(1334,9335169527061367455961),(1335,21475328025),(1337,8929264583050610270409),(1338,968386083359547545),(1339,1044962120432017577),(1340,1044962121573015718),(1341,11438062316066542846002),(1342,1058466873409265803),(1343,1058466873409249419),(1344,990912328638914717),(1345,48384350765126),(1346,8523368657785053659340),(1347,1094493471136538771),(1348,544987238132842521),(1349,8892371093253520957623),(1350,12684976266),(1351,8966104026352293486731),(1352,720655664502865969),(1353,1040450275608019079),(1354,9335137998014275797193),(1355,1139543212648243401),(1356,1139544312226930876),(1357,63475173277808086433841299),(1358,8929215044004330766538),(1360,1053962173263995015),(1361,1053956122929676426),(1363,1135039612953878729),(1364,118761684885527),(1365,120960977158219),(1366,9335169527061703000269),(1367,626446022704158281875865084041),(1368,599233709292125307270466224332),(1369,172634801668146),(1370,121510733349021),(1371,1040450275608092807),(1372,1139547611097555175),(1373,972895730502123655),(1374,1139544862318362829),(1375,1121523315238314134),(1376,132506923630797),(1377,1121528814004502732),(1378,136903762043084),(1379,1040450275608289415),(1380,136903761952921),(1381,9298280542513307295960),(1382,76171514204273961841959128),(1383,1139539913106604205),(1384,21475860512),(1385,1094495670428213395),(1386,175930249445408),(1387,828762947891413043),(1388,1139547610493149365),(1389,63779392700498),(1390,1121528813937426601),(1391,1121529912375042229),(1392,1139547611231781052),(1393,1139540462862180509),(1394,1139539913106366621),(1395,1121528812863414441),(1396,1121523315305275561),(1397,9335174030111171870889),(1398,65288746528717261354746001),(1399,139104396075113),(1400,94908720547991817959211050),(1401,9335174031210750632136),(1402,1085466478122434705),(1403,130306826453197),(1404,9335174031209609765079),(1405,53199119357155448965939336),(1406,1117025214175707245),(1407,129206509478086),(1408,1085497818096500936),(1409,1035947225669820618),(1410,1058466323519676623),(1411,932356186828841099),(1412,534854175943384603354314457224),(1413,113260301500449),(1414,986399382491603098),(1415,120406858768467),(1416,127007486197961),(1417,1058472920723677391),(1418,14020088512500852293692),(1419,995415378108162204),(1420,10551929453568162258958),(1421,13893156879),(1422,121510599155912),(1423,517249969341432039186687935647780430217282),(1424,856730678146176996341057290266),(1425,1094493471136735379),(1426,118761685377159),(1427,9187564043225576104141),(1428,9298280541963685626060),(1429,70730204155700334916419614),(1430,131951999180830),(1431,15053101674829869383732),(1432,136354006221005),(1433,10551947485560401297439),(1434,1558296054712647711),(1435,103916064104594),(1436,139104396075184),(1437,121510196502728),(1439,1044962120432017543),(1440,1044962121035997319),(1441,1089990971155439762),(1442,1044962120431968425),(1443,1040449725315375251),(1444,1121523315305160857),(1445,1121530463137489065),(1446,113812943519879),(1447,12618090910408166268950),(1448,5903674262249538740366),(1449,227056332529743),(1450,8966090515553747280019),(1451,8966104026902922125513),(1452,9335137988668561154249),(1453,9335174030110232346825),(1454,1139547609419415733),(1455,1139544860976062652),(1456,1139544312226742453),(1457,1139539912234213546),(1458,1085495068377907400),(1459,9298280542513306992820),(1460,1117024664621359281),(1461,12765570287955625000989),(1462,116009685147786),(1463,972895730904776839),(1464,131953610326070),(1465,113261912399926),(1466,87421711769734),(1467,63475320946320323218677814),(1468,100065222451254),(1469,819742552953331766),(1470,1139544861982433437),(1471,9150404803113427607606),(1472,170427993702441),(1473,932325396946477194),(1474,131955221250102),(1475,15089733908563597942790),(1476,175930249486368),(1477,1747451634491203618),(1478,76171181577306567954661402),(1479,138552290705532),(1480,21475270688),(1481,1819509228529131554),(1482,120960977551507),(1483,1139544860908757149),(1484,113809856544902),(1485,139102986313901),(1486,132506990387373),(1487,113259361976353),(1488,1040448076048335047),(1489,76473081472792229632860314),(1490,1917031),(1491,118208171532426),(1492,85222285721734),(1493,1884267),(1494,1139531116342476954),(1495,113809252556943),(1496,118209782145162),(1497,1085466478122467473),(1498,132503232192657),(1499,203417436708919),(1500,130306021105806),(1501,65289410570967669760229521),(1502,1121528813870096557),(1503,914317596245057682),(1504,231454915838002),(1505,6174736409),(1506,136905372410025),(1507,1139547611097399465),(1508,981896329801457810),(1509,9335151509361906786461),(1510,6308626457),(1511,136349643120727),(1512,711652312129151006),(1513,8597218685024632193230),(1514,131951596527640),(1515,8634058125027981770890),(1516,8634058125027780444298),(1517,136905372278929),(1518,10604380193),(1519,65288783476248604570755208),(1520,1058472920723611849),(1521,968324503526703135),(1522,75263159357832243644145800),(1523,87421443301514),(1524,119856431841313),(1525,614088687900872197106937569428),(1526,119311374590104),(1527,3506207),(1528,968391032034115718),(1529,126457662546022),(1530,1094495670428688586),(1531,708172432675177037099459919904),(1532,1121523863249158325),(1533,29058629664),(1534,1630361895087759402),(1535,129207314800775),(1536,139104395591853),(1537,86446239585475344420036630),(1538,128103306305670),(1539,1666395641519759447),(1540,129206508986507),(1541,1094495120471548039),(1542,995413729243398294),(1543,4612231017210527318076),(1545,132506654736553),(1546,1040418382992457758),(1547,170432020275222),(1548,136901614297260),(1549,128652524994593),(1550,131951999180833),(1551,119857236664347),(1552,86446239585475344420036622),(1553,1139547611231748280),(1554,138553297944777),(1555,963870386016215063),(1556,128655074705451),(1557,86871888322587),(1558,1630433370859986986),(1559,463922442357047338),(1560,1117019163639873575),(1561,1094495120403939478),(1562,282282671486287056044596396063),(1563,175929444237344),(1565,1396146123604934675),(1566,5111707026057354508643886771110033),(1567,11142887389289425272846),(1569,131953811923116),(1570,8855211862487154671756),(1571,1067448230181216398),(1572,6494033124652764766344),(1573,29058629657),(1574,14942425704639981224002),(1575,120410415964299),(1576,119857371365409),(1577,129207314800655),(1578,127007485730951),(1579,233653469536298),(1580,1058466873409659027),(1581,14351864145615215878150),(1582,7563885732482690171016),(1583,1121530463808970936),(1584,1085496716705767594),(1585,136905372786797),(1586,132506654941360),(1587,432),(1588,321),(1589,4026925088),(1590,117570471175457090184601610),(1591,190221619183645),(1592,139102986346675),(1593,136905372541104),(1594,1139543212648267893),(1595,103915727863840),(1596,66498926925102680015872140),(1597,1139547611231649980),(1598,9150670554528803823816),(1599,491552),(1600,29059162144),(1601,128653464518689),(1602,1024032),(1603,21475860593),(1604,8389001248),(1605,139104060121269),(1606,824242854582894726),(1607,65288746582760457151651976),(1608,7584071712),(1609,1139531116342124698),(1610,1139543212647915689),(1611,925728),(1612,113652751979878864227467316),(1613,4192975698799979335998485475102890701579632672),(1614,75264229273503114548084790),(1615,1711436585662898236),(1616,131957099675727),(1617,1612345297286586423),(1618,2028461339989211299521756143894534),(1619,138552290541681),(1621,131955221053473),(1622,10551960991959693385750),(1623,1139547609419391129),(1624,136905372827817),(1625,139104395567249),(1626,136355548954703),(1627,1135026962529230864),(1628,12282167329),(1629,3468402267056731586591),(1630,98412599410714),(1631,981897978934050843),(1632,563001636574986271),(1633,206716307021912),(1634,1360120625791983630),(1635,1927573628011102223),(1636,1121528813870317752),(1637,131957099724843),(1638,51683154042906),(1639,626469296297154363205044256908),(1640,6383294111765278867592),(1641,48362825760364177378099336),(1642,76472675437228434505547921),(1643,7637672708777528352904),(1644,6973648470568407777420),(1645,614091105273031192835504939157),(1646,309515236398254127625273671714),(1647,119857371897991),(1648,66498483964537087903039633),(1649,66196547657538609962229900),(1650,55617266144289887205113992),(1651,76472675473257231524511897),(1652,120407060603014),(1653,138554572243023),(1654,136355146301483),(1655,508966138702020622),(1656,9335174031210683146397),(1657,132506654679185),(1658,517965638221094938),(1659,48362678168397189192204428),(1660,10470162465),(1661,1121529912375025817),(1662,206716307046487),(1663,8154420235271450837128),(1664,1612345297286586406),(1665,166035852705830),(1666,8855491110951476633678),(1668,131951864963100),(1669,1121530463137374361),(1670,75263491412736369298186390),(1671,113260167282721),(1672,1666395090153300023),(1673,6308626461),(1674,1135035763588415581),(1675,623988277693590458920372224148),(1676,139104395698349),(1677,126454441230369),(1678,30226503189645947121713167),(1680,7416311777693990502540),(1681,86447494243330724112629774),(1682,831929559200759143003972558859),(1684,131951596797985),(1685,10604445729),(1686,1117005967486820430),(1687,871584749913088801010831032352),(1688,203417369329699),(1689,1135026961186545691),(1690,1139547609419407541),(1691,1135043455740772441),(1692,1116978476474892316),(1693,113812742217867),(1694,981897978128842767),(1695,940910601039015841510602686524),(1696,1117012018358452376),(1697,1040451924875927691),(1699,138554169589803),(1700,1040450275608486038),(1702,981897973699174427),(1703,86446239810655325788561430),(1704,9150553451042148909206),(1705,109416420733248415315361820),(1706,8966104026349407748235),(1707,1094496219781808306),(1708,986399382491603083),(1709,9335169515515353694236),(1710,64983231206553371181047834),(1711,11289920817006494769170),(1712,9335169526511208923336),(1714,128653061865505),(1716,131951596527649),(1717,6174736416),(1719,716152614832693382),(1722,856725237389638850565110456402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b411f898b0a95 0x13041dc8c25098a 0x8fe1e281f3085a 0x18ea1a1c3c509d9) (w 0x312c36344c584da 0x1d2c18281db09d2 0x30bc3a3454b80d6 0x14fc18c826d0466)) (q (w 0x35a403587530c76 0x11dc22c89e303b6 0x128422c84770a96 0xecc1e2823f0686) (w 0x7cc21684c10772 0xf1613a87f88687 0xc14468826d0c76 0x12841a1874f03b6))) (q (q (w 0x7cc11f847708b2 0x34ac428434380d6 0x128411f84770686 0x8fe03581f308b2) (w 0x209a1a1c1c90f19 0x1f84675806b0dba 0x10b426083b908b2 0x1d722a5c23f03e6)) (q (w 0x1164250847713e2 0x1ac11f81f30a96 0x73c11c893483e7 0x1d9c3a587d90606) (w 0x2dac3b8423f997e 0x278446b806b0d46 0xb5c00d454b80d6 0xb5e28e834f0a12)))) (q (q (q (w 0x16963e986b50f01 0x19860358a4d0ecd 0x1e2c22980e91805 0x30ac2a5817d07d6) (w 0x21dc30b89e111ae 0xd4444046dd80d6 0x19ac35b8c6e8dc7 0x8e44da82f907d6)) (q (w 0x1d9c3ec823f0606 0x213211fc7d3197e 0x25b469c466b80d6 0x1daa44fc31f0606) (w 0x26d41f5854b1a26 0x15dc136850b113e 0x19ac33883b90d26 0x1d8a44fc06b0942))) (q (q (w 0x3a451f867d0606 0x109c34d84530512 0x1ac18c889f0986 0xb5c530423f847e) (w 0x8fe0f9823f05af 0x34b444fc9f10e95 0x8fe11f84ec926b 0x1ac3b381d51499)) (q (w 0x21dc3618d2e92db 0xfac2a549c980d6 0x25744b689c9136a 0x54468449c992da) (w 0x1ac4f088d702fa 0xfac4da8d6482fb 0x1daa0bec54b02fa 0x27240be89df83aa))))) (q (q (q (q (w 0x31bc3b3417d92da 0x12840be496d8fa6 0x29d449a417d847e 0x12fc2508a61069e) (w 0x12841fd493580d6 0x12fc25e8a8507d6 0x29d450643fb926a 0x12841fd8a61069e)) (q (w 0x7cc0be84bf047e 0x1ac64887da82fb 0x6fc1a88d6e847f 0x76c3a5810d14ea) (w 0x51c11f81c1173e 0x29844f088d70916 0xfee03584bf0942 0x35720bec17d09d9))) (q (q (w 0x1ac61587811616 0x24d450586dc926b 0x1a6a49ac4a10dbb 0x159c47284c3197a) (w 0x1e140ea8303183e 0x24d43e9876b0fee 0x159e0be81f300d6 0x12842b386dd12cd)) (q (w 0xb5c276456782fa 0x326236ec1f30ace 0xc8418082ff0d76 0x1a0c16b86f90fea) (w 0x19ec37f846507b2 0x1284301884d10a2 0x1fcc3e185e50b06 0x29841b087fd0f36)))) (q (q (q (w 0x2a1427642d780d6 0x278446b8d7507d6 0x12f425f84a100d6 0x259c2b3817d03e6) (w 0x42409e417d8dba 0x29343af456781b2 0xfac22980e913ba 0x30ac4f088d70916)) (q (w 0x35843b946bb80d6 0x235c3308b6b07ba 0x27d41f5842713c2 0x2c5a36ec06b0942) (w 0x1a044ae484d8666 0xc0c544874f021a 0x1b743e987fd0ed6 0x21344fa84270942))) (q (q (w 0x1ac0f9817d09d6 0x1f4c6b0895c8d03 0x27d421386810d76 0x7cc25084eb109a) (w 0x31dc54c468182fa 0x1ac2a98a951672 0x243c62180b28d77 0xc6445181430326)) (q (w 0x77c36ec10d006e 0x1b0c35d8d2f1292 0x298403584a110ee 0x228e0f9868102fa) (w 0x1aee35d8be31129 0x1aec3e982d712b9 0x228c0f984a114c2 0x2aea16bc17d0d02)))))) (q (q (q (q (q (w 0x154c4c54681823e 0x31f421384c28d77 0x228e275884d13ea 0x1adc5b58d0912d9) (w 0xfac4ef806b10ee 0x228c275884d13ea 0x228e0be82d70942 0x89c13f81450615)) (q (w 0x65418981fd044a 0x2a5459c8a990622 0x12fc0e085530672 0x17c4e04195897a) (w 0x26d445c81bd0616 0x10ec229845113de 0x9d418f490f8382 0xbcc68181be926b))) (q (q (w 0x1edc53d810d0412 0xf740a3880f1a52 0x243c1f583fb0916 0x1adc54384a103b6) (w 0x180c331865510ee 0x65427581c10632 0x5f40f982d71146 0x228c0ca8cab00d6)) (q (w 0xfee0f9817d05ae 0x137c5f486dd18a1 0x228c0ca8a6107f6 0xb5c0e0817d03e6) (w 0xad408682e882fb 0x1a6c28183d708aa 0x176c46783191122 0x13b454385af1352)))) (q (q (q (w 0x6404c800a832b 0xeec0f382e9158e 0x4b405989488033 0x6428184550262) (w 0xad418a824f049a 0x109c26183d70776 0x26a428d856f081e 0x16bc2ed88cf0736)) (q (w 0x7cc0be819502e6 0x1484276401989da 0x16bc2ed801914c2 0xc5200cc1f302fa) (w 0xf5c59d82b511fe 0x109c46785af109a 0x65c02f89488133 0x2c18882b702ca))) (q (q (w 0x47408d81b505d2 0x1692096c40f14ea 0x259c07486b5165a 0xb9467881fc832b) (w 0xe5c09681951a56 0x12fc530852506da 0x13ac5e983eb0132 0x26a446784a10032)) (q (w 0x7cc0be85af0bb6 0x26630a85728033 0x4b614f889117bd 0x115c2168a651ac1) (w 0x2144687854b07d6 0x128426183b908b2 0x10b44268481021a 0x282c035801903e6))))) (q (q (q (q (w 0x128400c845910a2 0x13ac63e417d80d6 0x5f43854195909a 0x10b426183b9032a) (w 0x2f0c3a5417d8032 0x21246b2823917fa 0x2594250845910a2 0x7cc25f806b13c2)) (q (w 0x28f20cac17d0032 0x2124506424d8dae 0x5f425f89a1032a 0x5f600c81f30942) (w 0xf740cac1d50ee5 0xb5e03588511a1e 0x1dc440b827514d1 0x116425082d68737))) (q (q (w 0x227a16bc01902fa 0x11644288d2907ba 0x64250884900d6 0x7cc16b84bf02fa) (w 0xee450d84ec82fb 0x640be842d0986 0x18645a98af085af 0xfee11c86c70d7a)) (q (w 0x1ac2748d691a1d 0x12041fd839a8903 0xbf423b845905ae 0x5f42d7842d07ae) (w 0xb5e25081f30032 0x23421cdc1511469 0x11643b581d1098a 0x10b41eb82fd0942)))) (q (q (q (w 0x11dc3a781f30b5e 0xf14035801902fa 0x116425083c591a2 0x16bc21683d705fa) (w 0x1d3c3b581d103e6 0x640be82d708ee 0x11cc0f98a6100d6 0x234216bc01902fa)) (q (w 0x21c02a81bf0382 0x22bc06a82810476 0xabc2cb83eb1456 0x23fc13681fd0466) (w 0x225c59c85270a7e 0x1ac17e85af08b2 0xe6e035839a80ab 0x1dcc13a81db11a1))) (q (q (w 0x120435e839b0e82 0x11dc2d7845900aa 0xf1202ac06b05fa 0x1dac0e882fd08b2) (w 0xecc02a84770e9e 0x10b41eb84c30772 0x12840f982d70b5e 0x2984035801902fa)) (q (w 0x7cc00c817d08e6 0x1d0c0e7875e8033 0x22a461b4055870a 0x1cd4104872882fb) (w 0x7ce2138d5683a3 0x2caa16bc06b0ca5 0xdf46504385839a 0x25fa1cdc06b0792))))))) (q (q (q (q (q (q (w 0x10b44fa417d82fa 0x8243db43c5884e 0x1ac38c43fb901e 0x13161368c648903) (w 0x1df22a5c1cd0f21 0x1ac4d94573839a 0x27d41e283b08b4b 0x1ac38043c58032)) (q (w 0x6ae03581aa8c07 0x11020d7c06b035d 0x1ac274444180d6 0x6b603581ac89d3) (w 0x12320d8c06b0361 0x1ac245448d80d6 0x122603584888917 0x111a222c06b0889))) (q (q (w 0x1ac221444780d6 0x123e035848e8887 0x23da1e4c06b0791 0x1ac478461580d6) (w 0x1ad603588d08ca7 0x272a36ec06b1361 0x1ac33e470180d6 0x1c2e035884e8cfb)) (q (w 0x21da38cc06b13c1 0x1ac38d474380d6 0x1dae03589ec8e37 0xd1a31bc06b0c6d) (w 0x1ac498434780d6 0x213e0358938909b 0x216a428c06b16d5 0x1ac56d485b80d6)))) (q (q (q (w 0x227e0358bcc90ef 0x297a431c06b10c5 0x1ac61048a380d6 0x22be0358c0e9153) (w 0x24da362c06b0d89 0x1ac3f448d180d6 0x1e6603587988fd3 0x32ea459c06b1165)) (q (w 0x1ac46148f180d6 0x23de0358ccc9187 0x34ba471c06b11c5 0x1ac689490f80d6) (w 0x24de0358cc09263 0x1542242c06b0909 0x1ac67a455180d6 0x246603589189273))) (q (q (w 0x223a4aec06b17ed 0x1ac408488f80d6 0x1c5e03587169023 0x353a42ec06b10b9) (w 0x1ac288496d80d6 0x33603580cc8a23 0x80a373c06b0dcd 0x1ac2b8420380d6)) (q (w 0x26c603589dc8ae3 0x162a4d9c06b1959 0x1ac526458b80d6 0x2536035894c9393) (w 0x1112035c06b01b5 0x189c3be40db8d5e 0xb2c4484627984e 0x1bc1ea872e9397))))) (q (q (q (q (w 0x1b461be86d08e5f 0x111a4eec55713d5 0x2409049e18c62 0xf541e9835f0742) (w 0x135600f84d48243 0x27f466482b90b85 0x27ae02f81988b87 0x11ae233846b0d0d)) (q (w 0x2b524f6c2b905d1 0x20bc0d649f18ce2 0x2b403181e6905f 0x28ae08f8b6e941b) (w 0x164e2ef859305b1 0x6b251ac3970a55 0x3ac3074a3f8292 0x107405f867e949b))) (q (q (w 0x283650680b0883b 0x84428f82df0461 0x286c12989c48423 0x164c1118a348463) (w 0x11dc17184530bc6 0x7d417f831e8447 0x81c11a82370c1a 0x195413482670402)) (q (w 0x8b40fe4a358cf6 0xc44360857f149f 0x3640cc819b0142 0x29c647c813c94bf) (w 0x298452f4a85806e 0x297e06c8a851802 0x28418b82b50d81 0x3640cc819b00c6)))) (q (q (q (w 0x2a142508a42950b 0x19ac3848a5f104a 0x9b418e8275103a 0x6fc0378c67146a) (w 0x1f2c40380b502c6 0x1cec18c87b90f46 0x1d640ea877503ba 0x7343c781c103b6)) (q (w 0x1f2e0458d6e8f73 0x33f20c6c18d0155 0x290e2bb88430a16 0x150433a8823016e) (w 0x279c4468ac91092 0x2c4055826d00ca 0x17ea05bc4a7027a 0x9fc0c581fd0572))) (q (q (w 0x209405885e90156 0x634669813b016e 0x18c62180b0816f 0x4ec18f82fd0342) (w 0x319c33d818d19a6 0xb405b881d04ea 0x5940b3800b0ff6 0xc643dc87cb037e)) (q (w 0x7543ba81dd0e76 0x7343c781db0eb2 0x19ec64340b78382 0x17243ee47b998ce) (w 0x77439d87b9104a 0x414085800b02ca 0x7343c781db0eb2 0x172640e81d50eea)))))) (q (q (q (q (q (w 0x21723eecd2114c1 0x208c2bb845f0a16 0x4c419c85df0772 0x1fee05580370266) (w 0x279c33a85411485 0x4c42ef8823111a 0x10b405780ab04da 0x1f7432d88250ff6)) (q (w 0x33dc0cc81970942 0x1fb402f81650b92 0x42c08687cb0016 0x1dd439d80b7020a) (w 0x7540ee878f0eb2 0x2de0e081cd03b6 0x12322e4c6170e85 0x232c38c473b86fe))) (q (q (w 0x66409b80b28eb3 0x5940cc477580ca 0xdcc01d478f80be 0x1fee11c876a8fdb) (w 0x269a4f3c08311f5 0x954059436b86d6 0x297e46b848e9487 0x123a542c3f10b49)) (q (w 0xad42fd4a8987e2 0x290a54cc5bb0bbe 0x3543c84a43849e 0xe761d9839c953f) (w 0xf4c056804d00d9 0xce450d8a0280db 0x14945234aa5829e 0x15f44e2857f0aba)))) (q (q (q (w 0x15d42ea4a479672 0x2d6c46245d5948e 0x18c631884429577 0x2b141838aa11605) (w 0xc643db4aa1943a 0x2bc604b81be95b7 0x27f458bcbd30bb5 0xec61d88412965b)) (q (w 0x2cee50d855309e1 0x2eb41bc814711f5 0x157c57148fb892e 0x2cf611881fc95c7) (w 0x2d4e4fe85bb178e 0x157c5e285bb03f9 0x2d6e2bb85e30bb6 0x2d6c293855f03f9))) (q (q (w 0x2d6c29381fc96d7 0x2576445895c96df 0x2dbc68c8ae109dd 0xecc4f94b6b96d6) (w 0x484037861496df 0x22d202ac0d500aa 0x19ac338830b120e 0x3a402a81bd00da)) (q (w 0x29842138a47181a 0xad40fd85fb1576 0x15d42dd85df05ba 0x154c292855d0672) (w 0x2d6c5b58caf180a 0xfe42ea868d1916 0x2dac2dd85df056a 0x1565a98b5b0a4a))))) (q (q (q (q (w 0x343a036cb531755 0xbf419081fd1796 0x16bc5708c8b0a4a 0x13bc57588cf11be) (w 0x19c403687d90aa6 0x1b65a980550cd6 0x13ea090c1c71061 0x71c4d644fb867e)) (q (w 0x20c635784468bab 0x1a640d8843f0791 0x1b2636487188363 0x2292143c2870e35) (w 0x13a2018c031021e 0xae417548a5894e 0x7c09e45d78bae 0x291e06c8198916b))) (q (q (w 0x35aa548ca91144d 0xad45fc4abb88b2 0x7e40fd828295d7 0x176c4f685e296a7) (w 0x2d6e56488ce93db 0x2e825b5c94309d9 0x2e861e983d50712 0x16e45298b050bbd)) (q (w 0x12ce2598337066a 0x1b4a5d5c4a90919 0x9b451346d3843e 0x2f1636584809787) (w 0x13f2143c37d050d 0xdf424744fd978a 0x2f1e3ac85ee978b 0x19fa5e6c3b30799)))) (q (q (q (w 0x282405d841b0086 0x3c35b88f710a2 0x18dc3a18617035a 0x19fe6b583670292) (w 0x214622d845d0d0d 0x1d0a0a8c1511755 0x28261a080db81b6 0x14025d5c305178d)) (q (w 0x2efc24d420b8416 0x70c3444bbf892e 0xb6c16f81fc978f 0x2f4e0ad87f885bf) (w 0x26fe12b85f5137d 0x1c125f1c2910ed5 0x268403647059162 0x305c45f8ad09163))) (q (q (w 0x2fde5e1857c917f 0x2072552c5551549 0x300605b8bf9992e 0x9c433d88431935) (w 0x319c240826d04de 0x1e8c40385e5144e 0x20923d1cc01016e 0x1e8e05b87a3190a)) (q (w 0x2cec41280b71909 0x2fe427787a31046 0xbfc0fa40b7816e 0x208e2e488848f47) (w 0x5462d8b911715 0x222c30a826b035a 0x195433586710472 0x182a412cc6710d6)))))))) (q (q (q (q (q (q (q (w 0x6a463682f705fe 0x319c30c891f0cfa 0x2fe62e481ac9677 0x190a417c82f0645) (w 0x3b44d84643818e 0x300e01981409803 0x2ce25ddc1e51775 0xccc3714c0f992a)) (q (w 0x30460878c8c8dc7 0x4ec09f83731309 0x30861368974930b 0x178a0c1c1830319) (w 0x6362ee85b91322 0x2c624c8c0830791 0x110a4f0c0fd13c2 0x12043568d6b161e))) (q (q (w 0x2b145648122961f 0x26ae0ed89aa984b 0x2082613c4290831 0x23844c84c2f84ea) (w 0x129c47848e19366 0x56c10681ac9873 0xb742d98c5e841b 0x310635684808b67)) (q (w 0x21c2380c7050e01 0x327a014c2170052 0xbdc10bcb350b0a 0x18bc33388d71196) (w 0x1616253888502b6 0xd4c207811908ad 0xb8c5648c028e0b 0x221625b8aac90e3)))) (q (q (q (w 0xfe619a85b907f1 0x2eb2601c45f09d1 0x1a02621c33507fe 0x79a340c339158a) (w 0x312e05780ad005a 0x282a32fcd3b0cbd 0x1c4924c6f9926 0x84613f8210924b)) (q (w 0x22623c7c1e10f1d 0x239c38e48998772 0x239e47389d08e3b 0x197a369c4f30da5) (w 0x724242465f800a 0x31de2ae85fc93a3 0x1dd220ec32b0839 0x14bc4e7477583ca))) (q (q (w 0x1f760f287dc8a5f 0x33263ec1d51391 0xb741b840cd8b8e 0xdc6087887085bb) (w 0x88a297c3530a5d 0x171c40842238226 0x60ad80009023 0x20be0398273105d)) (q (w 0x39a438c52309d9 0x9bc36940e78302 0x5b41ac800a8303 0x102c6aa8c3308ae) (w 0x323603788da990f 0x165a648c0750e71 0x31c40fe42cd859a 0xc142a38886992b))))) (q (q (q (q (w 0x5cc02581a08a8f 0x345c0cd417382f2 0x7de05581f6910f 0x2f1264dcd4d0f01) (w 0x151c3fc4bc582b6 0x13c0bc4c9f9042 0x7040ce8a0a9943 0x19fe254867e9953)) (q (w 0x32ae63d825713fd 0x1b0264fcc9f0f19 0x7942b34cad8212 0x32f642485669977) (w 0x1f6a65fc4a70fc1 0x34a660c78d0106 0x16dc5cb4ccd8212 0x5ce0b9819a99d7))) (q (q (w 0x110265fccbf0fa5 0x23ac24f4cf58682 0x1bc48a48eb893a 0x341e1ca8d589a07) (w 0x1e22684c31917b9 0x14fa689c7b301fa 0x10b45b24a8d951a 0x1ecc078875296cb)) (q (w 0x2a3a68bccf50886 0x23242204a8f8732 0x228e13688a29193 0x126a658c5551961) (w 0x27bc1cc84531752 0x50a5d4cbf50816 0x43c171803301ce 0x78c09e403386e2)))) (q (q (q (w 0x1f9c27440e7805a 0x298463b83388fcf 0x117c605814c98ef 0x1c142764d1f88b2) (w 0x146c5b28acc9a4f 0x114c28385929a5f 0x141e08982e308aa 0x4f2244c3c30911)) (q (w 0x25ba15bc143056e 0x16bc4d44d398abe 0x352e18187669a8b 0x238a0d8c6170361) (w 0x14c1df4d4d8472 0x355e0ad87ae9a9f 0x20fa6accd4503f9 0x72e4be87390396))) (q (q (w 0x70e3c681c30ee5 0x297a6aec6970e35 0xdf438c87430362 0x9440fb41b18106) (w 0x9460e6893683ef 0x21941ea805312a5 0xc0c524468d8d1a 0x29260ee873c92a7)) (q (w 0x24524bbc00712ed 0x30ea52fc23700f6 0x209439b4c3b81ee 0x1c9c399872b09d6) (w 0x2a92393c3190e4a 0x31cc19c4825866e 0x351415a81fc954b 0x114a467cc7b119e)))))) (q (q (q (q (q (w 0x6a639c40108e2 0x12f43104d45869e 0x93612686708c43 0x12dc1d988650031) (w 0x626b1c55d0bfa 0x2a2c10a4d6793f2 0x17ec6b3840b1066 0x142447a81fd0b6e)) (q (w 0x26841a7851d1a72 0x2232419cd630672 0x1d0269cc66b0ce2 0x8e4437474183aa) (w 0x2c141b583389ac7 0x2c1634c83c886d7 0x29726b3c57f12f9 0x32ac4674d698816))) (q (q (w 0xe61178038919f 0x8be045810b037d 0x17c07282bb0339 0x56c2474d6d8012) (w 0x4f26b8c3f11adf 0x301c3f24d73884a 0x1f9627b87f3100e 0x1ce39c80730f19)) (q (w 0x289a403c01f1235 0x10dc2ef491b92fa 0x5060a1814103ca 0xabc6388b5f1591) (w 0x27ca21bccaf0566 0x16bc5b785f7076a 0x1c21b82a316b6 0x327c1f38726886f)))) (q (q (q (w 0x251462f872f17ba 0xc642ee84ed0a06 0xb8c08782d9086e 0x1daa393c38b0712) (w 0x351c3ff879302b6 0x1dd4625472f9912 0x1dae136897d011a 0xb44a2ca43062d)) (q (w 0x1cbc0e08bdd1952 0x1c9c2e985770ed6 0xe2c1da83b719be 0xa2418c89f30712) (w 0xb8c16c8299086e 0x16442ef4727821e 0xb8c08782d90e4e 0x164438984f08b23))) (q (q (w 0x1cc412887248b23 0x1d0c30b83e71a46 0x126c03781c1193e 0xcc1ea81430282) (w 0xce41a683750a4a 0x164c15982a30b62 0x164456485e30bbe 0xb6421b8319000e)) (q (w 0x50a019c2e3021e 0x13241ba83710322 0x2b24171810f0672 0x2b242f185df0866) (w 0xb6421b803316de 0xa2019c2e3021e 0xa6019820f0426 0x2e2c3c68c5b0ba9))))) (q (q (q (q (w 0x20143d08b910632 0x19ec13a87570f92 0x1d0c6338a270c2e 0x17543ab4033801a) (w 0x5320a0c78d17a6 0x2d02019c0290066 0x192439f41918a36 0xf9c39b87330e56)) (q (w 0x9446658b8c84a3 0x10b4695849b028e 0xb2c25985df08f2 0xce420285b10b2e) (w 0x240404684d912fa 0xc6427581910a42 0x6961ab81a51682 0x2ec4549852f0ced))) (q (q (w 0x2572109c213000a 0x212c480806f011a 0x244443986710c5a 0xa465c84eb04ea) (w 0x24443c64251834a 0x9443ab87f913a2 0x694109814d0052 0x34ac64b42518322)) (q (w 0x18c2151c3190052 0x1d5c0a083f101de 0x118440e87f90f1a 0x94418c80290546) (w 0x6440d28213029a 0x1e4c69989ac8283 0xe4c27641918eba 0x1d720d2c14113e6)))) (q (q (q (w 0x84e3ff8793090a 0x11fc19b88b11541 0x9461e0805516b2 0xc641288c850425) (w 0x5340148cb9034a 0x2bfc27641a58282 0x6945158355158a 0x69648d81418282)) (q (w 0x69443681410065 0xcc0148cb88067 0x220435c83ce8053 0x704016808d06aa) (w 0x50616d8ce48067 0xac071834d08f9 0x7f4107803115da 0xc64505814119a2))) (q (q (w 0x3424046802d0066 0xae08780290382 0x1a412d83b90339 0x1a62158d728067) (w 0x32e20d2c11f1319 0x16402d402b8056 0x224433838d00c2 0xcec03789e080b3)) (q (w 0x2cdc4ce859680c3 0x59404381be841f 0x96e04788da84a3 0x27a2151c8db0299) (w 0x177a159c01909d6 0x10042d88453059a 0x277411d42cd8672 0x2b7216dcc610716))))))) (q (q (q (q (q (q (w 0x10044fa43558a4e 0x94219ac33508de 0x32422b435783c2 0x1e7a1b8c5970a06) (w 0x275a1bac1ed17fa 0xf642358d6b0946 0xf3e1388a26871b 0x55431b80bb091d)) (q (w 0x31fa21bc7430d6e 0x12844a6446f85fa 0x11ae526846a88fb 0x2d12242c3690da5) (w 0xbbc33e42298452 0x1a92259c63718fe 0xd4c34644d98666 0x14be21485648a4f))) (q (q (w 0x1d5a2c8c8d70e31 0x139c50445939356 0x1d6c28d85928bab 0x18c6284850b19fa) (w 0x175437f86778ea6 0x139424645d58cd6 0x238c18e88b28e27 0x128c25288cc8e4f)) (q (w 0xf24105837e8e57 0xf6427288cd10a6 0x1c6c35b885907b6 0x1a641a083ed0e86) (w 0x1d443a487450e86 0x1cbe10483ca8417 0x46c18c874708ae 0x3a449e476b87d6)))) (q (q (q (w 0xfac18c894b0e8e 0x319c33184f90782 0x82c3a6876b1a56 0x82e695871b10b2) (w 0x27023b5cd6d0f1d 0x17c69580870382 0x1fb240ec7410616 0x114405580af0452)) (q (w 0x14043805f103a 0x1d04105875307d6 0x8a669581c10616 0xf2418e84870d89) (w 0x1d0c6338699146a 0x13ac3aa44878522 0x1d0c34c83c906fa 0x1bc24380b70fdb))) (q (q (w 0x2c05a8163037e 0x96422b833b06b2 0x1d1418c87470452 0x34ac3a087510e92) (w 0x82c3a983eb0382 0x49609283568453 0x1d443a28d1d0fd9 0xb1a243c3f1016e)) (q (w 0xcec21f863103fe 0x82c3a983c1090e 0x19ac37f8c670cc6 0x82e114874d0e8e) (w 0x57c51a831d11c5 0x1222114c07b046e 0x5c19e86050e56 0x1adc27384430882))))) (q (q (q (q (w 0x319c3a182290d5e 0x2ce42d687548453 0x28d413682750eae 0x1d443a4874518ce) (w 0x8a445c81bf00de 0x1d243a2800b016a 0x10fe69581c10ea2 0x9c01285d50e99)) (q (w 0x22c0df80e904b2 0xf0418c8747087e 0x19f2012cd2b0382 0x6405b843f8522) (w 0x17c09280e9033a 0xc643a3802506ae 0xf0424181c11a56 0x17f42a98bd4804b))) (q (q (w 0x1284247837d0eaa 0x51c3a185a50d6e 0x1b343aa4025804a 0x9fc2be85410aa6) (w 0x1c6c36d83dd0eae 0x94189831103fa 0x34ac3a083190416 0x5742d240258616)) (q (w 0x9c42a744878452 0x34e40cf827504de 0x1d542a0853f0466 0x2eac30c837906f6) (w 0x1d1463389b70d46 0x82c012875d094e 0x9669583190e8e 0x27020cfcac50599)))) (q (q (q (w 0x21fa105c3d500ca 0x2a166c3390692 0x270402f825916a2 0xdee047887f10da) (w 0x21fa244c4eb17ad 0x82428084e78676 0x344405b84890ea6 0x21643a5808f0906)) (q (w 0x49424086f30e36 0x1d1c105837b0e9a 0xc64012874b011e 0x7041858d2b0e82) (w 0x324c2978ba0804b 0x358c3ae87530976 0x1d542b582750a86 0x2ad43f7437b9286))) (q (q (w 0x201c1b6800b0672 0xdec3ab857710fe 0x195436d85370a82 0x8e41bc8c670e36) (w 0x6fc3aa83d30416 0x1d3c0b3808f1286 0xc643a38125004a 0x7041858d2b0e82)) (q (w 0xcec1a0867686f7 0x1d2c1f58b6d088e 0x9b4446448981d2 0x12845d585410afa) (w 0x1224649849b0eba 0x1d0c33d86ff0d5e 0x34ac0b38c670cd6 0xa4432789128913)))))) (q (q (q (q (q (w 0x16b62a08baa8a5f 0x128425d857d0eba 0xc7429780b715a6 0x2c05a8a3504da) (w 0x18640df806f0116 0x1d1463384890cc6 0x1d1c0b387510e92 0x164c0e08d2b0632)) (q (w 0x1d3409280250e9e 0xc2c69587410632 0x22c005412586f6 0x9644e181bf081a) (w 0x1d5c602857e84b3 0x34e413682750152 0x1daa054c0050eba 0x17c05484bb1886))) (q (q (w 0x59c0928259010e 0x34ac3a080250e9e 0x1bba054c1c10616 0x49625c84b5158a) (w 0x1eda12cc421016d 0x7421bdc75701e2 0x308a0e8c3fb07ce 0x26fc2be442190e2)) (q (w 0x14b41b683a68913 0x1e1461584ae874f 0x14b648f82f4895f 0x1b922c9c89d016d) (w 0x25dc05b45d58a42 0x21ec0e18c6a8c63 0x8c431581fc8c9f 0x19de0418bf88c57)))) (q (q (q (w 0x1b963f089370fa5 0x3c405447418cee 0xf6c0af83f28e8b 0x1d26446879287e7) (w 0x1d361f8859b10ed 0x1f6a376c15b0dd9 0x2f443c847519922 0x102e20580b68eab)) (q (w 0x2da14cc299016d 0x16dc05b429b8536 0x165e2cb80b68b6f 0x13c2275c4eb016d) (w 0x165405b44f18b06 0x163e2c780b68b2b 0x2da20cc5830831 0x16d405b45af8b5e))) (q (q (w 0x100620080b68b6b 0x2da202c405016d 0x160c20944098812 0x104620880b68827) (w 0xa82207c40f016d 0x16c405b42a18b06 0xa7614e80b68b63 0x2da342c5830d09)) (q (w 0x160c27747ed9306 0x20762c1899889df 0x2da425c9ff016d 0x160c52d4853940a) (w 0x227651280b690e3 0x2b3204dc09b016d 0x160c53948b98b06 0x20a641480b692bb))))) (q (q (q (q (w 0x2da4bbc5831561 0x160c54e498395f2 0x266659180b6931b 0x29b24cecadf016d) (w 0x160c55649ab8b06 0x26fe5aa80b6935b 0x292a4ebcb57016d 0x2b4c05b49e98b06)) (q (w 0x27fe2c18aca93eb 0x124a32dc5830cb5 0x302c05b44938b06 0x5d60ba80b6940b) (w 0x2da512cae1016d 0x2bcc05b4a439846 0x293661980b69497 0x204252dcc7b016d))) (q (q (w 0x160c2e048118b06 0x29b66aa80b68b83 0x226234dc69b016d 0x160c44248998b06) (w 0x13562c184d4910b 0xeba41ac5831069 0x135c05b43af8b06 0x6600c80b689af)) (q (w 0x2da4dec9bd016d 0x33c405b4a7397ea 0x1bbe37780b69527 0x2862543ca87016d) (w 0x160c2e14a198b06 0x105e2c184168b87 0x2da1d8c5830761 0x2d6c05b48df91be)))) (q (q (q (w 0x16ce2d980b6953b 0x2d0a550c58316cd 0x160c6134aad8b06 0x1c1638280b69563) (w 0x2da475c58311d5 0x356405b4acb9956 0x2b4e5d480b6959b 0x2da56ecceb016d)) (q (w 0x2a3c05b4adf9a3e 0x2b8669380b6951f 0x2da2a3c547016d 0x20cc05b42b38566) (w 0x188631080b69067 0x2da579c5831a5d 0xdc405b4af9990e 0x83e10780b686e3))) (q (q (w 0x2da2c1c5830fc9 0x131c05b47e5919e 0x233e63980b6898f 0x2da19ac335016d) (w 0x7cc05b4b239ad2 0x67e0cf80b683e7 0x2da092c125016d 0x2d8405b44218842)) (q (w 0x18ae31580b69687 0x23ba05bccfb016d 0x141c44d48ef83ca 0xb8c1118477168b) (w 0x17ec2ae85be8447 0x315c38d45bf8bfa 0x2d5e22f87fc96ab 0x1b225adc3050bd5))))))))) (q (q (q (q (q (q (q (q (w 0x186414689790556 0x7e416e4b5f98ce 0x158e2b18bca85bb 0x1eda012c1db0049) (w 0xa443fd4b61887e 0x165c2cc870a96cf 0x2dbe2508d6a96db 0x31f43b14b8d88b2)) (q (w 0x2ea60ea8c7e9743 0x26325e5c3331a81 0x12dc4c649a39346 0x1eea5e8c337071e) (w 0x31045a74bd58dba 0x2f5622c8bd497eb 0x2e325fcc1370155 0x1eea5c6c77d039a))) (q (q (w 0x19ac22c86ff0ba2 0xc045168a26980f 0x16742cf8c7f0d0e 0x301c516c3690e16) (w 0x1eec0e68d6b075a 0x11643d487950f62 0xf7449d4c078efa 0x302e0ed87469277)) (q (w 0x9445dd80d90015 0x9444ed8be684a3 0x2eea128ca61006e 0x944117810b0312) (w 0x22c0c1410b94c2 0x17c5f34189845e 0x222a128c1bf0156 0x26843da88f904da)))) (q (q (q (w 0x9440378b7b0f6e 0x319c32a818916ea 0x298401b84bf0216 0x77439485730217) (w 0x70460581d50ec6 0x17ec11285d68313 0x62c5f380e70276 0x94402f8b75030a)) (q (w 0x26920c5c0b10156 0x1b040fe8225045a 0x2dd40058cd519ce 0x21c04587ab17ce) (w 0x7f20c5c18b011e 0xd45ba8cd519ce 0x15cc116c18b005a 0x1d8a0c4c1890382))) (q (q (w 0x302c0c485d783aa 0x26960ee87288313 0x10d44c241898312 0x2f9c2b949db866e) (w 0x308e0e0813b16f7 0x308c0c282510ae5 0x175c0e080ab00be 0x13c5c6819884a3)) (q (w 0x514611808700be 0x51612885d70382 0x3645c6c7cb0ae5 0x5162eb8251028a) (w 0x58c4ea82b51289 0x6240e085730272 0x2aa128c1450bae 0x70412885730f96))))) (q (q (q (q (w 0x22464488b7684a3 0x221c0cd82af01a5 0x10b4212889102c6 0x70409c81890f7a) (w 0x1edc38185d7026a 0x19c418f893504da 0x1eec182866b0e16 0x9440328ac90ae6)) (q (w 0x11642eb81890f7a 0x8bc0054135828a 0x2f9c09e80d9030a 0x175c02f81350382) (w 0x93c18b41398ae6 0x2dec0438572828b 0x94609c81c10156 0x2e340e081390155))) (q (q (w 0x704128813d01b2 0xefa09ac5d7026a 0x95c19c800b0722 0x6743d780e301b2) (w 0x70425084a70332 0x4e62eb81890f7a 0x293406c80190331 0x22bc2b9810d0f96)) (q (w 0x6243de81c105fa 0x14401942518bae 0x38c06c83390016 0xce2eb81c1032e) (w 0x9464c282511661 0x364047813f0332 0xbac2b987cb020a 0x7040fd81390066)))) (q (q (q (w 0x4fa019c7bb0bae 0x1f2c047810504a2 0x66415a84a10ae6 0xcc0fe80e113aa) (w 0xce3dd85d70382 0x175c0198b750ae5 0x29401a802d006e 0x33ba019c1350142)) (q (w 0x1ed43db854306fa 0x4e612b88ff0afa 0x14ac275861b0f69 0x18ec20983eb0f6e) (w 0x4fc4ed863501a6 0xb9457582bd055e 0xe743d7813903fa 0x66418284a1156a))) (q (q (w 0x41406c87ab13aa 0x1f2c043808f16ea 0x1ef40e080330ae6 0xb401b85d70312) (w 0x284052806f006a 0xad41754033826a 0xaf466c81fc814b 0x2d3a09ccb370b2e)) (q (w 0x1eec5bf8b1502fe 0x251c09c865b0bbe 0x17c2508ab50f5e 0x2f9c082814d0f1e) (w 0x4cc098812b021a 0x15cc5ba81bf01d2 0x6243de81c105fa 0xd401680370bae)))))) (q (q (q (q (q (w 0x2f9a099c033026a 0x2dd40df812b09fe 0x4d401685d70382 0x26942b981330066) (w 0x4ce14485968067 0x1ef2019c0331815 0x4e60198135990a 0x27b20bfc38f14e5)) (q (w 0x289a128c57f044a 0x12ec136827d19f2 0x157c533855f0afa 0x104e0ea877685d7) (w 0x12044218a110b99 0x14ae03788c289ff 0x157c2fc859909fd 0x157c5ce8cb31492))) (q (q (w 0x150e6598cf889ff 0x2b8a2b9c5250b01 0x16062af857314c2 0xfac1f889b50299) (w 0x2b242fc85990d92 0x2a41488ae3097e 0x2f742af8a2503b6 0x150c68c858117d2)) (q (w 0x204a175c4ff05d6 0x2f0c59c44ff9ac6 0xbac2af8bf68a87 0x1734422832085d7) (w 0x11640748bf48baf 0x32b45ef86c1029a 0xdc0e08c8b1686 0xa6c2cb461b8622)))) (q (q (q (w 0x17c41c283eb07e2 0x3144250861b0aa6 0xdc65e814d0976 0x34ac0e08bdd14c2) (w 0x28c2bf429b897e 0x31c0cb83d3074e 0x2f945ac82b711fa 0x157c2fa83a103fa)) (q (w 0x36425d80090aa6 0x298429484bf006e 0x2fac64581fc870b 0x15f42bb814f04fa) (w 0x704294838512de 0x34ac06c8bdd14c2 0x9f4624429b8536 0xe1429481fc870b))) (q (q (w 0x34ac53080370536 0xa6e50581c117ba 0xb1c1a782091a35 0x319c0138663024e) (w 0x322c074857506ee 0x1be42d585ce804f 0xf641f883ed0d06 0x19ac5858b2b0dfe)) (q (w 0x17945da82a516b2 0xd843c2877f0f0e 0x53454b845917ba 0x128447c8d2b08ea) (w 0xdc1c28a9f0976 0x12f425f83391a56 0x7340e08a0b17ba 0x2ebc45a809c854b))))) (q (q (q (q (w 0x2cc058819300be 0x2f7c01381888327 0x64c5da8c8f056e 0x2f746958037054a) (w 0x12fc19c829b0382 0x2462013ca0b097a 0x198c633418988be 0xa6e18c80328327)) (q (w 0x2ac4e0837308a1 0xdde18e852e854b 0xb221d0c1db0151 0x7543b743a7840e) (w 0x26604c8c3687db 0x18ea099c5990265 0x119c12245f19146 0x1af438484e907ba))) (q (q (w 0x119e2aa8a12848b 0x292c2d78a971141 0x2e5400545f58aa6 0x12e419989f31a0e) (w 0x1e621c4c3891742 0xdac278461b9852 0x1ebc3d5865b8712 0x1be6019845913c6)) (q (w 0x3372381cbc31389 0x27141368323079e 0xcc3d487950f62 0x189a3b7c66b0ce2) (w 0x345c50483eb1502 0xf6c3db876f0f66 0x278c3d786f907ba 0xcc6b584a11742)))) (q (q (q (w 0x53424086ad08b2 0x13c237ccac9158a 0xf743db876f9342 0x1dbc3de47cb8f7a) (w 0x139c3be476f8df2 0xdac3d789d11442 0x1edc1f3872909e2 0x1d1c562814d0ede)) (q (w 0x1be43e587ab1592 0x139e22c84810d5a 0x1b7227dc36909f5 0xfc41a346f988b2) (w 0x1ec4516885c8edf 0x1eec25287a90f2a 0xcc22c8d6b09ce 0xda425847cb8f5e))) (q (q (w 0x1ec45ea892310ba 0x210c5d0817b0f52 0x11646b583ad0902 0x1f2c24187bb0066) (w 0x8b4603417b89ce 0x2f2c5d084bf03ca 0x26b43db422d82f6 0x12fc116872907ce)) (q (w 0x1eda116c17b1742 0x258c0fe83e71962 0x13c425f855915ca 0x9fc49d44e78f7a) (w 0x15742fe831103fa 0x12fc1ee87b715c6 0x1ed23e5c17b1742 0x5ec1bc838b0c36))))))) (q (q (q (q (q (q (w 0x1ed46148b548717 0xe2c1df85410ab2 0x1ca403287cb0f56 0x2e8425f822d09ce) (w 0x13c2116c17b0f7a 0xe245b9438b95fe 0x8b44f187af02f6 0xefa1c4c4590066)) (q (w 0x13c41c784e78aaa 0x1eac1ef872900ca 0x12841c487b70cb6 0x11644f18d6b0f5e) (w 0x8b40bd8ba10066 0x8b615782a082f7 0xdea1c4c6f30901 0x186e33e8745192e))) (q (q (w 0xc7a266c3f10999 0x25fa32dcc670cf6 0x229c60147458eb2 0x9d443747cb8642) (w 0x226e171889a9123 0x22865ee80890015 0x1c94453c1dd0dcd 0x111c19d8d3a916b)) (q (w 0x1e0c1f584810d5a 0x1e0e60880e9116a 0x32c3c188070245 0x113c69d88b48247) (w 0x48c2258a2b0016 0x2c6c30a41238196 0x734091878381d2 0x15c0cc41238246)))) (q (q (q (w 0x20c43a148f9809a 0x23f60f289ea9063 0x5341f5833b1061 0x24ee4be83229247) (w 0x248e22780e91245 0x201c09341238246 0x209a403c1230196 0x113c1ea47f18fe2)) (q (w 0x198c49e4945900e 0x1df4074878918ce 0x113c225868d0246 0x23e45054123900e) (w 0xa445e0468d8382 0x113c3c148f98902 0x2282091c8070246 0x48c0658945003e))) (q (q (w 0x48e64b878c803f 0x7c0de892307a9 0x17140968596803f 0x65c21a812b01c2) (w 0x106400c412d833a 0x17442cd87f0886b 0x12e421a444f8b9a 0x1a9c1fe4337866e)) (q (w 0x2824418841b017e 0x18dc01f807f0682 0xfac2c940bf8c2a 0x19f435782890886) (w 0x11121fec0f10e86 0x12341bf83c301fe 0x1abc27283db0b4a 0x2ad21bfc7430d6e))))) (q (q (q (q (w 0x8e43cc441b97c2 0x2b1429344458652 0x5a40cd45c5964e 0x19a419246a7956a) (w 0x1e0e19589568cd3 0x35ba403cd5d1321 0x1e0a491c32b0652 0xc9c40343898712)) (q (w 0x201e3df87838652 0x24f622284eb0f8d 0x154c4d08b271355 0xe2449e49458a4e) (w 0xc9c104885a8713 0xce21c4c3890f8a 0x2b24174485b8b62 0x16462c8892285d3))) (q (q (w 0xcae19583271505 0x1f32491c4450f8d 0xbf44fd84bb14b6 0x24c42a888590eca) (w 0x1f3c13a83270e36 0xc643bf81cd0fd2 0x1f123e7c3890f52 0x1f163e487cf127a)) (q (w 0x1f261ca88670fd9 0xca4193814713cd 0x23823e7c77f039a 0x7343e78a4d01d2) (w 0x1efc19483270efe 0x47453643278f92 0x4761c487a9064e 0x2b143e6853b1461)))) (q (q (q (w 0x1f14569838f08b2 0xc9e539877f039a 0xe243d48a3b09d9 0x2992194c3270816) (w 0x24941cf845715ee 0xca40058ae10232 0xe243d48a73064e 0xc9e08e840b0f8a)) (q (w 0x5a422c85f10ec9 0xe243d4899909ae 0x5c2194c4a10f8a 0x47c5268c0d0972) (w 0x102c1c487a90016 0xc9c1948327023a 0x4761c487a90632 0xc9e1c483190f51))) (q (q (w 0x4743e0845f0655 0x2b9c4ce81fc8653 0x2c0c1cfc9dd0657 0x1f1c3df8393127a) (w 0x1dfc08e84450f06 0xe243d487c5064e 0x290a08ec3290f9a 0x271411881fd044a)) (q (w 0x2b12194c51b0b66 0x11162d787e5157a 0x1ea418c85910efd 0x4743e183898712) (w 0x2c44586411d89de 0x28fc0d68765028e 0x7345f7861718a6 0xe4c08e83270efe)))))) (q (q (q (q (q (w 0x126a08ec3890f86 0x201a1c4c38f139a 0x248c193877f023a 0xc9e224835a823b) (w 0x56603c81590359 0x17fa1adc0190889 0x6b2222c42f097a 0x167c36944bd9082)) (q (w 0x273226bc5d10b9e 0xce22c8c9ef0dc6 0x2e540b845d187fe 0xd243184171893a) (w 0x30322f8c40f08ae 0x35aa260c4c1084e 0x26ec0d5446d88da 0x107620e84428bff))) (q (q (w 0x1eda221c15b0bfd 0x29aa2ffcc970c36 0x90e121827504e2 0xf3c13782a70c21) (w 0x227c1c6867d18fe 0x1a2230dc11d03b6 0x75c48341cf839e 0x1d96568882083af)) (q (w 0x8fa3bfc40108a5 0x1ec302478387ba 0x9aa3d4c11d0102 0xa9c5c587a905da) (w 0xb1c1618a270172 0x20143d087b707f6 0x1204309823f0f06 0x1e0e63f871b116e)))) (q (q (q (w 0x2434246864708f9 0x59c0b187f90016 0x21ec0f081bf0eca 0x181401e8043007e) (w 0x23c1768915001e 0x1c6446b891b101e 0x3a405c866b0ce2 0xa9c5c583fb058e)) (q (w 0x31fc240861314f6 0x207c3db8a27100a 0x6b23dfc11d0f42 0x31b429a826b008a) (w 0x2e2c5c987bf0246 0x29ec16380b9054e 0x289c30988b70c2e 0x120438d874318fe))) (q (q (w 0x1edc3d0880507f6 0x13c420747bf823a 0x224046800b15fe 0x352446d83531092) (w 0x3b40a689cf0eae 0x1edc30a8b1901d2 0x182a3e0c7430c2e 0xb1c1618c6d054e)) (q (w 0x9c43e0826100ee 0x289c309826f12fa 0x1e84402848118fe 0x1efe08e87bf0f6e) (w 0x18423e0c1e116a1 0xe3608e838d079e 0xfc0aa801314a1 0x185431b883108ba))))) (q (q (q (q (w 0x55608e83f117ea 0x1e723e1c3a50671 0x29e23e2c1eb1a02 0x16426147c7872e) (w 0xc3c41044c38032 0x6b431686710ee6 0x21ec63f430f8f1a 0x185c12f8a3e8f93)) (q (w 0x1e343a1864f11c6 0x51c0e1887b0ee6 0x1f22327c16902da 0x2dac31847cd8386) (w 0x3f431b40c7818e 0x270a403c7eb0f9f 0x9b432648319762 0x207c0e486029083))) (q (q (w 0x248e250845908e6 0x128440f88390c05 0x19ac12288208c07 0x14c41a186030b26) (w 0x248c4df87db131e 0x1664219833906c2 0x3243c687570b2e 0x2452681170212)) (q (w 0x126c2508995100a 0xd0e08e84110c9e 0x78c0ef887b1275 0x205c66587988c07) (w 0x13ac426483992f6 0x263c1ec88cd0f52 0xd9c22d88390fb6 0x2438d8d6b0d2e)))) (q (q (q (w 0xde440287a1016a 0x1fac24d84a1093e 0x474208864f0686 0x16bc359882086cf) (w 0x193c24d84a10b32 0x2eec04b445b8822 0x34a40ca8839156a 0x165c0618893037e)) (q (w 0x1c38c88cb08b6 0x127c1bc849b0012 0x116e0e0864f0822 0x265422d8ac91a51) (w 0x116e1b384110c9e 0x116c359c1cd0f19 0x324c410445b86ce 0x7343e5887b060a))) (q (q (w 0x193c24d84a10f1a 0x207c1a187eb0822 0x324c0ca83668f97 0x21321b3c4110c9e) (w 0x263c275871b0d2e 0x1ce40df806f011e 0x70469481dd020a 0x104424f83790012)) (q (w 0x20841828c7f0c9e 0xd0c3f587cb06ce 0xf1c06d434388b6 0x3bc30a846106cf) (w 0xf1e0e687eb0eae 0x261445782e3103d 0x221c18284a10972 0x1dcc64981e51042)))))))) (q (q (q (q (q (q (q (w 0x319c33381cb0e0e 0xa24327878d0e32 0x1c00488930186 0xc6414b834301a2) (w 0x7943808772852f 0x70c380445b8382 0x4ec01b86a70ee6 0x224c061828908b6)) (q (w 0x116e3c680070012 0x70c4108aaf0275 0x3f44d9845b0382 0x224c061864f0f1a) (w 0x262222dc0070012 0x78c09f813b006e 0x224c061864f08b6 0x1f6c06880070012))) (q (q (w 0x25f40e987728277 0x70458c878d03be 0x4ec39c8751125a 0x19ac3a186710c2e) (w 0x8b415081f9055a 0x224c06182970f6e 0x1fac1a180070012 0x2444989c28187)) (q (w 0x34632780d1000e 0x14fc18486191565 0x1dcc44c88210dea 0x2c3419c88c50b1a) (w 0x101c1f5834317c2 0x13c209dc64f0922 0x74e1a1864f12f6 0x4ea0fcc4f10685)))) (q (q (q (w 0x31641c9897b10ca 0xd0c148864f03f2 0x250c03089a68277 0x1edc09d84ee80c3) (w 0x1cc09dc3430632 0x7e616b888a80e7 0x4ec04a4297902e 0x1c4be82971286)) (q (w 0x316a039c0730012 0x7340d781ad01f6 0x1d0c30b87a10f1a 0x298c4594095823a) (w 0x47438d88b71256 0x98404a8b8a8277 0x1e340e6813b144e 0x20143d080b50632))) (q (q (w 0x2d7c665840d0fd6 0x2561a183eb102e 0x1bc404a89570f6d 0x2561a183eb0e32) (w 0x70c0d7c92f061d 0x13bc5d1834b161a 0x250c4d3806f011e 0x101c03980950726)) (q (w 0x1ce0e983430c9e 0x137204ac1091819 0x30c3ab80ef038e 0x1cc3ed80d10fd6) (w 0xf1c3ed40c38f1a 0x32941b340d18f1a 0x18dc30a815700fe 0x1e8405a81cd023a))))) (q (q (q (q (w 0x3f403987db100a 0xb7a0e1c78d0fd6 0xdc360826d15f6 0x2740e5883f03ca) (w 0x41c3c68009000e 0x72c03288ee838f 0x34c20381c70672 0x73463387cd01b2)) (q (w 0x3440e187b7020e 0x30c3c680730c9e 0x193c004883080e7 0x19f20e1c073081a) (w 0xa443c6875701da 0x3643e641c78f6e 0x193c0e181c7199a 0x1cc20680c30686))) (q (q (w 0x1bc1bb8a3480e7 0x30e08e81c1037e 0x77c41084bb0335 0x1f2456882fd01b2) (w 0x1cc335867118fe 0x1e8405a80c30c9e 0x1c643338c67100a 0x4141a184810c26)) (q (w 0x1cc56d864f00e6 0x1ce18c80728387 0x3a41bd8a2f0fd5 0x193c0e1807316c2) (w 0x21ec5d440738686 0x13ac40741c38ee6 0x23c4be82971186 0xb1a0e3c06f0f6e)))) (q (q (q (w 0x120430981cb87f6 0x332c5fe41d38f6e 0x1b6c0e984eb102e 0x6fc0e387db0e36) (w 0x1cc3fc81c303be 0x6fa130cb61020a 0x1ce20f1c1e3011e 0x4140f182a1914e)) (q (w 0xb5e0e08602855b 0x10f41ec83f306fd 0x8a608e80ff0452 0x184425088511ad5) (w 0xf6417e82ff0336 0x70c06c82290642 0x319c51a826f04e2 0x19c416b81bf00de))) (q (q (w 0x2d415687db0cd6 0x1cc3fc88050f42 0x9843db87eb020a 0x2abc3b24229823a) (w 0x12843ba42619976 0x98422c88491ad6 0x2122130c26d0f92 0x65454380190eea)) (q (w 0x28d413682610186 0x120463386670c26 0x6fc03780970e32 0x1c335867105ae) (w 0x20143d080b50012 0x8a43db810500e6 0x184c4894097823a 0x2a1c6a483fb0902)))))) (q (q (q (q (q (w 0x17da130c7b7020a 0x3640ef8199077a 0x166441084a110ea 0x1b0c2e788a509d2) (w 0x241c33a86791086 0x212423b881f03ba 0x78c39c826108b2 0x1cc3fc8229012e)) (q (w 0x70a04bc319020a 0x163204bc09702c6 0x244a0e1c9cf07d6 0x198c14881c307f6) (w 0x1edc38c86f118ce 0x1f043b941c38632 0x71c0eb81cf0e72 0x70c18c866b0ce2))) (q (q (w 0x72a0e1c0970eae 0x73c3b941cb8582 0x19ac33880970eae 0x71c3e0873883bf) (w 0xdec3ab8b6103ae 0xc643358671012e 0x70e0ef81c30fd6 0x2f64105885b103d)) (q (w 0x1664275873908c6 0x73c2cb81d70ee6 0x6d40e581bd16c2 0x319c33886ff0cc6) (w 0x45c3db87eb0cd6 0x3a408a80cb0192 0x25c3ab80090386 0xdec30d40c980e6)))) (q (q (q (w 0x1fe440287a10fd6 0x1edc06487db00e6 0x32e04b87570632 0x6fc3e081c11235) (w 0x32e0b180cb022e 0x34a408acb910719 0x319c3388a3504de 0x77c065806f0cd6)) (q (w 0x1e8405a83190f6e 0x1fe404b8757100a 0x47406487db00e6 0x32617e8120812f) (w 0x23c2065c5051485 0x56469241b58942 0x1cac3228c6d0d3e 0x21720acc11d0946))) (q (q (w 0x32452d41bd86d2 0x13a445284a11042 0x3b40d5862d0d7a 0x47400140c98392) (w 0x6ae08e860c8007 0x136a0e1c11d0c1d 0x47425841c7823a 0x72e08e86448393)) (q (w 0x23320e7c11d0d05 0x47434341d7823a 0x82e08e833083bf 0x1822114c11d0c09) (w 0x47458f4261823a 0xb5e08e85a8855b 0x2e1a16fc11d0659 0x4740ec4309823a))))) (q (q (q (q (w 0x7c608e81f083b3 0x1922187c11d1899 0x47429a432d823a 0xd0e08e8c6c8663) (w 0x316a1bbc11d123d 0x4740a5437b823a 0xe3608e8a348297 0x21421e3c11d1675)) (q (w 0x47433f43f3823a 0x116e08e87e6880f 0x14b2230c11d090d 0x4743954463823a) (w 0x11ae08e846a890f 0x2fa122c11d0489 0xcec47040bf823a 0x1c2c099867c823b))) (q (q (w 0x10d621a89468267 0x16420e2c1c5080d 0xe2c4244407800a 0x124602786068717) (w 0x199c220845f1209 0x53424087190d5a 0x2e8c51b834b1a0e 0x1fb424e831909d6)) (q (w 0x10141e6833b07d6 0x28fa258c395093e 0x1b9c39144db8b92 0x9cc43144db89b6) (w 0x282c26d87250ebe 0x1e4c1398c8889b7 0x3314191452d8e4a 0x2a94066873c8a6b)))) (q (q (q (w 0x1646002826d04e6 0x19ec32a85350359 0x16a63a18c670c2e 0x12ec450852d0b22) (w 0x1bc258870d09b6 0x240028c4f07a6 0x127c20287ed0632 0x2762258c395093a)) (q (w 0x341c5ee8d2b1142 0x2400281c11416 0x2b4124823c8a5b 0x2c1c02f836f00b6) (w 0x246c1ca80891812 0x16e18c852d0962 0x181c044806f09b5 0x1a5202dc31900b6))) (q (q (w 0x19346658d4702fa 0x1284037808912fa 0x28041e98395093a 0x341c19c88e90772) (w 0x14b4258805b02ea 0xe5424e849f080a 0x1cda02dc4910632 0x23aa056c78b105e)) (q (w 0x9cc10d417590ce 0x350c0ba417d8e4a 0x16c1ca800909de 0x1a44e9813e80b7) (w 0x1ca20bac4250856 0x3f43c8423d8dce 0x111c2ed88c708be 0x53419d81b70882))))))) (q (q (q (q (w 0x1400488a08493 0x13ba223c6070122 0x12c61ca87ed10ca 0x2c243138bcf0b15) (w 0x6dc183836f11be 0x49c0a684471746 0x181c048805b000a 0x109c258800911d6)) (q (w 0x127425d88c5093e 0x7443294127872a 0x2dc44be806f01fa 0x7a409383cc83a3) (w 0x181c04880890976 0x35aa093c395093a 0xcec59489e1118e 0x1bc0e883cd0e1a))) (q (q (w 0x53422386070112 0x109c25083eb0962 0xe5424f8127093a 0x286c5b841d180b6) (w 0xce41dc8d6b118e 0xf3419d834b13c2 0x181c044806f03a2 0x12c402d814d088e)) (q (w 0x127421384a107d6 0xd7a0e8c395093e 0xf342a08a370dc2 0x21541f182ad0f22) (w 0x35ac384845d08be 0x1e1c39287930cd6 0x224002812703a2 0x53422386070122)))) (q (q (q (w 0x1284258800911d6 0x922093c395093a 0xcec28086cf0d5e 0x1df43c48209079a) (w 0x231c4648c0283a3 0xcec0db85db0f76 0x7440a683cd00c2 0x13ac2c783b906d6)) (q (w 0x128409380510a7e 0x23ac24f83eb093a 0x24422384b10012 0x141ca805b0c0e) (w 0x2e5400580518922 0xaac12086d280b7 0x21742688a2707b6 0x126a030c1cd0e16))) (q (q (w 0xb435c41278816 0x7a60e6879283a3 0x2364124c359167d 0x15ac5d282ad902a) (w 0x19dc2058d32872b 0x1e4c01487e108ae 0xf8e08f831903d2 0x7f413985610e7d)) (q (w 0x34cc4ce8ae7097a 0x7f2223c40b0892 0x214c5c785611962 0x7a404183e3088e) (w 0x1a043f083190f26 0x15ac15684f9066a 0xb6a156c3950052 0x16dc5551402))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60153936233633231935701740852378591246),(1,1805962143481282566),(12,995415378846400626),(13,8892371093802672767158),(15,14161666199),(18,10201292833),(19,1139543211708235809),(20,136903090692231),(21,113811735502881),(24,6752269527285920596103),(25,12214255649),(28,128102769434758),(40,14698537099),(42,1139547611097399503),(44,113813211979915),(45,990912328437940358),(48,36574138573430589279715359),(51,1139523417747366029),(52,7859263322892843270280),(53,1117019163707261062),(54,1139547611097399374),(57,131956093378672),(74,8154429269961918849171),(75,131952066846832),(76,508966138500579360),(77,9335020892325443477618),(82,1116996623853338792),(83,71334740848004539675189385),(84,10200817688),(86,70727990267159723423039514),(91,1121515066619011186),(95,2312449737668424247267662166745110),(96,4787193425973100968204719336169612),(97,4828538781645542729975934756489436183503577106),(99,69521315270104604231188594),(100,41377089429394565182752422806423814169),(101,9335174024610190778482),(102,126456119214201),(104,8855401038961144168560),(106,9335174030106943537182),(107,1139544862318485692),(109,48384350666774),(115,65287861012938631364616327),(133,5131996854233265222068037177450550),(138,792311851645796971642045595673),(142,7342159966391041777686),(144,270246216292581401),(145,131951998795806),(146,75264155662188648540119154),(147,990912328974418034),(150,188591442939127396983614972248115820115652382928502898),(151,616559730283776518244101374091),(153,7748177509190992322582),(154,138550679355424),(156,16912924726),(157,264949393471212300300926050322),(160,55315034689386229911437448),(162,138551150149809),(165,4243201546945994940445),(166,1753174),(167,136905372827849),(168,190221619118109),(170,2332729671694228797331117286088726),(172,26125590745149408267500639998366611446776499200015),(184,8117553791811875733642),(185,544759510679432752772762730642),(186,527426234951974958342899630214),(189,119309226369078),(190,11142887349704456388622),(191,8670960626972464095346),(192,33853797224871843798065186),(193,8154168030943002083464),(196,66528037625943),(197,42041297947469305047510936610424291382),(198,9335174025161289031864),(200,708177872841365307330000511008),(201,311),(202,131951865233441),(207,1121514518407086194),(210,968389382498607239),(211,1414189112973738015),(213,1823976541990764550),(214,1288047087694594062),(215,76171181784531529139224590),(216,3948013107173992423450),(217,13208990287238169157702),(218,995345551266676767),(219,1049465171377447046),(222,8120893513),(225,1841990940500246534),(226,450409992798068765),(227,1012721393541430119660534218762),(228,307039356319764441765379637276),(229,1787984033285242952),(231,1824012830304206920),(232,61964938354003734032400519),(233,1080990366620844054),(235,1747451636638908488),(236,31133529438102815655477258),(239,1837523629186318408),(241,7637668203529170501777),(244,138549069316129),(248,34458333921648856288067618),(249,121510330515570),(250,14905419600110310195234),(251,8855234387633123737736),(252,7181041678),(257,1117024664419754118),(261,1769969634775760968),(262,282282671486287042299224645646),(263,74961555222847426265235570),(264,8892371075658583056529),(265,76170370127790087701454880),(267,7708172341677995272725498113187871),(269,11142887349698013937678),(272,100067437764751),(273,1121528263040491673),(276,1751918947952836614),(278,103916064104563),(279,5903674260600472608903),(280,136905372786861),(286,100065222246432),(287,131955220398112),(289,4575283464424284102690),(290,68457777371357753251540257803744837657),(291,128452353101016640017219596),(292,1044962121572868231),(294,21542830187),(296,75264524646608067351724184),(300,15385147570105457541151),(301,1040449725315408017),(302,8195009592078595277545054084071458),(304,1769933346462318598),(306,166033839439910),(316,175924612169745),(322,9187577558973267247304),(323,486447589735653418),(330,11289920813158069854226),(331,1080992560945954830),(332,100617462112370),(333,10670751777),(334,100617327632498),(336,16107307120),(337,127007485706326),(338,532377692914555063382530179212),(342,623997044324401687277547257970),(345,1040453024588947570),(347,7969808679346279465096),(358,7933054828629254725777),(362,972895731106373811),(363,36272091640008665385730100),(365,132506923425997),(366,9335174029561080242357),(367,19109802627393729415829663466943430688),(372,75263639076774697095299240),(373,139104395567159),(381,12765628834200420605963),(387,1035947225669755014),(388,1841990941372801030),(389,10201727009),(390,569517102945257196904988704902),(391,1824026575273435208),(403,65894464010804413272228039),(404,9335174030110903165042),(405,9187564034977091125362),(406,563012083009749024),(408,1823976542863245327),(410,9187514494833447780466),(411,66801084584032741841150098),(417,14351814606019314769930),(419,846849518089030855946956030024),(426,136905372663977),(427,716158662482206859),(429,76473745654661374050680946),(435,396364601266192399),(437,1058466323519627468),(440,73753072219680453824766066),(442,1630431714076123171),(443,30225174861921610354475014),(445,1751918948825391110),(447,2028466292051895102410033488732186),(448,103916265373852),(449,15052948530999511834634),(450,8892109854235006476424),(451,12175328519691929477130),(452,4766911016672049768654339180806282),(453,8006855315722572341363),(454,130869909569822720138559502),(459,128107534688406),(461,100954161428869262558674958),(462,995415378242396298),(463,75264524660118867374694514),(464,1245217),(467,1396146124410241031),(468,262471398731836522570574807046),(471,8670956116770867437683),(472,569518312498392242719450267763),(482,69521389070625237620080840),(483,2028377147069148342651212485705734),(484,1504245711217672206),(485,196825936879654),(487,335904),(488,113813011087375),(491,9335151499467107565724),(502,126454307012641),(503,57491443542417847953778846112267059206),(505,1837523629521952844),(508,1139547609620979900),(509,1080990366620844071),(510,76473745082632744527650841),(512,118211795902578),(514,120410819158130),(515,65289927286995357590036615),(516,117112149532786),(517,120410953375858),(519,118211661160562),(520,120410684416114),(521,136349911810081),(523,579422134970316159343226077299),(524,981901281160478835),(525,8671010167668145250461),(526,3813563557349565451057300626683036591835922438),(528,9335174026259458236530),(538,8154442781860782784658),(539,409868250168680467),(543,7717969942),(544,1540279456911474758),(545,3357577660484672544790),(546,9335115470120399896733),(550,73752592532275843088703636),(551,113648325319798655489564776),(557,123323420671525002253295648),(560,2028468768838668051405549598949409),(561,6368924221690398223423438432845830),(563,13208954253492609671238),(565,2028461336663004930983957629059078),(566,66526627758105),(567,1548320),(573,1121523314298642585),(574,1139477232420061216),(576,420),(578,33853797224860848480419874),(579,1747451637243011144),(580,1085496167889346736),(581,1558296054712647706),(582,1558296054712582170),(583,1558295504352788506),(585,121510196109427),(599,856725237389638850569405431838),(601,30238717501462),(606,216190376380416014),(608,9298154428528460398742),(609,547235391754361879383183024242),(610,132506654941233),(611,986407080079573106),(613,68727262109756),(614,12618090910408098897945),(615,986406526565662867),(617,124829228345221518832894039),(618,981902925864427635),(619,62476170258213150600719049683936575522),(620,1139547061341700301),(622,43432857034774),(623,119856968712225),(627,8892389110400473972876),(628,193520221224992),(629,15772475506),(631,1884275),(632,1917043),(637,196819494297673),(638,6980165670),(639,91283050001858954801897520),(643,75264229494199290384801945),(648,37783396492987540009615392),(652,13282160193960348811304),(659,127008090284239),(660,132504641413265),(661,78621994049584),(663,11585951457400028848177),(666,11807276320652005695502),(673,139104396075040),(675,563012631691255822),(677,136350046027809),(678,48362899542837422411882630),(679,277331515939561726010775109666),(680,7583793184),(688,1121528812594897041),(689,9335151492319476555933),(690,9335151511563212128460),(691,65289927079803932852248712),(695,9187577554024525390034),(696,66528037503008),(697,9187564045973415370897),(704,9335174030107010637969),(705,1666451723256750181),(706,37783175023954668493725710),(711,16443400306),(713,1139547609016713330),(714,14161436786),(715,134154512908402),(722,50583642456090),(724,26390426804238),(725,13724936101522781667380),(726,15905824860),(727,139104933027954),(728,136905641074802),(729,9187564043223428407410),(730,139104664330354),(731,139104664068210),(735,9335137989766931775669),(736,9150688560678224183411),(737,76171514199764863649734771),(738,1121528813870309583),(744,986406530055766216),(746,1121523315372531878),(747,544999333566054432),(756,8892109854235006476430),(760,8486470658337264525426),(762,9335174030111171895410),(767,8855256894081488797728),(768,1139544861982818365),(773,14315123789751604543522),(776,15089887040847405711394),(777,3449143),(778,17594266599438),(779,3514655),(780,3547451),(782,3186959),(784,1139527816330846322),(785,1085497268340605066),(789,9187564043225642893426),(790,3383583),(792,8486470661086043594866),(794,1121530462063755417),(795,17594266632214),(796,14499591230488700059682),(797,132505983983792),(798,14794739135668052885538),(799,3187015),(800,50180425894264476946820392258879422498),(801,120960977133715),(803,1117024663345430617),(805,3318091),(808,129204025663563),(810,3547439),(811,282280554095039643588122443794),(813,491568),(814,616564265231168424275238764566),(815,113812742324363),(816,113260167282720),(817,3547447),(818,3383611),(819,3416379),(820,1441290985154633760),(821,413),(822,508966138500431886),(823,10551929453568162258970),(827,43432857034778),(829,3547457),(830,3691397142),(832,9187446939189165613191),(834,129752775090291),(836,21475098653),(838,8117481710027910766625),(839,262473514573395310948597170186),(841,132505983885488),(843,3481935),(844,3514703),(845,1139528917520367730),(849,481935743771099215),(850,9335169526511208865992),(852,896368328807712180498529353738),(853,1139544861982810317),(855,3514711),(857,131951999451169),(858,414379548256632864),(859,3514715),(861,9335169526511544615112),(864,55616380669045303061651592),(865,3514721),(866,4026941466),(868,63779392602162),(869,3449191),(870,1630362445917413455),(872,3984978655114472849422),(873,277330306866150144393750085666),(875,3383659),(876,2973999),(877,3481963),(878,68727597850712),(881,118210990121095),(882,9298140911123313197087),(883,262161),(884,131951059927119),(885,139104597278781),(886,1414199008578387999),(887,69823546729544850863652978),(888,3416435),(889,3449203),(892,119305401213043),(894,113812943659143),(897,136905372786720),(898,8523364149785433104498),(901,8121122904),(905,1558295503815581722),(906,3039553),(907,563013732679901276),(908,416),(909,424),(910,1053963273782313099),(911,238047958810646),(912,65289853522512868277403784),(915,23092294590490),(919,196825936879671),(925,470967413034733159802024464445375066095622),(928,9298140911120226181146),(929,428),(930,563012083009683516),(932,1441290429827252254),(934,563016481593057367),(938,1116979579207753758),(940,381),(948,9335137998565105172637),(949,4462655047742924050855373231497355),(951,6937391256114866212516770131591240),(954,544759209075239204665674637457),(959,972895731307430002),(961,1080990368232030240),(967,8117283551094550700171),(972,7181254698),(977,14905419605058112520226),(980,1751943688038268943),(982,1024031),(988,1024113),(991,74962256185607575356833823),(992,5866771763054372855950),(993,14228717645),(994,1612415116274950179),(995,1040449724912812182),(996,131951865233440),(998,131951999811696),(999,391843406298734618),(1000,175933739737120),(1006,76472712258655138790621324),(1009,8043744286519219970071),(1010,1139547609688113266),(1012,8389533728),(1014,986406529451376754),(1015,990912328840241299),(1016,1135043459901522009),(1021,7181058074),(1027,72543444887774695153459226),(1032,9298240003512141242456),(1038,9298280537014675341427),(1041,50029926801422),(1042,9187564045424532250829),(1044,986407080079966322),(1045,136355549659256),(1046,1062978718233100426),(1049,626470506182407361891413753970),(1050,569518312461471699435135221875),(1051,126454307012669),(1053,1288079523354763286),(1054,10552654622726823018518),(1055,29058531360),(1056,797170122212245518),(1057,3449209),(1058,3088705),(1059,270242368740130842),(1060,119311441690777),(1061,1139547610761887858),(1062,827016490278240978391219650574),(1063,8389017642),(1065,1121511768218574962),(1067,1139514621117661341),(1068,3481959),(1070,8121024600),(1071,175930249314321),(1072,1139531115805270173),(1074,127008023109834),(1076,129206509478030),(1077,3547423),(1078,118211392708743),(1079,1360143716006101034),(1080,9335169523761758765171),(1081,21475762208),(1082,1080983767806247005),(1083,7785570386),(1084,481935190055444497),(1086,13892698183),(1087,113812742332561),(1088,968386083359498375),(1089,7563957791726800871560),(1090,9335169526510470668403),(1091,76170444013849974603464852),(1092,409875950105526301),(1093,166033436835854),(1094,21475860528),(1095,1771076599854733148174),(1096,1360149216785522730),(1098,131955221053470),(1099,139104396075240),(1100,1067473522573025395),(1101,1121523864993980569),(1102,9187564043225643262066),(1103,393241),(1104,7637663695530825400353),(1105,97312953794589),(1108,10552519480644684996622),(1109,3383643),(1110,24295350379),(1111,563016481593065532),(1112,9335174030111171772494),(1113,3221569574),(1114,10604380190),(1115,3481903),(1116,76171514199764863985320051),(1117,131956832059494),(1118,563016481593032736),(1119,563013179031158806),(1120,1855551773738754108),(1121,56628540211214),(1122,139103053766856),(1123,1117010367546597430),(1125,3416445),(1127,968391028141899890),(1128,7181140018),(1129,986407080079843475),(1130,139104396050637),(1131,3416411),(1132,9298280537558256320614),(1133,127008023109774),(1134,118211393167502),(1135,1139547610493419634),(1137,4026875930),(1138,139104395829424),(1139,990912328639283339),(1140,16912711741),(1141,8080637785666051260531),(1142,1135026963468754974),(1143,542279700448223087761007190156),(1144,414381199335882783),(1145,118211795427475),(1146,16174620839),(1147,6107537434),(1148,7718191159),(1149,42041298039091981039655947453574930446),(1150,66496713050082214595928203),(1151,129206173802669),(1152,127007485706375),(1153,16174678121),(1155,21475098641),(1156,120410080493651),(1157,1288079526508888095),(1158,118211392684167),(1159,106394622792125097779626016),(1160,127007485845639),(1161,170432020275238),(1162,56628540162062),(1163,7969898772231695442056),(1164,66528037625944),(1165,16107307040),(1166,977399330801049742),(1168,927828395126538267),(1171,9298275992726473170974),(1172,16175169585),(1173,166033436753934),(1175,1080950782457413659),(1177,170431214968882),(1178,21475762236),(1179,68725583904799),(1180,63225945579546),(1183,196819494158391),(1184,129206509101195),(1185,129207314800782),(1186,626470506330044367624853905523),(1188,16107815056),(1189,8486470663288824971398),(1190,1139531660124684320),(1191,1139544862318485724),(1192,139104597278893),(1193,19260506141),(1194,138553096110173),(1196,1139531116342493384),(1197,74961333870937287085711431),(1198,8523377665534265466995),(1199,139102986403957),(1200,486447588594647066),(1201,139104060407989),(1202,3416427),(1203,131956026753114),(1204,127007486189710),(1205,139102985756733),(1206,10552519508132475691030),(1207,132506990731465),(1208,136905372786737),(1209,1117012564556595289),(1210,9335137998015349260457),(1211,579422437386274564424498511987),(1212,172630506700850),(1213,1058466323049865370),(1214,16107307057),(1216,990912328102027403),(1217,9335174018015335997554),(1219,118211594494102),(1221,1117025214578606280),(1222,8117553798412569755763),(1224,1504245711217672223),(1225,16174129201),(1226,120410617782426),(1227,121510196510920),(1228,972895729294139506),(1229,1058472916629209118),(1231,132506990739505),(1232,1139543212648243404),(1233,8117553800061971415155),(1235,129207314800838),(1236,136905573990569),(1238,9335169526510537777267),(1239,16174096433),(1240,50029926801430),(1241,1288072926284996630),(1242,972895731106177177),(1243,68725584314442),(1244,8560329700476840386743),(1246,8634067138824910782578),(1250,136905372786864),(1251,1855615545748684832),(1252,262173),(1253,12416606354),(1255,1040449725517127830),(1256,50033617788953),(1258,56825306493165181198278796),(1259,8080646800015688802418),(1263,119857237147681),(1265,68725584363552),(1266,55616491349509745386070151),(1268,9187460451637516640371),(1270,9187523502580377649304),(1271,118761685926023),(1272,226507784323104),(1273,13893189767),(1274,990912325082046578),(1275,1035945575932575944),(1276,8634116677871190270156),(1278,1121530463808970968),(1279,9298280537015010918515),(1281,1058472370632253645),(1282,986407080079450226),(1283,75263639121825537983979703),(1284,463919145969901590),(1285,10604478497),(1286,53199119348145500932128904),(1287,1121530461929537689),(1290,1396163716932059167),(1291,73752592536779443454320793),(1292,623997044287575774020696080499),(1293,136905372827879),(1294,1053962173465329862),(1295,1135039612953886923),(1296,12618090910408166268998),(1297,13892698187),(1298,1139547610761625714),(1299,393248),(1300,9187564043219535364128),(1301,972895730905047175),(1304,1085497260689260576),(1305,7637672709877644050571),(1307,9298280541963685781725),(1308,9335137995815588044944),(1309,1040449725516931207),(1310,24294293611),(1311,1288047087694618638),(1312,132506587553926),(1313,1139547610493157490),(1314,1121528814138458288),(1315,66496823744058005826723980),(1316,136349106503713),(1317,9335174027361318928498),(1318,986406526230118514),(1319,128105521250476),(1321,76473745650166570851860680),(1322,15238001517205815525418),(1323,9335174027361318961352),(1324,1630442169705398379),(1325,1139547609687883890),(1326,118211594018951),(1327,56630150881291),(1328,139103053611165),(1332,50033685037085),(1335,21475328025),(1336,596747853951963501626255376520),(1337,990912328974811250),(1338,968386083359547545),(1339,1044962120432017577),(1340,1044962121573015718),(1341,11438062316066542846002),(1342,1058466873409265803),(1343,1058466873409249419),(1346,517964540790104090),(1347,972895727683526770),(1348,12765664862997775466522),(1349,8892371093253520957623),(1350,1062978718233239690),(1351,8670956121169920614514),(1352,720655664502865952),(1353,9335174026808475754610),(1354,9335137998014275797193),(1355,1139543212648243401),(1356,1139547609688113333),(1357,63475173277808086433841299),(1358,9335174009766783688818),(1360,9298280537012527595635),(1361,1053956122929676426),(1363,1135039612953878729),(1364,118761684885527),(1365,120960977158219),(1366,981904029939548275),(1368,1103501769634365555),(1370,121510733349021),(1371,1040450275608092807),(1372,1139547611097555175),(1373,14563377184),(1374,1139544862318362829),(1375,1121523315238314134),(1376,132506923630797),(1377,1121528814004502732),(1378,136903762043084),(1379,1040450275608289415),(1380,136903761952921),(1381,1139547609687761010),(1382,9335174016363585175666),(1383,1139539913106604205),(1384,21475860512),(1386,175930249445408),(1387,828762947891413043),(1388,1139547610493149365),(1389,131952066560054),(1390,1139531664151781490),(1391,986362543550120025),(1393,1139543211641249949),(1394,1139539913106366621),(1396,1121523315305275561),(1397,136904768463029),(1398,65288746528717261354746001),(1399,139104396075113),(1400,510079659085119510680716787846),(1401,76171514199764863985188979),(1402,1085466478122434705),(1403,130306826453197),(1404,8523382168580378509426),(1405,53199119357155448965939336),(1406,1117025214175707245),(1407,129206509478086),(1408,1085497818096500936),(1409,1035947225669820618),(1410,1932087675817869326),(1412,534854175943384603354314457224),(1413,113260301500449),(1414,986399382491603098),(1415,8080367507011749019670),(1416,127007486197961),(1417,1058472920723677391),(1418,14020088512500852293692),(1419,75264635318065312367788238),(1422,121510599155912),(1424,856730678146176996341057290266),(1425,986406525491798130),(1426,118761685377159),(1428,9298280541963685626060),(1430,75264635367604908268863694),(1431,15053101674829869383732),(1433,10551947485560401297439),(1434,1558296054712647711),(1435,103916064104594),(1436,139104396075184),(1438,1121528813870022824),(1440,1044962121035997319),(1441,1139540460714762354),(1442,75264155639668449299849369),(1443,1040449725315375251),(1444,1121523315305160857),(1445,1121530463137489065),(1446,113812943519879),(1449,16107610289),(1450,7248633898),(1451,1117012560395837527),(1452,9335137988668561154249),(1453,208915598835820),(1454,1139547609419415733),(1457,1139539912234213546),(1458,1085495068377948360),(1459,63229099696154),(1460,1117024664621359281),(1461,126458535731342),(1462,945853786403782744),(1463,14831779872),(1466,87421711769734),(1468,100065222451254),(1470,1139544861982433437),(1471,9150404803113427607606),(1472,170427993702441),(1473,932325396946477194),(1474,131955221250102),(1476,175930249486368),(1477,1747451634491203618),(1479,138552290705532),(1480,21475270688),(1481,1819509228529131554),(1482,120960977551507),(1483,1139544860908757149),(1484,113809856544902),(1485,139102986313901),(1487,113259361976353),(1488,12215091254),(1491,118208171532426),(1493,8389492828),(1494,1139531116342476954),(1495,113809252556943),(1496,118209782145162),(1497,1085466478122467473),(1498,132503232192657),(1499,203417436708919),(1500,130306021105806),(1501,65289410557456870878118033),(1502,1121528813870096557),(1503,8117553796209922244754),(1505,1450016),(1506,12765628834200420999199),(1507,21475090461),(1508,981896329801457810),(1510,121509928083654),(1512,9335110967620351402099),(1513,1080983764852793371),(1515,8634058125027981770890),(1517,136905372278929),(1518,10604380193),(1521,63225609928730),(1526,119311374590104),(1528,968391032034115718),(1529,126457662546022),(1530,517963990832963606),(1532,65590129361329886120231052),(1533,29058629664),(1534,1630361895087759402),(1535,129207314800775),(1536,409857804808216601),(1537,1585333595462623264),(1538,128103306305670),(1540,129206508986507),(1543,139104396075177),(1544,100615582834826),(1545,132506654736553),(1546,1040418382992457758),(1547,170432020275222),(1548,136901614297260),(1549,128652524994593),(1550,131951999180833),(1551,119857236664347),(1552,9335137998015349202993),(1554,75263639076759851607670918),(1556,128655074705451),(1558,1630433370859986986),(1559,138554572242993),(1560,1117019163639873575),(1562,282282671486287056044596396063),(1563,175929444237344),(1564,562999987039109151),(1565,1396163716931960851),(1566,5111707026057354508643886771110033),(1567,11142887389289425272846),(1569,1139531116678127770),(1570,8855211862487154671756),(1571,1067448230181216398),(1576,119857371365409),(1577,129207314800655),(1578,127007485730951),(1580,1058466873409659027),(1582,7563885732482690171016),(1583,1121530463808970936),(1585,136905372786797),(1586,132506654941360),(1587,432),(1588,321),(1589,4026925088),(1591,9335038905074752634913),(1594,1139543212648267893),(1595,9335137985368885264541),(1596,66498926925102680015872140),(1598,29),(1599,491552),(1600,29059162144),(1601,128653464518689),(1602,1024032),(1604,8389001248),(1605,139104060121269),(1606,127008023109647),(1609,1139531116342124698),(1610,1139531664017686696),(1611,925728),(1612,113652751979878864227467316),(1613,981897979068268571),(1614,75264229273503114548084790),(1616,981871590588432527),(1617,1612345297286586423),(1619,138552290541681),(1620,8117414156033902870561),(1623,1139547609419391129),(1624,1121528814138663081),(1626,136355548954703),(1627,1135026962529230864),(1630,64987289796530653948436616),(1631,1135026966689980494),(1632,1080977170870697999),(1633,206716307021912),(1635,1927573628011102223),(1636,1121528813870317752),(1637,131957099724843),(1638,64987511238522682488291475),(1639,626469296297154363205044256908),(1641,48362825760364177378099336),(1643,7637672708777528352904),(1645,614091105273031192835504939157),(1648,66498483964537087903039633),(1649,66196547657538609962229900),(1650,55617266144289887205113992),(1652,120407060603014),(1654,136355146301483),(1657,132506654679185),(1658,12618036865563303231567),(1659,48362678168397189192204428),(1660,10470162465),(1662,206716307046487),(1663,8154420235271450837128),(1665,78621994049578),(1666,8855491110951476633678),(1669,1121530463137374361),(1670,75263491412736369298186390),(1671,113260167282721),(1672,1666395090153300023),(1673,8486322015906839584791),(1674,1135035763588415581),(1677,126454441230369),(1680,7416311777693990502540),(1681,86447494243330724112629774),(1685,10604445729),(1686,1117005967486820430),(1688,203417369329699),(1689,1135026961186545691),(1690,1139547609419407541),(1691,1135043455740772441),(1692,1024048),(1694,981897978128842767),(1695,940910601039015841510602686524),(1698,8892371093803612315830),(1701,113260167282749),(1702,7181139994),(1703,8707854107418469433483),(1704,9150553451042148909206),(1705,109416420733248415315361820),(1707,981884777949028379),(1709,9335169515515353694236),(1711,11289920817006494769170),(1712,9335169526511208923336),(1713,1360145918250639408),(1714,128653061865505),(1715,127555161161777),(1717,6174736416),(1720,12765664862997775466527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbda1b3c3670c29 0x2a17ac2f5008a 0x4fc0a180d9005a 0x1e41f4439583ca) (w 0x82c114869d00e2 0x82e25184a5090e 0x2ffc1f1c39300b5 0x6e1a5801a888f)) (q (w 0xce2224c1050f81 0x124608280d914e2 0x1d0a252c3d907e5 0x23b2258c341160a) (w 0x16fa268c4a10bfa 0x1f6a26dc31114c2 0x14061368275138a 0xfba236c47d08d9))) (q (q (w 0x259a1f7c1ad00fe 0x5641f7439b8736 0x121a0acc637035a 0xf740ac43ef8452) (w 0x1adc30b83d907b6 0xb415b41598e86 0x13dc30542b78222 0x8d411b85890452)) (q (w 0xdda296c1ed0522 0xbdc4718235046e 0x7d22c5cc670c32 0x4444f245918662) (w 0x2c2439084528b7f 0x180e1c88b0c8b93 0x10620bfcab502fd 0x77439f460580d2)))) (q (q (q (w 0x182623b8b248c0f 0x1836138831d0b15 0x14242bb8555187d 0x183442e850b1292) (w 0x8c010806f001a 0x1bfc6618c670caa 0x183e52480330cd6 0x1bc13382f10cb5)) (q (w 0x2172178cc670caa 0x9b44be861b9206 0x2c9422c860f05e2 0x182418c88811492) (w 0xbc604580230126 0x182622a8aad08ad 0x181c53089ad1291 0x11dc4248a490dba))) (q (q (w 0x7430289ef08b2 0x243437180070c12 0xbc40df8cf902ce 0xa7a302c1c10236) (w 0x2922307c9cb19ca 0x116423b85990e16 0x1692313c9ef0b2e 0x1d669e8075196e)) (q (w 0xf244a4837909cd 0x163c2fd84ed00ea 0xc9c09e8185030e 0x1a64307862707d6) (w 0xcec1ac801d0e86 0x33e40a380070382 0x233c19c8019173e 0x9b461f41858dc6))))) (q (q (q (q (w 0x262c2bf80750aaa 0x195419c89491ac2 0x2e7c42e850b18ce 0x8e445940759492) (w 0x142460d81ff0c1a 0x2174285807509d6 0x115c1f58033001a 0x292433586ff1986)) (q (w 0xc9e0ee873480eb 0x115422c847700e9 0x59c30288cf030a 0x6fc0a3831919f2) (w 0x46c178890d0dc6 0x334c2e440758382 0xb40df800701ce 0x70408d82f100ea))) (q (q (w 0x70462e83ec81cf 0xc3128102830b 0x24cc16380b909cf 0x7b402082090876) (w 0x198c32a88c310de 0x340c2803318ce 0x21240e080b104da 0xc6409481a301ce)) (q (w 0x39e1788075005a 0x1457c8c5d02ed 0x1d401681bf000e 0xbc40738ab71092) (w 0x23a203ac11b0382 0x24e436482fd12be 0x182424981670522 0xd6422b83eb00ea)))) (q (q (q (w 0x6fc019814701ce 0x1c0e082f10632 0x212203ac3a10236 0x29cc6958bdd03a2) (w 0x2c8c50280750382 0x2ad423a8d2a81cf 0x1d45058a0501ce 0x282c3718ab481cf)) (q (w 0x13ba0c2c0751a56 0x39c01180210a12 0x282c42480650156 0x2f74695802d0382) (w 0x15d45b440e780ea 0x297424a83bf01ce 0x2ac0598477030a 0x704505884900ca))) (q (q (w 0x1d45ee8d2b005a 0x7f413f8c1c81cf 0x23bc0ce80e1049e 0x2cc0468b0b01ce) (w 0x70442480650156 0x2f740168a0b030a 0x7f2073c0751a56 0x2cc0ce8225049e)) (q (w 0x7f41a88916830b 0x74603280630672 0x744178cb250155 0xadc09e814301c6) (w 0x2f74088802d01ce 0x1d40e08d2b1416 0x70401682f081cf 0x1d4695807517ba)))))) (q (q (q (q (q (w 0xd4603a8d2a85e3 0x50c09e80e303a1 0x4445ee802d056e 0x1d40e082f106a2) (w 0x68209ec0751416 0x3840a085bf014a 0x4441c2827f03fa 0x70401680b308ee)) (q (w 0x2f74505884900ca 0xb62052c075027a 0x140bc81850b2a 0x2cc5a98021000e) (w 0x282c03281c10156 0x7e4641402197ba 0xcc2958d1b09d6 0x135419b80a50042))) (q (q (w 0x444073800714ba 0x234059826d00de 0x1940e0802d0156 0x4f45ee8a0b1092) (w 0x8603a8d2b00ea 0x1d620681690931 0x8403a89810015 0x147453c40759416)) (q (w 0x9b411088c31a36 0x70405580b300de 0x282c010800b00be 0xb045ee8d2b006e) (w 0x80a052cb0b183a 0x7f41a782e3070a 0x50457684550286 0x70405280330226)))) (q (q (q (w 0x2ad401b84b91092 0x1d40288bdd1a56 0x29650580210016 0x36455a88491775) (w 0x1d425c80a50212 0x1d65ee8a0b1a56 0x10340b48c6f03d1 0x348419c40a59416)) (q (w 0x14c1c880e301cf 0x2c25d805f0d1a 0x840e080a503d2 0x1d45ee8a0b1a56) (w 0x6740708144814b 0x39a088c05f11fa 0x17c029839119c6 0x2f745058d2b0382))) (q (q (w 0x2ad401b8cbc81cf 0xabc443413d8972 0x1034666813d0336 0x704073800b01b2) (w 0x2f745058d2b0042 0x1d40528ce90bca 0x133a03ac0211416 0x8400540a5822e)) (q (w 0x13ba073c075014a 0x2c3425c8a75069e 0x29340df8053093a 0x10fa09ec1c1021a) (w 0xc2c0bcc35701d2 0x1bbc1b980aa830b 0x12d425c8ab509da 0xcc0c28127151e))))) (q (q (q (q (w 0xc2c18c808700be 0x1d40e080e7027a 0x33e4086854c81cf 0x29401080e70742) (w 0x2a073c0750382 0x1d405280e702de 0x228c3b840758042 0xe6c1be84e50afe)) (q (w 0x1dda073c9df0792 0x40c01981d50266 0x20403d80030c4a 0x13ac1ba850301ce) (w 0xcec4ef80cf016a 0x1c6c36d87430d32 0xf5c2cc85888207 0xa4449c82fd11d2))) (q (q (w 0x252c24086f30206 0x1d4010843b1a1e 0x23cc01981470252 0x40e06784570742) (w 0x40c12d886909d9 0x26d419c845908ee 0x6ec18c898711e6 0xe840868cf90346)) (q (w 0x40e03a8177019e 0x13ac19d850301cd 0x103c318845908ae 0x1db406140e7950e) (w 0x186433181d50ec2 0x1d0c633869901ce 0x343c037800b016a 0xc640f181bf0066)))) (q (q (q (w 0x1d401081c10206 0x39e1d0810d19f2 0x81c29683f70b19 0x1bcc17f89130402) (w 0x2f8c63384810cc6 0x40e0a382911272 0x1c2435b85ef1641 0x19ac3a188e912aa)) (q (w 0x311c62285550aba 0xdc19c83bf0a82 0x233c26183d30156 0xcc03a89df0206) (w 0x12c02b81470632 0x33e40738087037e 0x12e0e083a1021a 0x137a073c4590a4d))) (q (q (w 0x114c2388103804a 0x2e9c03a802117e2 0x4f608681028267 0x12c03a813306ae) (w 0x4f603a813c8267 0x841ab87c10015 0x164166416f811e 0xea0b7c16f174e)) (q (w 0xee05580af044e 0x40a0bbc1650ed5 0x58c523410380ea 0x840e0800b030b) (w 0x30a0ddc06506ae 0x200c63386630c32 0x2a3414888d10f3e 0x58c06c89d505fa))))))) (q (q (q (q (q (q (w 0x641dc800b016a 0x8408181bb073a 0x4f41ab83190066 0x19403a813302de) (w 0x23e420741038096 0xcc19c898707d6 0x261c19c416f8632 0x840b7800a8377)) (q (w 0x12c099813d06ae 0x59451941038206 0xd4c1c5840e8267 0x230c19389cf0a4e) (w 0xe4248413d8616 0x9b44be857f0d26 0x6fc479806f027a 0xc64019800b02c6))) (q (q (w 0x43401081c10266 0x58c57840398616 0x8400580210382 0x292209ec30b021a) (w 0x252450d89b50df2 0x181c26083b9066e 0x20d4304834f14c2 0xe400c813d0012)) (q (w 0xe6185810d0042 0xc5c2ae897d0cb5 0x67415d82fd04ae 0x4340df80490332) (w 0x59403a80390616 0x12c0e08103027a 0x6fc0248053077e 0x1d401c830b021a)))) (q (q (q (w 0x704081813d02ca 0x9b46b3416f8096 0xe5c1a783271186 0x38c0b7833914ea) (w 0xcc03780490332 0x4f40b28319037e 0xe4185810d0382 0x12603a804b0206)) (q (w 0x114c1a481750671 0x43401081c114ea 0x15f44be413d9092 0x14ac1e9416f84da) (w 0xef4432832702de 0x4f40058185076e 0x12409983190066 0x40c185810d0072))) (q (q (w 0x1d401081c10096 0x12618288ae8073 0x215a025c7b9104d 0x100422841038626) (w 0x4f62d885968267 0xe401080cd0635 0x5d6207845282df 0x5be01c816f0a95)) (q (w 0x2c2a0cec59b16b5 0x9b429541d187ba 0x17c09580b30156 0x1acc2cc871683c7) (w 0x29842f481e9050a 0x320c01a803703fa 0x7040448c0919ae 0x12845ee8a0b1a56))))) (q (q (q (q (w 0x2c08481748113 0x8400c80b70112 0x7f20bacd2b08ee 0x4fc2b081f985ca) (w 0x11dc08480d911e6 0x16f41728634844f 0x302404480591652 0x28645ed82270016)) (q (w 0x282c01089e914c2 0x704695847717ba 0x10fc019408982ea 0x89e41a80e90226) (w 0xf141998037197a 0x282c01081750112 0x704695847717ba 0x5d601082268113))) (q (q (w 0x23cc4a58bbb0761 0x840ba810901b2 0x34ac23b8bdd1416 0xce40678ce082eb) (w 0x42406c88f308a6 0x2ac419d81b2844f 0x5120d9c45308aa 0x18d40b982bd0206)) (q (w 0x1b2c0d981310256 0x335c05780350902 0x89c00588a100be 0x282c010817513d2) (w 0x34ac23b8d1b17ba 0xe40b781c10112 0x29c19c413180ea 0x6845e4825301c6)))) (q (q (q (w 0xdc0a2811103fa 0x17c66b80af006a 0x34ac0e0800b1142 0x89a053cbdd1416) (w 0x2ba0bac1090be2 0x5cc47e81451942 0x78c01941b380be 0x4420f1c1c10226)) (q (w 0x96e05980ab1942 0x78c22a835d06de 0x2c053805f0366 0x4c43f280b702ea) (w 0x282c03a80210112 0x34ac23b8d1b17ba 0x2260b780390382 0x320a053c05f04b5))) (q (q (w 0x7f412586a30a7e 0xfac0678197056a 0x159c229813f006a 0x314406c81090382) (w 0x33e01c8b0b00ea 0x33c23b80490a95 0xee41d988650032 0x298419c81e900ca)) (q (w 0x224479803900ea 0x11d45dd40cf8942 0x1c644b285328263 0xe8c1be83bf0a82) (w 0x314400484eb1906 0x333c0f4416f9616 0x1c64465819d013a 0x840e0854104ae)))))) (q (q (q (q (q (w 0x1d0c35b8712813b 0x78e49c803282eb 0x2741df837902e9 0x2d1c628854b02de) (w 0x6640d08477028e 0xce40678065044e 0xe403a81c10262 0x22447981090012)) (q (w 0x282c01c8bdd01b2 0x141c0f1409d8072 0x22bc2a540cf93fe 0x1284628815b019e) (w 0x257453081e9060a 0x22403a85270032 0x2252067c0391416 0x33c457854b15e6))) (q (q (w 0x29840f484a1060a 0x1d4293801912ba 0x33e01c8a0b0112 0x1062098c2e31689) (w 0x3a40d0845301c6 0x70449c843f05fa 0x7ac00a84e682df 0xb0c60b815b02ba)) (q (w 0x10ec019829102de 0x2c02f803d0252 0x2f745058021013a 0x31446338663019e) (w 0x6ca0aec03900ea 0x4fc0b982b50206 0x2bb4229841901c6 0x282c03a81c10226)))) (q (q (q (w 0xe404e800b17ba 0x5760ae80cf0042 0x2582099c44d0265 0xce41df816f8a82) (w 0xaf415a813f0266 0x93c64181fd06fa 0x2bc2758035006e 0x51c65082fd0156)) (q (w 0x7040cc868d02e6 0x149c585807518a2 0x274005805f0112 0xe45ee8a0b0042) (w 0xa5a099c15d019e 0x40c275827f07ba 0x2ac053826d00de 0x1d40e0812b0166))) (q (q (w 0x17c04485271616 0x2f74010809d0016 0x282c099815d019e 0x8940a140a78072) (w 0x2ba059c0350166 0x7f40a282571a9e 0xd3c19c80b30206 0x2240e080a708aa)) (q (w 0x8404e800b00be 0x38c07080cf17ba 0x29e01c8a0b0266 0x7f419c82530181) (w 0x2ac0578035006e 0x38c0538ca91942 0x17c067813301c2 0x7045058bdd0016))))) (q (q (q (q (w 0x27401c80750042 0x6846508bf8814f 0x2f7450581c11952 0x7a402480188167) (w 0x128458e8a6110ca 0x1d423a80890166 0x2c02f84770a96 0x2f745058021013a)) (q (w 0x7a2024c039014e 0x282c2508a61162a 0x15643668c828167 0xefc3ba81110a82) (w 0x1c644b288cb0166 0x2f74505805f0382 0x150413686d08167 0x13ac1df87751906))) (q (q (w 0x328458580b30032 0x22403788a100a6 0x11d419c807518a2 0x17c23b854b08e2) (w 0x282c010809d0016 0xbf401c80a717ba 0xdf40b740538092 0x1a346418147077e)) (q (w 0x314400c84eb11fa 0x2c2c5ee8a0b00be 0x15043ac819c8183 0x17c34683be819f) (w 0x2ca088cbdd1416 0x33c0888b1d031e 0x4dc08181e90182 0x236c0558b0b006a)))) (q (q (q (w 0x17c02482fd00a6 0x314400583390a96 0x11d423b8a0b17ba 0x70404e80a708e2) (w 0x22401c80750042 0x452010c0391a56 0x115201ac66b0ce2 0x7401680e50862)) (q (w 0x9b417e8afb0342 0x78401083250642 0x31a4031811b0116 0x1ea4305403983fa) (w 0x9c43f0880b122a 0x289c182830105da 0xa3c14581ef18fe 0xe40178a908093))) (q (q (w 0xb0c00c804915ba 0x6fc0b380211226 0x82404581e10236 0x2c045890d0326) (w 0x14fc4d08406805f 0xd42a988e50e8e 0x8cc11a8c2904da 0x15444718c6b0f6e)) (q (w 0x32143de87b10f2a 0x62a01cc0210f56 0xd43a3802d0216 0x32143de80390602) (w 0x1ebc3d587950f62 0x243418c8021005e 0x46c0df8167028e 0xbe005808b03c2)))))))) (q (q (q (q (q (q (q (w 0x32fc17e8833047d 0xe6010837d1a9a 0x17a4024ccf303f9 0x34541ee8add102e) (w 0x122c24780390fb2 0x2adc3a186b7028e 0x6fc0b3890d0032 0xfac200808b03c2)) (q (w 0xe608d835908ae 0xbf418288330ffd 0xe43fb8d4d12ce 0xd6430484570802) (w 0x59c0a3890d156e 0x22c0f0811b037e 0x205400c896a8073 0x2d9c11c82871a9a))) (q (q (w 0x1f5c3fa880d190a 0x51c0b380210072 0x22c48681e1037e 0x154c3c140538236) (w 0x8642c582fd0bfa 0x6456e8ae503fa 0x2054277800d0042 0x1d60108801190a)) (q (w 0x1d41ac860909d5 0x59c017831900a6 0x24340f081bf028e 0x14e005811b0116) (w 0x2adc01c817b09d5 0xbc18c80530f66 0x1564425402f8016 0x1941dc81988073)))) (q (q (q (w 0x15f42bf83970672 0x23c277863080a7 0x298203ac1170f82 0x7fc0cd8c3d0f8e) (w 0x9d42a8826905fa 0x8404b8c670caa 0x1bc0b181e1014a 0x31420181170f82)) (q (w 0x28c23781968113 0x100c062808900a6 0x1f040b181e10042 0x2260178075022e) (w 0x1945da82af032d 0x2eca029c1bb00a6 0x37c6a889c50ac2 0x15fa045c0d901ba))) (q (q (w 0x66411680a306e2 0x14c216842f0336 0xc640f0808b01a6 0x45c22981630f82) (w 0x14c64b809680a7 0xbc01080750112 0xee152803a805f 0x30142f1822b13d9)) (q (w 0x11b409c40538156 0x843a387bb16fe 0xbc1ab8319021a 0x1d40bc802e80eb) (w 0x1e3c215817680eb 0x102c21a408983c2 0x7c044842700ea 0xbc1ab810d0012))))) (q (q (q (q (w 0x21c00281e10076 0xbc1ab810d00be 0x784225803a8013 0x43402f8087000a) (w 0x14c004403b86ae 0x21c002831903c2 0xec1ab810d00be 0xfc0ec4009805e)) (q (w 0x19ac33888b30a6a 0x115a017cc670caa 0x105201dc455123a 0x14e01081c100d2) (w 0x1ed4401879f06fd 0x53418c87d90fee 0x1182034c0211906 0x1a422e84e30e76))) (q (q (w 0x1e7c3ec87430d6e 0x53418c87b51006 0x1a63fb8c830042 0x51c00680051546) (w 0x1dc40e0822f02ce 0x35946418c1b03aa 0xc7c137837680eb 0xb1c1778201040e)) (q (w 0x198c33586710cfa 0x81c034408998ce 0x1ed46338663058e 0xb12034cc830632) (w 0x224034408b851e 0xf418c87b51006 0x7543b8835701d2 0x22a034cc831836)))) (q (q (q (w 0x2752044cc670cc6 0x22e59b829f0562 0x16642f985ed1035 0x165a04ec2fd0942) (w 0x23f44ea809d087e 0x7c38c88cb19ee 0x3a404387b500d2 0x59402f808b06ae)) (q (w 0x70418c80750016 0x306c0ea87711906 0x348455a401f9aca 0x21c67b88fc80d3) (w 0x2c0b2805f06ae 0x306c0ea877100ea 0x1a464181c11aca 0x2c02f8087003e))) (q (q (w 0x306c0ea877100ea 0x7e64181c11aca 0xeec0508cff0921 0x36408289d50336) (w 0xad4527405f82c6 0x95405086c10afe 0x1a4244818480d3 0x9b413a881700be)) (q (w 0x11240378c67071a 0x1ed400f80b5020a 0x306c0ea87710632 0x200c3cf8c831aca) (w 0xf94347401f8382 0x18dc55485a480bf 0x1d607e89b080d3 0x1e62043c3c302a1)))))) (q (q (q (q (q (w 0x2312022c045008e 0x22e3f288df0a42 0x2763cd80bf0fe9 0x26ca050c47d1ad5) (w 0x179c63f40a390d6 0x1072052cd6b0e16 0xd8c009803f075a 0x18dc30a8d6b0d5e)) (q (w 0x1e6c3f9874301b6 0x18fc243401397ea 0x1abc51083630ede 0x31e2053c7431ad6) (w 0x15845de889d085a 0xbec114406380c6 0x2ce039800a8157 0xfcc07a80fb0385))) (q (q (w 0x2fe053815511ee 0x121c07a80fb0155 0x20643d283f111e2 0x117c5ab883d0f22) (w 0x1ef2055c14d08ba 0x9aa060c7ff1666 0x35a062c1ed03d6 0x2a6a067c5b70622)) (q (w 0x104414e810702d2 0x35e642879281a7 0x202206dcb891715 0x282c33b40dd9986) (w 0x1dc206fcc1f0346 0x2594333800112a6 0x22a431988b70c5e 0x13e427581a31416)))) (q (q (q (w 0x3962a987688003 0xc4c1918c2103f9 0x41607282fd0622 0x42e571896303f9) (w 0x7a2088c0831045 0x320c3a6887718ea 0xfc459a8bc50942 0x444010814d0a96)) (q (w 0x4560d1871911ae 0x14642ce82ff0bad 0x8a436a81df1716 0x5613880150386) (w 0x6ac1c380171321 0x9ac179825d0c96 0x9bc00a892b022f 0x14d40ab815304e2))) (q (q (w 0xf6c1ec867712da 0x4543f98c510ffa 0x19ec32a8083018a 0x319c37886170d32) (w 0x13e40d187190e86 0x320a08ac3c10ad6 0x5340ad84eb0362 0x4540d181110042)) (q (w 0x15e417e88408237 0x29bc3a7412b8bfa 0x188404d867b05fa 0x157451e83390dbe) (w 0x29dc1a7812b0a82 0x7f411c851f0106 0x13ac56e8ae30fee 0x31da095c3c10032))))) (q (q (q (q (w 0x11643108455069e 0x186c17e80e90fc6 0x289c190826d0966 0x4ce633867b0f5e) (w 0x4ac0a68b5700c1 0x1e6c2b584f90266 0x46c0d18c510ffa 0x2e4a06fc0df022a)) (q (w 0x1eb43ff4115861e 0x253a06fc11b01be 0x1d9c26d8a610b82 0x1f5405f814b029a) (w 0x3a441180770f2e 0x68c64d896f0c6e 0xea208dc55309f2 0x2a1407a8a891a62))) (q (q (w 0x1f446d814d07e2 0x1adc378806f00ee 0x1d0c38c89b11046 0x37c08d853102b6) (w 0xcc45c98a268237 0x18640d38293051a 0x1e5c3ec8c671046 0x2a22095c0df0faa)) (q (w 0x1bc46d814d1446 0x56c38c882311ae 0x46e08d812b0267 0x251454b8b1d10c9) (w 0x37c372412b8a4e 0x39e073814c826f 0x46e08d8133026d 0x208a099cad10fc1)))) (q (q (q (w 0x19ec1914137991a 0x25d42c3826d0dea 0x4fe085859905fa 0xc8413c83010f45) (w 0x24dc40d41438356 0x100416a869a828b 0x163c37584428297 0x54622a845101d2)) (q (w 0xd3c28188d50671 0x7f20a5c14b02a2 0x1b0c274415195ba 0x1d9c6a584a9198e) (w 0x68c64d811b0002 0x2b74024400181be 0xb040008ae30093 0x1f6443c872d0032))) (q (q (w 0x116406f811b09d6 0x1f6411c80190296 0x606f811b09d6 0xa540a5c3310cb1) (w 0x3d40aec2a702ab 0x26c441187fb1a9a 0x1e5c1608001029a 0x13ac3ec81a31936)) (q (w 0x3512000c0df0236 0x188463b814d1066 0x31fc25982fd01fa 0x46c00087ab0cc2) (w 0x131463b400181be 0x147c53b41638c42 0x29845ac801a82cb 0xf545c18a388037))))))) (q (q (q (q (q (q (w 0x13ac1a989f90cbe 0x28720b7c7050566 0x6d40a64175979a 0x15f44b18af482ef) (w 0x59450e855d1472 0x12a44a6877682cb 0xf4c1bc848f087a 0x26c4478806f11ae)) (q (w 0x5340ad88230e32 0x40d1816f02ee 0x8e405641798236 0xce431082fd108e) (w 0x33cc6098a3904da 0x5e426d8ae303fa 0x56c0bb81650696 0x427581a302de))) (q (q (w 0x2e40aa40018236 0xc6a056c9b1054e 0x600081558346 0x406f89370fc1) (w 0x10dc0ae8d4c82cb 0x24dc0ad87a70ff6 0x83403783d306f2 0x13ac0a284f90582)) (q (w 0x55408d800102ca 0x46e09584f08003 0x2d5c2a98a310ff9 0x2ac5e1861a828b) (w 0x319c3a1886b0d6e 0x68c08d814d028a 0x43e987fd0fe6 0x2d5c05040ab81be)))) (q (q (q (w 0x68c055816f029a 0x37c00087d30ffa 0x2b5442285ca8157 0x15f42bb826d0a16) (w 0x26bc2e540df8b36 0x1c3c33d884315aa 0x37c2a085eb0e22 0x1ffa06fc59b060a)) (q (w 0x4055811b990a 0x2ae1b484d68003 0x42a000c00102a9 0x734000410b8aa6) (w 0x259c088823e8003 0x10ac0b9415d8002 0x114c4ae82270832 0x5320b2c2fd03ca))) (q (q (w 0x1bc03b88db017e 0x56c1e084f91046 0x5be3d08805017f 0x116422f85270299) (w 0x464b816e82e7 0x325c3fc416f82ba 0x7340b7800102ef 0x1bc07e82a282df)) (q (w 0x1f6a0bcc8231362 0xbe20c2cbd30cee 0x30dc338866519da 0x3534056820c8317) (w 0x2f4c27588170ff6 0x325c16084f90f42 0x40bb816f0002 0x5be4638570815b))))) (q (q (q (q (w 0x2b40ae80010f7d 0x5e60bc87ba831f 0x4dc0a6807502dd 0x2b40ae818f02f2) (w 0x60e6800102ee 0x55c0a98015022d 0x31430a87430d32 0x9bc1388c670caa)) (q (w 0x561ed83d90cee 0x41403acad1104d 0x1f7c33b81490eee 0x238a056cc670cf6) (w 0x51c0d6811784be 0x10a417e849b18d6 0x231419c894f0bfa 0x21ac442855312de))) (q (q (w 0x202c00a413798ce 0x12b42a740158fc2 0x166c5c488af0bd6 0x9c41378015060a) (w 0x195433d80c50a6a 0x56335870918ce 0x1f841bd80db1911 0x20c03e87d50f2e)) (q (w 0x56633867b002a 0x1f8418281171911 0x4dc00a8677035a 0x1c6443586f1015a) (w 0x424184f918ce 0x52056c56b0a62 0x5633b87190de2 0x209a06dc6770fbd)))) (q (q (q (w 0xe245864117990a 0x20c2d4413794fe 0x2e4c2cf887682bb 0xfac005800d0356) (w 0x24bc64984bb14fe 0x68c0a3815702a6 0x19dc03988050f42 0xf74056800102ba)) (q (w 0x2b411f80ad196a 0x32d41ee801482bb 0x4298848309f2 0x2b411f815d015a) (w 0x19540628060802b 0x18622f808318ce 0x129200ac01509d5 0xd9c31b807f0612))) (q (q (w 0xf74030407f8c2a 0x2b63d687e080c3 0x1441c985530c45 0x28fc55a877682bb) (w 0xf34223806f0696 0x2b44338862d1286 0x5be1c9815d104e 0x128455a88e90a21)) (q (w 0x2ad42234179888e 0x63c5b78170831f 0x68c589814d08be 0x5bc1c98b1100a2) (w 0x2ca0b7c0150002 0x16a20c9c05117fe 0x5bc0c9827518a6 0x111a00ac001002a)))))) (q (q (q (q (q (w 0x73400a416f8942 0xe4c588818e802b 0x19dc1ee892e831f 0x5427841938346) (w 0x126c30185d0832f 0xfcc22d419982d6 0x55c0d481c70337 0x209c33b807f07b2)) (q (w 0x1af440487a50fbe 0x6763a186170cd6 0x62a0d3c8e918fd 0x7220c5c1490606) (w 0x11f460141b186d2 0x6ce22f866b0d7a 0x23ea0dacc970165 0x231404189bd12b6))) (q (q (w 0x45c0f1c40b1516 0x2aaa08bc7df029a 0x33b43bb85390976 0x1c640a3814912ca) (w 0x1f7c40c819d0cee 0x65c0d1854b022e 0x45e4158001002a 0x1442058bb1139d)) (q (w 0x1bc36c892a833b 0xde41ea81ff0a72 0xd2c28e8b110a12 0x140c4cf85a8841b) (w 0x28f41e6806f0a82 0x1c641bc896507a6 0x5440c8ced0f32 0xc241c185388433)))) (q (q (q (w 0x20fc44786df02ae 0x2404037866d0a8a 0x2c0068b410a16 0xcb441384bb13ea) (w 0x62c3bb8ced04ea 0xf040288219103e 0x65c0008483022e 0x68c2a587a51012)) (q (w 0x2f1a08bc0151032 0x5520c5c66b0ce2 0x28c3634117822e 0x1c7400540a389d2) (w 0x1164051421993ea 0x12e44c386ef01d2 0x8642508ab5096a 0x69a051c40b1476))) (q (q (w 0x65c00a800103c6 0x24846a58d4c834f 0x68c0d381e38fb2 0x34b427441a7802a) (w 0x49c35e81130942 0x28c674866b149a 0x102c51d8015034e 0x182051c1970002)) (q (w 0x68c0f181a789f2 0x69c0a641e3802a 0x1cb20d3c1170146 0x69c0fe86e719e6) (w 0x78c25d8add15c6 0x65c08b80a3029a 0x18405641a78002 0x28c0a684f9034e))))) (q (q (q (q (w 0x9d442340a3822e 0x352c3ed8239015b 0x68c0c987d91242 0x102c25d8218834f) (w 0x78e2058a3b034e 0x534030c061047d 0x5400084f903c6 0x34fc18287e083c7)) (q (w 0x1afc43588cb1366 0x3a4089890f0d8e 0x8642508ab5130e 0x5342058a3b034e) (w 0x5427c81e300c2 0x28c08b81970002 0x1b4c42e4061839a 0x18603081548147))) (q (q (w 0x2f1c56884230361 0xeb406e870b10ba 0x19ac6b586710dfe 0x6740a6845f0906) (w 0x65c08b80610002 0x7ac13287a08227 0xac069800a822f 0x68c0898d2b1416)) (q (w 0x40308051032e 0x16d463b400182aa 0xbf418185fb0ec6 0x34e17982c880c3) (w 0x2e2a089cc97103d 0x6b429a80c506f6 0x65e3f487e0818b 0x6766338c811041)))) (q (q (q (w 0x1dc1b18d3107dd 0x1abc4118a2107e2 0x35ac24086f30e86 0x78e00084ee8363) (w 0x145a686a517ad 0x5246ad849c8433 0xc40fe4225828e 0x243406640e381c6)) (q (w 0x8ae33b823e844f 0x1eda116c2c10f05 0x1fcc305424b992e 0x203a127c15b06f6) (w 0x325c3df4253992e 0x232c10b86ec84ab 0x19c433986651156 0x1fa43fc4217860a))) (q (q (w 0x76409d4257926e 0x96e51580cc8277 0x1b9c3988bb51671 0x2fea12ecc1f019e) (w 0x3404180c505fe 0x75a062c655019a 0x2841a1846507b2 0xf6c0628d570966)) (q (w 0x319c3f9879b02ae 0x1d0c30b866b0ce2 0x23439840c582b6 0x1ff406682190dce) (w 0x93c10282c284bf 0x90417f82ef01f2 0x1e6c51383210966 0x184c335867102b6))))))))) (q (q (q (q (q (q (q (q (w 0x97c64d42058902 0x355c0d1825d018a 0x56c3fe87f5040a 0x233c37187c2818b) (w 0x25cc0a68c1103ae 0x246422f846508d2 0x341bd80c50ff2 0x1e6c69980cd000a)) (q (w 0x1fd41028d570fe6 0x78c000815b0ffa 0x1cf42948d60800b 0x2b7457181fd0dce) (w 0xc0401740c58976 0x33b42a8827505fe 0xf743ef83931012 0x1014062881f02a6))) (q (q (w 0x209c11287771926 0xbe0a481471026 0x3160668adf0141 0x19ac338866909d9) (w 0x2a3c00541538002 0x34dc56f84ed012a 0x49c4ca84a11ad6 0x1b9c1f440958816)) (q (w 0x1a8467a8441067e 0x6a424d81c707d6 0x300c58784a1075a 0x51c04a814d0fe2) (w 0x1abc30b866b0d7a 0x1e9c40a856b0e86 0x55c0a481530ef2 0x40f18005005e)))) (q (q (q (w 0x11644eb8766812b 0x12843b98d6b07ba 0x102c0938c93175a 0x724211870a82af) (w 0x126c1f5844106c6 0x300c06e84a1075a 0x120c0ab814d08be 0x19ac37f86bd0292)) (q (w 0x51c01787430d5e 0x25400081e3000a 0x83c026812c82af 0x424101800b03ca) (w 0x102c0938a4d0fda 0x1fc469b8adf0e7e 0x205448c83e708b2 0x2540ab87791042))) (q (q (w 0x40028149005e 0x253a002c14703c6 0x116412d402f8b1e 0x6240a6404d9232) (w 0x42646e8338812b 0x154c0178a951315 0x28ac5cc806a805f 0x1ae16d89a11332)) (q (w 0x13b2093c3491ac1 0xce2035c0db00d6 0x2b8c0f2835f01c6 0x121c3bb836115ba) (w 0xf5447881c50942 0x1cf43ad822909b2 0x3d403780770fbe 0x19dc373800f01de))))) (q (q (q (q (w 0x1ac0a686371046 0x44c3fe87a51012 0x36c09383d480d7 0x1ddc04d882300de) (w 0x1ff4600875b0316 0x1eec31b80fd029a 0xf1a06dc82700d6 0x289c03c827b04ee)) (q (w 0xd24434833880f3 0x224201dc0e90076 0x1e43ef803b19da 0x53404d80db103e) (w 0x3e403787770eb6 0x62c600865501fa 0x1eec63386371046 0x204c41387fd00d6))) (q (q (w 0x78c00088090f4a 0x64017403b800a 0xc0405c813a805f 0x35343fd807705fe) (w 0x1f543cb81ad0472 0x19dc30b87d70fb2 0x82a035c7430c6e 0x1e5c0d688f109f6)) (q (w 0x3d43eb87d30faa 0x19dc30b86cb01f6 0x5343a184810c6e 0xbe2b5806b005e) (w 0x225c1ea836d1315 0x1e6037806b8aa6 0x1bc03c82190199 0xbc3a18617035a)))) (q (q (q (w 0xbe00081e302aa 0x8aa038c0710285 0x1e6002803b005e 0xa2429d86010d89) (w 0xce41f585b50b2e 0xf5419d834d0882 0x300c2508a0313e6 0x1af4113814d08be)) (q (w 0x3343a186af0cd6 0x185c0d6806f09da 0x78c01d80790e86 0x95206dc0050002) (w 0x36c03c803b005e 0x89c3a0402f800a 0x2c40a08bb280f3 0x32dc0f2802d0bd2))) (q (q (w 0x64407a8c0300e2 0x7143bc8079029a 0x1e9c40581a3019a 0x1ffc411800f00de) (w 0x185c33586bd0ce2 0x1e631b80e90e86 0x208440a804d0e81 0x4002803b00f2)) (q (w 0x1e44108095005e 0xec000802f102a 0xdc19c403b800a 0x79405780b100ca) (w 0x1c43ae873f119e 0x3b4136814d0ef2 0x289c060818b01e6 0x185c074803b0f7a)))))) (q (q (q (q (q (w 0x18dc037800f0ce2 0x1ffc411866b0e86 0x78c017880b0f4e 0x3143ef402f800a) (w 0x19646af403b8cee 0x13619887fb1a9a 0x1c601d815d09d9 0x15c11581a50015)) (q (w 0x29344c380c712b2 0x1bc31b80e90816 0x15e3a18617035a 0x325c3d0804d102d) (w 0x53407a803b18a6 0x18dc30b81ad00ae 0xee16080710e86 0x1bc0418b6b0fc1))) (q (q (w 0xec3a18617035a 0xbc00281e30002 0x6ec1c784ec8077 0x12ec04d840b14e6) (w 0x3b43bb814d0eb6 0x3a43dd818b01fa 0x14ec22281ba809b 0x256417e8bbf071e)) (q (w 0x31c19084ed118a 0x102c52684c7130e 0x344c0c487b680af 0x54c02b814d0cde) (w 0x78c01781a3009a 0x1bc074866b0ce2 0x18dc3a18617035a 0x13600280010076)))) (q (q (q (w 0x261c276817f1091 0x5343ae840b098e 0x62c07e80ed0ef2 0x18dc074804d0f7a) (w 0x140f180010076 0x5bc6014001805e 0xa540a581ac800b 0x13dc27a85ea805f)) (q (w 0x13608e88288077 0x202bc7cf0299 0x303c0fe4001990a 0x254c0d64071819e) (w 0x26e12c867280f3 0x320c24686510bdd 0x73400040af8e8a 0x18aa060c7030003))) (q (q (w 0x16e419c40c586aa 0x36e0608948818f 0x1f6c3d0880502b1 0x592071c96717a6) (w 0x3a43b3874b0942 0x62c60080691272 0x38c1ee8c9b1362 0x12f2034c9670346)) (q (w 0x29840f340e384ea 0x1bc5068b9b03ee 0xf7464d81fd01c6 0x30429185210346) (w 0x36c06081850002 0x34d40988ac7180a 0x30406d8069170a 0x138405340e38002))))) (q (q (q (q (w 0x1d0c30b88f11216 0x1bcc2c184f912ce 0x38c076c14d0902 0x2f4c33b40e38182) (w 0x2e5c0fe40f387ba 0x29a43b38a610ac6 0x259c0798501158a 0x174c22c85230a42)) (q (w 0x3ce07180c10002 0x3d42c181b112cd 0x120400986f301f6 0x38c22c80f3029a) (w 0x121c27440138182 0x20ec075846b0452 0x1dc03e862d0d86 0x1d2c25e86710cf2))) (q (q (w 0x21cc3ea87971936 0x68c1ee83e504ea 0x4c44b3818500ef 0xce41d280c10002) (w 0x4c2ed85b912ba 0x1a45c240138002 0x4e06d80c10026 0x1da034cad705ed)) (q (w 0x3044b3818507c2 0x3b4000801308ee 0x20c2c240138182 0x1f61ee8821060a) (w 0x32fc1828217186d 0x259c03e87db0fc2 0x36e13d832480fb 0x4e060801300f9)))) (q (q (q (w 0x2b1461a8039102d 0xb0427c80190fca 0xb84210407d8fb6 0x2b2c56e81fd09d6) (w 0x53447884a110ea 0x11dc03b407d80fa 0x1de1f080190fca 0x12a456581510ecd)) (q (w 0x1dc0a688f10942 0x2d2c4b3807d07ba 0x3243ab40778b5e 0x643f2845908ee) (w 0x4843a5407d900e 0x1f9452d847705fa 0x1f41ee80570032 0x1dc5c2896702b6))) (q (q (w 0x2084660854680af 0x26c61b40778346 0x1dc1ee87e1060a 0x304009805712ce) (w 0x253c27640138002 0xd6c0a688f10942 0x112c16c40578b5e 0x7f42ec88530532)) (q (w 0xcac5628cb11582 0x2e3c2b082ad1482 0x15c3a04077866a 0x400984ef02b6) (w 0x1f600984ee80af 0xb8c54e84bf1579 0x20c3a786171152 0x53404e80ef0e86))))))) (q (q (q (q (q (q (w 0x2763e985af06b6 0x15fc2aa8525033d 0x32613680c18afa 0x46a071c1190c61) (w 0x4c02b807d013a 0xc042c840578002 0x30dc5c880eb079e 0x208c33882230e96)) (q (w 0x1f6c3cb866b1362 0x15c00081110faa 0x22ec19f8a2080fb 0x3d40e181df07e6) (w 0x23dc2518043001e 0x23c46b889b11046 0x1bcc2c18d3102b6 0x1d0c24086af0d6e))) (q (q (w 0x4c03e814d07e2 0x1f602b896700ae 0x27601c8ac50fc9 0x20c2a383dd1042) (w 0xc1404d8ad481d7 0x1f6c13a809d0fc2 0x1d2a04dc01901d6 0xe43f289d11592)) (q (w 0x23c425081110fc2 0x404d814d1872 0x4c276807d00ae 0xe60aa805712ce) (w 0x125a02bc38f1589 0x225c278407d943e 0x25c42d4409b8a36 0x2b52075c0010106)))) (q (q (q (w 0x26c33887e112e2 0x3ae00080eb0cd6 0x2c0fe8399159d 0x1cc56380ed9a6a) (w 0x174c2ac86aa81df 0x234c07640f3958a 0x148c46280f3158e 0x1f1c46240ed8a42)) (q (w 0x178c07782cf05a2 0x19c1df40f595d2 0x2b144628559071e 0x25241ee80f508e6) (w 0x19e000803915b2 0x3cc46283dd01dd 0xe403385210a46 0x1e43b940678002))) (q (q (w 0x1e60d184bb125e 0x19e075806709e1 0x1a2077cab5035d 0x6b431786670bb2) (w 0x2cc5d88147158e 0x3bc0d78199026e 0x236418285210346 0xf74282808309f2)) (q (w 0x166412240698002 0xb4c4d985e10c5a 0xd3c55f850901d2 0x14c42508ab508e6) (w 0x20c3ab81af14fe 0x2014410800b1136 0x68c1ee83db00e6 0x3ac00080690492))))) (q (q (q (q (w 0x19e278803900ce 0x3a456483951235 0x1fc171838f0732 0x2014068892f11d6) (w 0x51c0d180730f42 0xf74000814d0cee 0x1a603380eb0072 0x11ec25d839114a5)) (q (w 0x34449788eb082e 0x68c1ee814700e6 0xc240cd40738cee 0x208403f83d901f6) (w 0xf7403fc7a1100a 0x19dc33586bd00e6 0x40338069029a 0x29da033c0eb0072))) (q (q (w 0x7f460c8559031a 0xe6424e8acf0d0a 0x15c5ca406995b2 0x1a4005405791a6) (w 0x15e076824900ae 0x15c46284731371 0x13c43ed819701da 0x226429d897680af)) (q (w 0x12ec1fc85fd131a 0xbf41828d4b0fc2 0x15c3358671186e 0x407580670fb6) (w 0x2bdc50d40578072 0x102c545819f00cf 0x13ac09281a680d3 0xf7405940738002)))) (q (q (q (w 0x28ec03480730e3a 0x1a600084eb0816 0x163c5f682e318bd 0x1f44de8339018a) (w 0x13ac28d8329146e 0x1ce2758329154e 0x1ba416c804f025d 0x2b74065849d02e2)) (q (w 0xa0c64a83b505c6 0x294c1ee847f03fa 0x292c46289bd1596 0x16bc5a584eb0346) (w 0x1e2027c0010116 0x13c199856507ba 0x427585af0106 0x13c1ee819c809f))) (q (q (w 0x15c034800100e6 0x9b44f8404f8072 0x128418289c514aa 0xca43f08a290472) (w 0x1ad2034c4eb0fb2 0x1ce25084bb1a96 0x150456c850b0131 0x296c42581fd05fa)) (q (w 0x116413a80731596 0x1ce2d7808b1696 0x1a4415482f50d51 0x12b425581cb05ae) (w 0x232c69f85eb07ca 0x19c433986650dae 0x1f841828d05186e 0x1f5403487db00e6)))))) (q (q (q (q (q (w 0x15c275804f0fb2 0xe424180010b8e 0x202a02bc4ef009f 0x19c46b583f315a2) (w 0x66c40a40698cd6 0x2aac25840739002 0x1a603480730942 0x1fc1bc80790939)) (q (w 0xf740d6884d028e 0x1a6430b866b0d7a 0x260c59640738e86 0x13203cc40b0b5e) (w 0xde4074811f184a 0x68c24f8a4d132a 0x1f4403b404d8816 0x1de03c84ed0182))) (q (q (w 0xcec53983791321 0x2ec434084570972 0x1dc0c9816b0166 0x18cc31686970ce2) (w 0xf740268147035a 0x20c20580e3066a 0x1de2fa84ec809b 0x1f14184806900e6)) (q (w 0x1af4365814701f6 0x120433b84dd07b2 0x20c026814d0cd6 0xe402b804f0002) (w 0x16bc4c18b16809b 0x1dc00040698816 0x1cc64087e080e7 0x13401c805718ce)))) (q (q (q (w 0xe6026823f009e 0x552026c9711911 0xfac32e404f8072 0x142422880e903fe) (w 0x15e290834f157e 0x156c2ef81870701 0xfe462183ff0872 0x231419c8a570b72)) (q (w 0x190c473800a80e7 0x15bc22989ef0866 0x148419c407787fe 0x283a03bc077103a) (w 0x222c00f40798b62 0x1fe010809480fb 0x185c05c82a7005d 0x1d0c3fd8d4d0c6e))) (q (q (w 0x15f42928b00805f 0x13bc20840838afe 0x22e4bd8943175e 0x25604282610c3d) (w 0x300c073400f801e 0x2663a186c31ad6 0x2e624086cb1945 0x15041bc896f12b1)) (q (w 0x102c2768a3d0f32 0x30638c89650472 0x31602d8b111189 0x13a4250844712a9) (w 0x1ffa065c7430d86 0x532068c75d099a 0x740db40e38042 0x31c2ef401d8162))))) (q (q (q (q (w 0x344427540c78a42 0x9dc15581f481cf 0x173419083e1039e 0x1194234832501b6) (w 0x246433886ff01c6 0x1e1c3bd866b0312 0x1e443c4878d0a1a 0x2ed42be40db8002)) (q (w 0x154c5058bdd019e 0x33e06d84ef0a86 0x1e4c182807f18fd 0x13942d6857a80ff) (w 0x38c1368cfd0a16 0x19ac63f865b0dfe 0x1e4c182807f0f1a 0x43c88789019e))) (q (q (w 0x94c331893280ff 0x282067c29118ce 0x246c3e480090c8e 0x3ae03f80db992e) (w 0x1a2c2d5841f068d 0x3b631e86390dee 0x24d43ce830105fe 0x117c0c485150a2e)) (q (w 0x59c02940ef89e6 0xa24016822f0b2e 0x1ce453d800b01d2 0x3bc04b819503a6) (w 0x1abc33886630b32 0x19ac633885d0e16 0x7740e083c10e86 0x76c05480e308be)))) (q (q (q (w 0x25042f282c100a7 0x3ae277807f01d6 0x8d428783770585 0x22cc27e8663046e) (w 0x1124005800d18ce 0x76c4a0808f0152 0x9d40898a490826 0x202440f88131862)) (q (w 0x3ae03f82c101d6 0xf7407740f3845a 0x203c65187da81df 0x19c436580ef01eb) (w 0x120442e870b0d5e 0x3e622f87430cd6 0x3ac07980e30bca 0x3ae075882b09de))) (q (q (w 0x2bbc42e40f38a86 0x23c03540fb88be 0x38c07d80ea81fb 0x1c4209411181e6) (w 0x3ac17580f30222 0x325c0ce407189de 0x162a079c07101d7 0x2c07f822f028e)) (q (w 0x25f4138809703a6 0x14c182888d126a 0x117c05488111986 0x38c0e082c103b6) (w 0x19ac37f86711282 0x14e03f80f300e2 0x6aa045c1670115 0x7d461d8a5f01fe)))))))) (q (q (q (q (w 0x203c1fd87db03a6 0x24d413782710f42 0x3e4182888d0b4e 0x117c408870b1986) (w 0x1c407980e30582 0x198c33586ff0ce2 0x207a029c05318ce 0x12e03880530096)) (q (w 0x23c365872f07a9 0x2054373873f0902 0x14e038807f190a 0xdda079c009171d) (w 0xb1c161814d01fe 0x1cfc52f82090012 0xc14099880b102a 0x9c4338866311d2))) (q (q (w 0x19ac6338c7f04de 0x1c403f86e7144e 0x340c0df405380a6 0x162a07cc14705e6) (w 0x3fc07c872705da 0x144c16182c701d2 0x824633885d0cc6 0x38c0e0880b102a)) (q (w 0x3e607c858a8223 0xb0c16380e901fe 0x9c463386630412 0x1e7424241198cb6) (w 0x13cc2d3826f0232 0x117c42e870b0cb6 0x15ac0388111060a 0x14c071845f0382)))) (q (q (q (w 0x2a6a025c07f0096 0x9c407c40538822 0x196c16180e901fe 0x38c6338663058e) (w 0xc146188c850382 0x12c40488271026 0x12e160807f00e2 0x1c654980b71599)) (q (w 0x6604e80690031 0x21f2034c2c10635 0x203c005893f0126 0x1a44a08c97012e) (w 0x162203fc4810d96 0x325c07a40b789ee 0x1fc0678019029a 0x1fe02584810d96))) (q (q (w 0x116456483fd0151 0x13f2067c0e311be 0x2b2403840f98412 0x3e41f681db0152) (w 0x13bc50180cf0a16 0x1c603f80210096 0x68c61d81dd0129 0x2c2c3cb83450082)) (q (w 0x328c49f88c310de 0x319c33186550412 0x2fcc07184810d96 0x38c03880f504ea) (w 0x10624086cb00fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,1805962143481282566),(2,106394143082204136831901728),(4,118208171581585),(7,193128923104894284342929514506),(9,1040451374514700319),(10,136355214319647),(12,76473745627646373356224626),(13,626470506182425377938855084189),(14,576949579437717825921834164366),(15,15704342561),(16,1761313),(18,10201292833),(19,1139543211708235809),(20,136903090692231),(21,113811735502881),(23,34458333705461779046588442),(24,6752269527285920596103),(25,12214255649),(26,30226503153595706606092313),(28,113261978845215),(29,208915598712892),(32,1139542662892535863),(34,7180869643),(36,626470506182420849047104528498),(37,136355214311479),(38,1121528813869572128),(39,13824688159),(40,14698537099),(41,542271540198940689014212157554),(42,1139547611097399503),(43,75264155639668450440142903),(44,113813211979915),(45,990912328437940358),(47,279806489102442889796995604490),(48,626470505776502412927618752566),(49,616566985867926131068355354738),(51,9187564043225844564173),(52,1294391),(53,76473708761182573487054990),(54,1139547611097399374),(57,626472924181629551488651591880),(58,1441290435867639840),(59,623997043955484838349176930419),(60,1121513417552896114),(62,1360215733547835406),(65,1121528814138720432),(67,1558295504151437341),(68,3691167763),(69,71032878391035498926940305),(74,193128923104871765245213884422),(75,131952066846832),(76,1040445321496985632),(77,1139547611097522291),(78,9335174026811630346354),(80,139096341807136),(81,2454448891441507397896975407218722),(82,68727597629472),(83,284757040333796326963105349664),(84,10200817688),(85,62476170258213150711462573317070094370),(86,508939746060533786),(87,517286690279045021532131886688563240378394),(89,1080984316354281584),(91,203417369485362),(92,56630687948855),(95,571990864304212291009181384735),(96,76473450475231547061321835),(97,4828538781645542729975934756489436183503577106),(98,9335092953221372133510),(99,76473745618639723924390072),(100,9187564045424598597681),(101,9298217472871969259552),(102,126456119214201),(103,76473745614121274043719713),(104,846827157241300861127171432503),(105,11437229047321477734422),(106,9335174030106943537182),(107,138549068562462),(109,9335169525956687634464),(110,206724829847640),(111,8891893660009596911648),(113,704545),(114,9335137998015349358749),(115,13651649087457200889911),(117,16913399840),(118,255926110645628518909796914346370866223997352501641250),(119,56830987760368221337495444579270074455),(121,9298127400329867927676),(124,6980165687),(125,1139543212647456855),(126,626472622171607642005954617489),(129,139100905865373),(130,96723400707168349325598752),(132,968390482010407054),(133,9335137998014610997405),(137,136355548954656),(138,37782621630646254874009634),(139,166042362265635),(140,48362899313126349665173559),(145,131951998795806),(149,76473450479741743759220851),(154,138550679355424),(156,16912924726),(158,1121513419297931378),(159,2821377784381486950687156981682673224187002912),(160,55315034689386229911437448),(162,626472622171607635401032523808),(166,1753174),(167,136905372827849),(174,1139543212648259791),(177,76473450461703701856665649),(185,127007485534297),(186,1053963823470993606),(187,131956025802784),(188,41875448775762014636441813433904201760),(189,119309226369078),(190,11142887349704456388622),(192,33853797224871843798065186),(193,8154168030943002083464),(196,66528037625943),(199,1058472920723611805),(202,131951865233441),(203,1135020363378966560),(213,1823976541990764550),(217,139096341798944),(218,1080984316354281504),(219,1049465171377447046),(222,8120893513),(232,113260301787169),(236,31133529438102815655477258),(244,138549069316129),(248,34458333921648856288067618),(249,121510330515570),(250,14905419600110310195234),(252,1121498023584923801),(262,8892371088854869696554),(264,8892371075658583056529),(265,76170370127790087701454880),(269,11142887349698013937678),(272,100067437764751),(275,8486470661638013960313),(279,5903674260600472608903),(280,136905372786861),(286,100065222246432),(289,4575283464424284102690),(291,128452353101016640017219596),(293,131953609588768),(294,21542830187),(296,75264524646608067351724184),(299,1080983765725216799),(306,166033839439910),(331,1080992560945954830),(333,10670751777),(334,100617327632498),(336,16107307120),(365,132506923425997),(366,9335174029561080242357),(367,19109802627393729415829663466943430688),(372,75263639076774697095299240),(373,139104395567159),(378,172627352502283),(387,1035947225669755014),(390,569517102945257196904988704902),(403,126453501706273),(404,9335174030110903165042),(427,716158662482206859),(437,1058466323519627468),(443,30225174861921610354475014),(450,8892109854235006476424),(454,130869909569822720138559502),(463,75264524660118867374694514),(464,1245217),(467,1396146124410241031),(471,8670956116770867437683),(485,196825936879654),(488,113813011087375),(497,1058466873409659014),(502,126454307012641),(514,120410819158130),(516,117112149532786),(517,120410953375858),(520,120410684416114),(521,136349911810081),(525,8671010167668145250461),(544,1540279456911474758),(548,5866771764703640297614),(551,113648325319798655489564776),(561,6368924221690398223423438432845830),(563,13208954253492609671238),(567,1548320),(573,1121523314298642585),(576,420),(578,33853797224860848480419874),(599,856725237389638850569405431838),(600,463918595677175822),(613,68727262109756),(616,8707845090874372104222),(617,124829228345221518832894039),(629,15772475506),(631,1884275),(632,1917043),(639,91283050001858954801897520),(648,37783396492987540009615392),(652,13282160193960348811304),(659,127008090284239),(662,916110387717871382944983171078),(663,11585951457400028848177),(677,136350046027809),(690,9335151511563212128460),(695,9187577554024525390034),(697,9187564045973415370897),(704,9335174030107010637969),(713,1139547609016713330),(715,134154512908402),(725,13724936101522781667380),(727,139104933027954),(728,136905641074802),(729,9187564043223428407410),(730,139104664330354),(737,76171514199764863649734771),(738,1121528813870309583),(746,1121523315372531878),(756,8892109854235006476430),(762,9335174030111171895410),(767,8855256894081488797728),(771,138548129792033),(773,14315123789751604543522),(776,15089887040847405711394),(779,3514655),(780,3547451),(781,132502963298392),(782,3186959),(784,1139527816330846322),(795,17594266632214),(797,132505983983792),(800,50180425894264476946820392258879422498),(803,1117024663345430617),(810,3547439),(811,282280554095039643588122443794),(813,491568),(817,3547447),(820,1441290985154633760),(821,413),(829,3547457),(830,3691397142),(836,21475098653),(855,3514711),(857,131951999451169),(859,3514715),(861,9335169526511544615112),(864,55616380669045303061651592),(865,3514721),(866,4026941466),(869,3449191),(873,277330306866150144393750085666),(877,3481963),(878,68727597850712),(883,262161),(889,3449203),(894,113812943659143),(897,136905372786720),(901,8121122904),(906,3039553),(908,416),(909,424),(911,238047958810646),(929,428),(930,563012083009683516),(932,1441290429827252254),(938,1116979579207753758),(959,972895731307430002),(972,7181254698),(980,1751943688038268943),(994,1612415116274950179),(996,131951865233440),(998,131951999811696),(1006,76472712258655138790621324),(1012,8389533728),(1015,990912328840241299),(1016,1135043459901522009),(1042,9187564045424532250829),(1044,986407080079966322),(1046,1062978718233100426),(1051,126454307012669),(1061,1139547610761887858),(1063,8389017642),(1065,1121511768218574962),(1068,3481959),(1070,8121024600),(1071,175930249314321),(1072,1139531115805270173),(1074,127008023109834),(1078,118211392708743),(1079,1360143716006101034),(1080,9335169523761758765171),(1087,113812742332561),(1088,968386083359498375),(1089,7563957791726800871560),(1092,409875950105526301),(1093,166033436835854),(1094,21475860528),(1098,131955221053470),(1099,139104396075240),(1103,393241),(1110,24295350379),(1112,9335174030111171772494),(1113,3221569574),(1114,10604380190),(1116,76171514199764863985320051),(1117,131956832059494),(1118,563016481593032736),(1119,563013179031158806),(1120,1855551773738754108),(1121,56628540211214),(1122,139103053766856),(1123,1117010367546597430),(1128,7181140018),(1131,3416411),(1135,1139547610493419634),(1137,4026875930),(1138,139104395829424),(1140,16912711741),(1141,8080637785666051260531),(1142,1135026963468754974),(1146,16174620839),(1148,7718191159),(1151,129206173802669),(1155,21475098641),(1156,120410080493651),(1160,127007485845639),(1161,170432020275238),(1171,9298275992726473170974),(1172,16175169585),(1173,166033436753934),(1178,21475762236),(1183,196819494158391),(1184,129206509101195),(1191,1139544862318485724),(1192,139104597278893),(1198,8523377665534265466995),(1201,139104060407989),(1202,3416427),(1204,127007486189710),(1207,132506990731465),(1212,172630506700850),(1213,1058466323049865370),(1214,16107307057),(1225,16174129201),(1226,120410617782426),(1227,121510196510920),(1229,1058472916629209118),(1233,8117553800061971415155),(1235,129207314800838),(1236,136905573990569),(1243,68725584314442),(1251,1855615545748684832),(1252,262173),(1263,119857237147681),(1265,68725584363552),(1273,13893189767),(1275,1035945575932575944),(1278,1121530463808970968),(1279,9298280537015010918515),(1283,75263639121825537983979703),(1284,463919145969901590),(1285,10604478497),(1290,1396163716932059167),(1291,73752592536779443454320793),(1293,136905372827879),(1296,12618090910408166268998),(1298,1139547610761625714),(1299,393248),(1300,9187564043219535364128),(1310,24294293611),(1313,1139547610493157490),(1314,1121528814138458288),(1316,136349106503713),(1323,9335174027361318961352),(1324,1630442169705398379),(1327,56630150881291),(1328,139103053611165),(1342,1058466873409265803),(1346,517964540790104090),(1350,1062978718233239690),(1353,9335174026808475754610),(1356,1139547609688113333),(1360,9298280537012527595635),(1372,1139547611097555175),(1373,14563377184),(1374,1139544862318362829),(1377,1121528814004502732),(1378,136903762043084),(1380,136903761952921),(1381,1139547609687761010),(1382,9335174016363585175666),(1384,21475860512),(1386,175930249445408),(1389,131952066560054),(1390,1139531664151781490),(1394,1139539913106366621),(1397,136904768463029),(1398,65288746528717261354746001),(1401,76171514199764863985188979),(1403,130306826453197),(1406,1117025214175707245),(1407,129206509478086),(1409,1035947225669820618),(1413,113260301500449),(1417,1058472920723677391),(1418,14020088512500852293692),(1422,121510599155912),(1428,9298280541963685626060),(1431,15053101674829869383732),(1438,1121528813870022824),(1440,1044962121035997319),(1441,1139540460714762354),(1444,1121523315305160857),(1445,1121530463137489065),(1446,113812943519879),(1450,7248633898),(1452,9335137988668561154249),(1454,1139547609419415733),(1457,1139539912234213546),(1458,1085495068377948360),(1462,945853786403782744),(1466,87421711769734),(1468,100065222451254),(1470,1139544861982433437),(1471,9150404803113427607606),(1472,170427993702441),(1476,175930249486368),(1477,1747451634491203618),(1482,120960977551507),(1483,1139544860908757149),(1488,12215091254),(1493,8389492828),(1498,132503232192657),(1499,203417436708919),(1500,130306021105806),(1505,1450016),(1512,9335110967620351402099),(1513,1080983764852793371),(1517,136905372278929),(1518,10604380193),(1521,63225609928730),(1530,517963990832963606),(1534,1630361895087759402),(1537,1585333595462623264),(1540,129206508986507),(1544,100615582834826),(1546,1040418382992457758),(1556,128655074705451),(1558,1630433370859986986),(1559,138554572242993),(1560,1117019163639873575),(1565,1396163716931960851),(1576,119857371365409),(1578,127007485730951),(1580,1058466873409659027),(1583,1121530463808970936),(1585,136905372786797),(1586,132506654941360),(1587,432),(1589,4026925088),(1595,9335137985368885264541),(1598,29),(1599,491552),(1601,128653464518689),(1602,1024032),(1604,8389001248),(1605,139104060121269),(1611,925728),(1612,113652751979878864227467316),(1614,75264229273503114548084790),(1619,138552290541681),(1623,1139547609419391129),(1636,1121528813870317752),(1637,131957099724843),(1643,7637672708777528352904),(1645,614091105273031192835504939157),(1654,136355146301483),(1658,12618036865563303231567),(1660,10470162465),(1662,206716307046487),(1669,1121530463137374361),(1670,75263491412736369298186390),(1671,113260167282721),(1672,1666395090153300023),(1677,126454441230369),(1681,86447494243330724112629774),(1685,10604445729),(1689,1135026961186545691),(1692,1024048),(1702,7181139994),(1705,109416420733248415315361820),(1713,1360145918250639408),(1717,6174736416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c63c687e90f25 0x269a03fc04101d5 0xcec1e840f58796 0x2054617893f1186) (w 0x2082088c4810d96 0x34c057411b992e 0x230c1198237001e 0x23b43bd827504ca)) (q (w 0x2f7404f81cd0d66 0x314407182091876 0x2c2c07a81e9060a 0x10468d82090172) (w 0x19ac384807f01c6 0x1adc63386630caa 0x3e24086cb0e86 0x38c04fc1c10231))) (q (q (w 0xc9c04583ec815f 0x444182803b015e 0x1c2403f80410726 0x1f82045c00f0cd6) (w 0x3a069c8150172 0x34c182803b013e 0x10403f80e30116 0x22c45d866b0e12)) (q (w 0x254006800a8117 0x1de461d82370892 0x21bc461808f004a 0x1ffc63e81dd0412) (w 0x1e9c40a8c2f0c0e 0x319c331865501c6 0x203a012c3c10346 0xec33880af126a)))) (q (q (q (w 0x1c244a08025060a 0x3c03f80410cd6 0x2bc45d40258116 0x19ac38483050076) (w 0x104007802501a6 0xf4a007c07f01c6 0x1cfc047857d0a76 0x22c4513826d04e6)) (q (w 0x12c00783c105b6 0x19ac338806915a2 0x1ac4078871e804b 0x178a020c0d10eba) (w 0x1e656480791586 0xc9c1f6808f0bd1 0x176c28580f90382 0x155c0a783390b62))) (q (q (w 0x2b2417382e503fa 0xb6c18d83a100f2 0x3c160802509de 0x3c445f40258096) (w 0x322444f875c80ff 0x58400186288117 0x1b1417a80f701fe 0x27e63386190cfa)) (q (w 0x115c56281b91329 0x102c49f833b1052 0xb0418d84810d96 0x344642881481a3) (w 0x21c079877881a3 0x1f8440a87ff127e 0x120436587430d6e 0x32464440878032))))) (q (q (q (q (w 0x64068831b010e 0x94277800f0582 0x2b4406940198096 0x534012866b0ce2) (w 0x24a463540198032 0x642a98a2505fa 0x66277804b001e 0x21e3ea80af0fad)) (q (w 0xfb444b852514c1 0x2e43ea80ae8193 0x212c51282fd0192 0x12c007831b0aa6) (w 0x13bc00c80e30582 0x7cc50b40b9804a 0x20c2d8840508f2 0x38c136809f0512))) (q (q (w 0x196a041c65b0906 0x1fd42538bab1326 0x2bc3e283ed0106 0x76c0ea80a9010e) (w 0x38c0d184810d96 0x19ac38483050076 0x6407180b901a6 0x12c16084ef0636)) (q (w 0x3162007c025001e 0x1b743c940198836 0x2f8a012c45f01f6 0x7d413181ab007e) (w 0xbfc4898b81071a 0x198c07f80f70602 0x319c33e80e30cb6 0x1e1c64b82750522)))) (q (q (q (w 0x1f2201fc78d0ef6 0x5401f82a10012 0x2082025cc97001e 0x12c32388bd0142) (w 0xe32025c113192e 0x1b145f1831d04c6 0x2dc0f580c3028e 0x1bcc07480f71226)) (q (w 0x120433e86630c32 0x20e14880e318ce 0x12c0078015007e 0x1864297888c807f) (w 0x12e182867b0cc6 0x243f880ab089d 0x23a43c987a70e7e 0xc84568890704de))) (q (q (w 0x15ac27c8a270cd2 0x5433586ff0ce2 0x1a243bb4087801e 0x19ac3388105013f) (w 0x19ac338808700ea 0xeba043c03f001e 0x1bd468840938126 0x3fc1d340ab8096)) (q (w 0x38c0418024815f 0x2dc0418790816f 0x21c01f800f002a 0x20c0258792802b) (w 0xbfc051403f98ce 0x31fc3d0864704de 0x6f2025cc97144e 0x12e64b804b0c8e)))))) (q (q (q (q (q (w 0x56007801509d5 0x1ca043cac9195d 0x3c00a8ac500ae 0x2a644cb856e80af) (w 0x1ce2dd8ac512ba 0x16e44a884270add 0x28e562895d0672 0x2b1419c85b91351)) (q (w 0x2e625f8b96816f 0x30e56480c70bc5 0xe3c2fe8a7d1519 0x17fa063c559096e) (w 0x5340fe80870522 0x1a406380570582 0x2b242ff40c9802a 0xa442c485991352))) (q (q (w 0x5416084810de6 0x176c17485dc81a3 0x295c2c485210b32 0x3240fd855b0522) (w 0x53424080d10de6 0x1a416080c700ae 0x1ce202bc015001e 0x2d72063c7c90012)) (q (w 0x32664584a11576 0x16ec03985590bee 0x2b144ae80b680e7 0x17e45308314816f) (w 0xa442c485990bee 0x7f405b83330ab2 0x5424086f300e6 0x2c7447f4073801e)))) (q (q (q (w 0x16642b785f70bf2 0xa442c6858907d6 0x1bcc2ad80a30666 0x54007848100e6) (w 0x534073817680e7 0x1bcc02b800f00e6 0x3244b140578902 0x5455c805680e7)) (q (w 0x21c1d04057801e 0x2a45648b48810f 0x2f44007801503b6 0xe82051c0570042) (w 0x2eda05bc5db1592 0x295c29080b70b32 0x21c05181fd0ab6 0x1204379802117a2))) (q (q (w 0x28e00a800f00ae 0x38c00780e713bd 0x16ec05c8086816f 0x12043798bb6810f) (w 0x7f42ad8b7c8173 0x2a405c85991a16 0x28c05b808703b6 0x3c00a84810de6)) (q (w 0x51c484405780ae 0x1bcc1488be30b1a 0x21e119853d0902 0x28e02883931059) (w 0x14b205bc1970fb5 0x168c56a884f04e2 0x19c405b83dd1042 0x319c33180af0cd6))))) (q (q (q (q (w 0xa442c683f50b12 0x2be04184810de6 0x2ba03bcac500ed 0x5342b4831b0146) (w 0x3c00a805700ee 0x140c4ff40a38582 0x170c45c8496815f 0x5450d80a2816f)) (q (w 0x1c47540b9801e 0x88426482150306 0x17541b988f50502 0x268c5b2863b085a) (w 0x1dc05c853b016e 0x5416080a30a36 0x14fa003c00f00ae 0x1de003838f010e))) (q (q (w 0x1dc57b83eb11f1 0x39c6284007800e 0x1de24086f301c6 0x3a043c05701d5) (w 0x68c01f407780ee 0x1c02b808700ee 0x28e2538a2880ef 0x2b246648b4903f1)) (q (w 0x1fc055874e816f 0x53414880b70082 0x1c02b85c5104a 0x106007801500ee) (w 0x11dc08685c308a5 0x22c137803480ff 0xd640587a70eba 0xd403f80e70299)))) (q (q (q (w 0x120400986f30f26 0x5400787e10ffe 0x10403b800700ae 0x1dc00a800f009a) (w 0x4e0e6803e800f 0x21a003c057000e 0x1c00780150462 0x1c02b8012800f)) (q (w 0x249a003c00f09d6 0x7b408b400f8002 0x5600384f08027 0x48c64b80db103d) (w 0x6242a540358002 0x1063c680e30f12 0x33f422f80ef0e15 0x179400a827509fe))) (q (q (w 0x195433586ff0ce2 0x38c3a186af18ce 0x15e0038035003e 0x203c08c831d1ac5) (w 0x7c0208057100a 0x195401a81c101c6 0xd6003800118ce 0x1e3437380c70095)) (q (w 0x13e40008c97103e 0x15b451e4041806a 0x1bfc071854b19fa 0x12e38c89650cd6) (w 0x29842b28bb90bed 0x1ea202bc08f12d2 0x1454076407781ee 0x117c67e80dd0e16))))))) (q (q (q (q (q (q (w 0x1d0c357866b0dfe 0x195411c82650402 0x24d418082ff18ce 0x4c1ee866b0ce2) (w 0x195407184f90bca 0x1ff203fc01f18ce 0x10c430808517fa 0x182c30e853906f2)) (q (w 0x1e9440482ff0602 0x80410389350087 0x9d413281dd1116 0x8e4025807f0826) (w 0x1c64338865512ca 0xd4000866b18ce 0x1c020801f002a 0xfac19e84408097))) (q (q (w 0xa241458b6d0da6 0x38c18e826f12f2 0x1fe633861910ba 0xddc30580770cf9) (w 0x80417f830100ef 0x22cc32d808100f6 0x15c3ed807f052e 0x332c38586af0b32)) (q (w 0x191c0ee87390e86 0x20140ca881f0f1a 0x38c00f804b0f42 0x400380410042) (w 0xd600a803509f2 0x28f42a0846f1449 0x1c644b28c97102e 0x1060038035002a)))) (q (q (q (w 0x7bc1458243063d 0xeac51282fd12f2 0x18644b28a3d0a82 0x319c38c87990ce2) (w 0x10400f82390cd6 0x5400385e5006a 0x1d12020c0eb006b 0x222025c30509ca)) (q (w 0xf41ab809501d2 0x11241e08c550016 0x81c40a8ca700de 0x1de4132807d1ac6) (w 0x20840f48c2f0c0e 0x1954009801f0472 0x774003803518ce 0x76c05481d5039a))) (q (q (w 0x81c16340358082 0xd5c23180e900af 0x25c117800b007a 0x9c40ca86b3028e) (w 0x353401d897d04de 0xd41828d390096 0x8e40e081db0152 0x198c3358709003e)) (q (w 0x1040038c670c32 0xf607f8056806b 0x762bf801d10fd 0x7200dc4bb0035) (w 0x1c276401d811e 0x1046328c768083 0xbf4513826d0c42 0x12e00a803518fe))))) (q (q (q (q (w 0xc0c3b880c11aa5 0x1040b9857d0a82 0x12c05081b3029a 0x31fc4b2826d002a) (w 0xd40038719144e 0x2e2c17f84628097 0x1f7c3d48a5f0102 0x7840a6801d1876)) (q (w 0x30c43d288090012 0x9bc13688130582 0x15e139873d04e2 0x13fc618892b013e) (w 0x33b440c80690582 0x198c32a866b0ce2 0x1c0258c670c32 0xbf40b1407d806a))) (q (q (w 0xd400a8c7f144e 0x27243bb407d80fa 0x462025c04b00fa 0x9cc00e83270e66) (w 0x840e0865b04da 0x335c005407d81c6 0x31dc224836f069a 0xc9c3a9806f10fe)) (q (w 0x18846b1888b113e 0x70403e82fd063a 0x1a40418c670caa 0x1c025801f006a) (w 0x46403f87d68103 0x1bfc07181c101ba 0x23440f7865b0cd6 0x1fe00f80e308be)))) (q (q (q (w 0x4403d820100ed 0x1e7440087d700ef 0xbfc6b1888b1166 0x38c03f831d0602) (w 0x7c11c8c670caa 0xc746b1883680ff 0x20c03f807d0102 0x1d0c63386af0caa)) (q (w 0x7c03480350ad6 0x110203ec0070096 0x2db436983eb06ca 0x19ac37f845f19fa) (w 0x9bc0f782890516 0x7c071865b11a2 0x31dc456896e80ff 0x15ac03f82fd0c42))) (q (q (w 0x7c27c871912ca 0xf4c1bc87988103 0x1fa043c08f010b 0x1da03fc4f90ad6) (w 0x222c459876d0ec2 0xc74180830305fe 0x33e40438d0f00fe 0x1f411c80830102)) (q (w 0x1abc00f80e300d2 0xd463386550e86 0x24aa03bc0070096 0xb0427f8c3100ae) (w 0x319c30c86630caa 0x15e0038ced006a 0x296200dc01b0091 0x239453083390b6a)))))) (q (q (q (q (q (w 0x174123404998ca 0x2d0c23187dd0a82 0x80456e80430622 0x7f4037801100f6) (w 0x9b413f888b1166 0x20c00d87df0092 0x76c0ee80a900ae 0x20246768a490826)) (q (w 0x195430c896500ee 0x7c63387190e36 0xbac00382c10096 0x4603480350002) (w 0x6e01a87030081 0x20c06a40438022 0x198c01a82eb142a 0x10c071801118ce))) (q (q (w 0x2d9455e404b8522 0x16bc46f80cf0666 0x10c020851b0096 0x35a008c0350022) (w 0x121464c40438002 0xbfc13886110df6 0x289c3d3880b0602 0xd42b58ad10642)) (q (w 0x1bfc338804109f2 0x5403a80110cd6 0x56008866b0ce2 0x80442e821f1165) (w 0x18441978b2e8097 0x196c145826f0302 0xcbc2d5405791a2 0x184436a86fb0a32)))) (q (q (q (w 0x12c02b830105fe 0x202c3f88cfd0b9e 0x8e433586ff0f4e 0x11401e84628097) (w 0x9c46a6803b007b 0x12c69c830504de 0x13e42b58239007e 0x19ac38480010082)) (q (w 0xd463386190cc6 0x7c07180210022 0x353201dc015000e 0xc141378271007a) (w 0x20244138ced1a72 0x1864331801f0076 0x38c003801118ce 0x318c51e4011802a))) (q (q (w 0x6e00d8010802b 0x7c38c89650029 0x10400380350036 0x102409e40078022) (w 0x5601580cc8023 0x6e00380330495 0x6c18c80010245 0x400a8790803f)) (q (w 0xc6400d801f002b 0x1ac476401f8036 0x89c0a68c03000a 0x1df43a186c30f22) (w 0x16000801f000e 0x1404686e70e49 0x1c3be8791019a 0x2bf429b40058002))))) (q (q (q (q (w 0x2d3401ac9f306f2 0x7c066871912ca 0x8e4003877d0f22 0xee00080050f16) (w 0xec037808d02f9 0x319c32a80cd000a 0x4003877d0f22 0x6fc0f0823c800b)) (q (w 0x1d8a01dc00716ea 0x19c4003803b0d12 0x2dfc4e3403b8cd6 0x7c01d866b0f76) (w 0x76201dc007000a 0x2d41338269046e 0x2c13982ff0602 0x23c04887290642))) (q (q (w 0x19c432a803b00de 0x1ec4002866b18ce 0x7201dc0070f66 0x240f08a2704da) (w 0x217c35d87bc803b 0x231c065403d8e52 0xf443680fd003a 0x7637e866b0ce2)) (q (w 0x7461480350f69 0x1c6401d89650dfa 0xc64002801f000e 0x540194005800a) (w 0xa6a00ac007000a 0x1400a801d800e 0x561828510800b 0x4ac589879311da)))) (q (q (q (w 0x4fc4a7401f9336 0x222425084d10ebe 0x5740a283f105be 0x7c0a683c10aa6) (w 0x266c64b878d02e6 0x1e4427c877b0a62 0xf8a00fc001000a 0x278c28887850942)) (q (w 0x5cc00f8793060a 0x400287911336 0x14740bc88ec806b 0x1e4c5a083050a22) (w 0x1e3400f803502e6 0x1e44002899b192e 0x7e00080070efa 0x8e443283790a71))) (q (q (w 0x6cc0528792806b 0x1c644b28035029a 0x140b9801f0f16 0xa00fc0010f22) (w 0x1bc3128267046e 0xcec00b83d50202 0x643c28bf51442 0x5cc604800b016a)) (q (w 0x282c0158bdd0252 0x38c3bd87911a56 0x1abc13a80051336 0x7c63386550e86) (w 0x5e00080070efa 0xd650580270215 0x3c18284d31181 0x1e1401a879311da)))))))) (q (q (q (q (q (q (w 0x2f74108818f02e6 0x1c3be8d2b1416 0x266c00f80e30f22 0x400b878d000a) (w 0x8e40378084801f 0x19543c682750436 0x3c00bc78b18ce 0x2b745da40358002)) (q (w 0x259401384f10092 0x2f74505878b0e32 0xee00784f0804f 0x1440058c1100a5) (w 0x195c1388748807b 0x132c5d582a90a92 0xec01e878511da 0x35341448147017a))) (q (q (w 0x9c3c98305109e 0x146958a0b0056 0x19ac33882390f0e 0x1df400f800f0f16) (w 0x3e01a8001000e 0x3a00fc0070495 0x7e00f80278632 0x16c3de84a10029)) (q (w 0x3c049839302ba 0x1c3dd800502e6 0x161c38a8320802b 0x253c072859905fa) (w 0x12a43de84a10ec6 0x1ebc4f182df07e2 0x5ec293814d002a 0x1e5429884f90782)))) (q (q (q (w 0x1c3dd800502e6 0x9c00f800509d6 0x2e546168870802b 0x1ef4028800b0fde) (w 0x29c48880df0f5e 0x5343db84a112ca 0x149c64b80990e32 0x1ec427c83c102f6)) (q (w 0x1eec0028173001e 0x5b424d401f800e 0x9e028800b0822 0x1ebc4f180a10f79) (w 0x2642508911004e 0x1c3dd8173001e 0x30a43da8005003e 0x3c18c8015000e))) (q (q (w 0x16003800f0536 0x2c0a007c2570235 0x128404e884b0a76 0x2a4c56684591ad6) (w 0xb742778c970f9a 0x2b200ac0050636 0x132457b853f0466 0x25ec0a3816911d2)) (q (w 0x2c14e84110022 0x1441c9805b0166 0x422008c0050052 0x1c200fcac50efe) (w 0xc6c2778011001e 0xe4c0624011802a 0x9e17180c2802b 0x1e34015c0bf0ff1))))) (q (q (q (q (w 0x5464b87a1100a 0x44002831b0052 0x116405789a6802b 0xe4c02d84a11ad6) (w 0x44002831b0052 0x540074035802a 0x13ac00a8071006a 0x2bfc19c400f8022)) (q (w 0x3646868037061a 0x302400581070d82 0x282c01081c10052 0x4669582e317ba) (w 0xa402880190015 0x1418d80111416 0x164572823a802b 0x1401384bf16c6))) (q (q (w 0x9e0e6800e8033 0x16841d5815f00bd 0x132c4db8bab150a 0x9c3c3878d11da) (w 0xfc400c81e9060a 0x34ac07185310782 0xc6c0088bdd1416 0x3c00a8c51000a)) (q (w 0x1418d801109d6 0xa40da400f801e 0x3c276401580a2 0x5600a80048033) (w 0x5464b88050055 0x5663386550026 0xbc5e980510165 0x4c00a8c97102e)))) (q (q (q (w 0xa40038c670caa 0xc6c0078019000a 0xa7420885928027 0x5601480510016) (w 0x290c565850302e9 0x164c42982cb03fa 0x562d78b4b002a 0x4e0e680130245)) (q (w 0x3e009800f002d 0x13c41e088251161 0x1c0c00240138b8a 0x22c200bc00f09de) (w 0x3c00cc3c105b6 0xe7a013c4ed000a 0xc6c002836b0726 0xb8c2f1402b801e))) (q (q (w 0x5340db83070426 0x1bc074801f07aa 0xa46998d230c6e 0x1d0c30b80270636) (w 0x19ac3388ad1000a 0x5c00782db0056 0x19c594401789da 0xa7420885970b62)) (q (w 0xa4028800b0652 0x2d642128a068017 0x146c02a80151486 0x5a00ac00b0b8a) (w 0x5e002800f0e06 0x7e00b802701ad 0x4c013c04d0f25 0x1e1405187928027)))))) (q (q (q (q (q (w 0x4c4cd800b002a 0xc6c0028017003e 0x53c4fb400b801e 0x2d543cc854106f2) (w 0x840088c830472 0x19457581a08023 0x2d9405b81fd057e 0x8c423d8cc918be)) (q (w 0xb8c5ed80110a36 0xc6c6958a0b17ba 0x2c0e08005001e 0x1c64b8ada8017) (w 0x64002400f8016 0x932008c007026a 0x212c03083210a82 0x13b4106851b16ca))) (q (q (w 0x141e0806d02f6 0x4d400387b51852 0xc6400780070022 0x1c005829b0016) (w 0x1c027877c800b 0xe444a400b800a 0x6a005c0050016 0x742005c00b0632)) (q (w 0x2c359800b000a 0x2c52005c00b003a 0x32245c48305022a 0xc44408cda801f) (w 0x2c40fe802315da 0x5045da8883070a 0x2c066802d021e 0x1c000877d0f22)))) (q (q (q (w 0x2c07284f08023 0xf6c00787930206 0x1e4433586710e12 0x143c087870ef6) (w 0x43be80110422 0x122007c00b000e 0x2c38c89651786 0x440078043182a)) (q (w 0x1d5430d400f8002 0x463c88a2704da 0x3e000800b001e 0x2c00781e50021) (w 0x3e00088b50002 0x400789c90ebd 0xc7402388e2801f 0x8dc03d82670962))) (q (q (w 0x2ec08086250006 0x2824357865519ea 0x38c003874318ce 0x1e44066845f001a) (w 0x1e043bd80070efa 0x1e2400780e3000a 0x3c69581290002 0x2c01284f08007)) (q (w 0x36000879101c6 0x2f413782710cad 0x23446a681f10552 0x190410e88b28023) (w 0x4418082ff063a 0x319c32a870b10ba 0x117c0068c150472 0x1e1c3bd8791000e))))) (q (q (q (q (w 0x3c00084f901c6 0x1402740018006 0x291446284ae8007 0x160413e84a10ae6) (w 0x3540fd8acb0abe 0x35c000800b000a 0x1e041ef872509de 0x14001871911ae)) (q (w 0x2c11880d4801b 0x4006800b004e 0x1940d040038006 0x2bcc5648aeb01c2) (w 0xb8c23d8cc91542 0xcc0e08d2b1416 0x26c28d80070006 0x36000800b09de))) (q (q (w 0x16cc031821103f9 0xb8c2338078801f 0x2c2c38d88590682 0x34ac0078d1b000a) (w 0x3450580070066 0x2c0e0800117ba 0x3c276800301c6 0x2f740068a0b1a56)) (q (w 0x400181c10066 0x271a000c00b000e 0x1eec335800b118e 0x245bc4003800e) (w 0x1eac4e487630006 0xc640008005000e 0x4003829b0002 0xae45a48b3c8007)))) (q (q (q (w 0x1c0bd8cc913fa 0x146c66482510016 0x5ec005800309de 0x260008319000e) (w 0xc00385f50271 0x2962006c00b0012 0x1b6c3de85af0976 0x1ed4019871b190a)) (q (w 0x1c0048003001a 0x2a4c64e8896801b 0x32143de855300e6 0x2c00380330ad6) (w 0x1e62001c0030012 0x143d587b506fa 0x1ebc0018c29000e 0x1c5d08007001a))) (w 0x10632 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h28 h29 h32 h40 h48 h55 h59 h61 h95 h97 h112 h113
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
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z922 23),Z2093,(R Z3229 u128 128)⟩,⟨(R u23 Z319 23),(R (R Z1229 u87 87) u96 96),(R Z2275 u112 112),Z3633⟩,⟨Z533,(R u32 (R u29 Z1502 29) 32),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3860⟩,⟨Z698,Z1872,(R (R Z2911 u104 104) u128 128),Z3969⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u34 Z2131 34),Z3422⟩,⟨Z380,(R (R Z1283 u81 81) u93 93),Z2329,Z3696⟩,⟨Z559,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2681,Z3895⟩,⟨Z723,(R Z1903 u97 97),Z2971,Z4009⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1087 18),(R Z2191 u59 59),Z3495⟩,⟨(R u65 Z437 65),Z1341,(R Z2376 u112 112),Z3760⟩,⟨Z615,Z1763,Z2753,Z3918⟩,⟨Z777,Z1958,(R Z3015 u114 114),Z4081⟩⟩,⟨⟨Z277,(R u23 Z1135 23),(R u48 Z2230 48),Z3577⟩,⟨Z497,Z1429,(R u48 (R u40 Z2446 40) 48),Z3813⟩,⟨Z640,Z1799,Z2795,Z3941⟩,⟨Z805,(R u48 (R u40 Z2025 40) 48),(R Z3121 u123 123),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z935 23),Z2100,Z3319⟩,⟨Z330,Z1235,(R Z2297 u61 61),Z3642⟩,⟨Z542,(R u29 Z1510 29),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨Z704,Z1880,(R (R (R Z2934 u49 49) u59 59) u61 61),Z3975⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1009 82),(R u98 Z2151 98),Z3446⟩,⟨Z400,(R u18 Z1297 18),(R u48 Z2333 48),Z3716⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),Z2692,Z3901⟩,⟨Z735,(R u34 Z1910 34),Z2989,Z4036⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1103 82),Z2198,Z3505⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R Z2381 u112 112),Z3784⟩,⟨(R u29 Z621 29),Z1777,Z2762,Z3926⟩,⟨(R u48 Z784 48),(R Z1984 u55 55),Z3085,Z4095⟩⟩,⟨⟨Z293,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u48 Z2240 48),Z3594⟩,⟨Z512,(R Z1441 u96 96),(R (R u48 Z2458 48) u64 64),Z3826⟩,⟨Z651,(R u40 (R u34 Z1811 34) 40),(R Z2805 u114 114),Z3950⟩,⟨(R (R Z827 u96 96) u112 112),(R u40 Z2034 40),(R (R Z3198 u61 61) u64 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,Z2109,Z3328⟩,⟨Z341,(R u29 Z1248 29),Z2307,Z3665⟩,⟨Z547,Z1545,Z2655,Z3879⟩,⟨Z710,Z1887,(R u113 Z2947 113),Z3979⟩⟩,⟨⟨Z175,Z1021,(R u98 Z2158 98),Z3463⟩,⟨(R Z404 u104 104),(R u82 Z1322 82),Z2354,Z3724⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),Z2700,Z3908⟩,⟨(R Z750 u31 31),(R u40 (R u34 Z1918 34) 40),Z2994,Z4042⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1114 82),(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨(R u65 Z452 65),(R u95 Z1373 95),(R u63 (R u48 Z2392 48) 63),Z3792⟩,⟨(R u29 Z628 29),Z1781,Z2779,Z3932⟩,⟨(R u48 Z790 48),(R (R Z2007 u104 104) u119 119),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4103⟩⟩,⟨⟨Z302,(R u32 (R u23 Z1187 23) 32),Z2253,Z3614⟩,⟨Z522,(R u29 Z1455 29),(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),Z3835⟩,⟨(R Z665 u93 93),(R u98 Z1839 98),(R u40 Z2878 40),Z3956⟩,⟨(R u18 Z891 18),Z2076,Z3220,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R Z2115 u97 97),Z3339⟩,⟨(R Z350 u87 87),Z1265,(R Z2324 u111 111),Z3686⟩,⟨Z554,(R u127 (R u95 Z1598 95) 127),Z2670,Z3883⟩,⟨Z719,Z1898,Z2965,Z3995⟩⟩,⟨⟨(R Z190 u66 66),(R u29 (R u23 Z1038 23) 29),Z2166,Z3488⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),Z2364,Z3745⟩,⟨Z607,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2726 u49 49) u55 55) u61 61),Z3914⟩,⟨(R u95 Z762 95),(R u98 Z1948 98),Z3003,Z4047⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),Z2223,Z3560⟩,⟨Z486,(R Z1391 u123 123),(R u63 Z2399 63),Z3803⟩,⟨Z633,Z1792,Z2787,Z3937⟩,⟨(R u48 Z795 48),(R u48 (R u40 Z2013 40) 48),Z3117,Z4109⟩⟩,⟨⟨Z315,(R u32 Z1199 32),Z2265,Z3618⟩,⟨Z529,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2594,Z3848⟩,⟨(R Z670 u93 93),Z1852,(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R u82 Z907 82),Z2086,(R (R Z3225 u125 125) u128 128),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z924 23),Z2094,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u23 Z320 23),(R (R Z1230 u87 87) u96 96),Z2276,Z3635⟩,⟨Z534,(R u32 (R u29 Z1503 29) 32),(R u113 Z2623 113),Z3861⟩,⟨Z701,Z1874,Z2912,Z3970⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u34 Z2134 34),Z3424⟩,⟨Z382,(R (R Z1286 u81 81) u93 93),(R u48 Z2330 48),Z3697⟩,⟨Z560,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2682,Z3896⟩,⟨Z724,(R Z1904 u97 97),Z2972,Z4011⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1089 18),(R Z2193 u59 59),Z3496⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2377 u112 112),Z3762⟩,⟨Z616,Z1765,Z2755,Z3919⟩,⟨(R u32 Z780 32),(R u40 Z1959 40),(R Z3016 u114 114),Z4083⟩⟩,⟨⟨Z287,(R u23 Z1141 23),Z2233,Z3579⟩,⟨Z498,Z1430,(R u48 Z2448 48),Z3816⟩,⟨Z645,(R u40 (R u34 Z1800 34) 40),Z2799,Z3944⟩,⟨Z808,(R u48 (R u40 Z2026 40) 48),(R (R Z3122 u123 123) u128 128),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4151,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u23 Z936 23),Z2102,Z3323⟩,⟨Z331,(R u29 Z1236 29),(R Z2299 u61 61),Z3644⟩,⟨Z543,(R u32 Z1513 32),Z2647,Z3874⟩,⟨Z705,Z1881,(R (R Z2935 u59 59) u61 61),Z3976⟩⟩,⟨⟨Z139,(R u82 Z1010 82),(R u98 Z2152 98),Z3452⟩,⟨(R Z401 u104 104),(R u18 Z1306 18),(R u48 Z2341 48),Z3718⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R Z2696 u114 114),Z3904⟩,⟨(R Z747 u31 31),(R u34 Z1911 34),Z2990,Z4038⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1107 82),Z2200,Z3531⟩,⟨(R u65 Z447 65),(R u95 Z1368 95),(R u63 (R u48 Z2385 48) 63),Z3787⟩,⟨Z622,Z1778,Z2767,Z3928⟩,⟨(R u32 Z785 32),Z1997,(R (R Z3092 u59 59) u64 64),Z4097⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2241 48),Z3595⟩,⟨Z513,(R Z1442 u96 96),(R u113 Z2525 113),Z3829⟩,⟨Z653,(R u98 Z1827 98),Z2859,Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,(R (R Z3199 u61 61) u64 64),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,Z963,(R Z2111 u97 97),Z3333⟩,⟨Z344,(R u29 Z1254 29),Z2309,Z3668⟩,⟨Z548,Z1546,Z2656,Z3880⟩,⟨Z715,Z1892,Z2948,Z3980⟩⟩,⟨⟨Z176,Z1023,(R u98 Z2160 98),Z3464⟩,⟨(R Z405 u104 104),(R u82 Z1323 82),Z2361,Z3733⟩,⟨Z600,(R u98 Z1735 98),(R (R (R Z2721 u49 49) u55 55) u61 61),Z3910⟩,⟨(R u95 Z753 95),(R u98 Z1936 98),Z2995,Z4044⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z455,Z1375,(R u63 Z2394 63),Z3794⟩,⟨(R u29 Z630 29),Z1789,Z2781,Z3934⟩,⟨(R u32 Z791 32),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3111,Z4104⟩⟩,⟨⟨(R u23 Z308 23),(R u32 (R u23 Z1190 23) 32),Z2257,Z3615⟩,⟨Z524,(R u29 Z1464 29),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R Z667 u93 93),(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z3957⟩,⟨(R u18 Z894 18),Z2077,Z3222,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4161,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),(R u34 Z2119 34),Z3341⟩,⟨(R Z351 u87 87),Z1271,(R (R Z2325 u111 111) u125 125),Z3689⟩,⟨Z556,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2678,Z3884⟩,⟨Z720,(R Z1899 u97 97),Z2966,Z3997⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1070 u81 81) u87 87) u93 93),Z2170,Z3489⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),Z2365,Z3756⟩,⟨Z612,Z1746,(R u113 Z2732 113),Z3915⟩,⟨(R u95 Z764 95),(R u98 Z1949 98),Z3004,Z4048⟩⟩,⟨⟨Z244,Z1126,(R u48 Z2224 48),Z3572⟩,⟨Z488,Z1423,(R u63 Z2401 63),Z3806⟩,⟨(R u29 Z634 29),(R Z1794 u97 97),Z2788,Z3938⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 (R u40 Z2016 40) 48),(R (R Z3118 u123 123) u128 128),Z4110⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1200 32),Z2269,Z3619⟩,⟨Z530,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3849⟩,⟨Z671,Z1854,(R (R Z2908 u104 104) u119 119),Z3961⟩,⟨(R u82 Z910 82),Z2088,(R (R Z3226 u125 125) u128 128),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,Z2096,Z3317⟩,⟨Z322,(R (R Z1232 u87 87) u96 96),Z2283,Z3639⟩,⟨Z539,(R u32 (R u29 Z1504 29) 32),(R u113 Z2624 113),Z3866⟩,⟨Z702,Z1875,Z2922,Z3971⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z2145 98),Z3427⟩,⟨Z385,Z1288,(R u48 Z2331 48),Z3704⟩,⟨Z562,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2690,Z3897⟩,⟨Z726,Z1905,Z2977,Z4013⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1094 18),(R Z2195 u59 59),Z3498⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2378 u112 112),Z3763⟩,⟨Z617,Z1766,Z2756,Z3920⟩,⟨(R u48 Z781 48),(R u40 Z1962 40),(R Z3017 u114 114),Z4091⟩⟩,⟨⟨Z288,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u48 Z2235 48),Z3589⟩,⟨(R Z509 u66 66),Z1436,(R u48 (R u40 Z2450 40) 48),Z3817⟩,⟨Z646,(R u34 Z1802 34),(R Z2802 u114 114),Z3947⟩,⟨Z814,(R u48 (R u40 Z2028 40) 48),Z3177,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,Z941,Z2103,Z3325⟩,⟨Z333,(R u29 Z1242 29),(R Z2300 u61 61),Z3651⟩,⟨Z545,(R u32 Z1515 32),Z2652,Z3875⟩,⟨Z706,Z1882,(R (R (R Z2938 u49 49) u59 59) u61 61),Z3977⟩⟩,⟨⟨Z172,(R u82 Z1011 82),(R u98 Z2154 98),Z3460⟩,⟨(R Z402 u104 104),(R u82 Z1316 82),(R u48 Z2343 48),Z3719⟩,⟨Z597,(R u34 Z1719 34),(R Z2697 u114 114),Z3906⟩,⟨(R Z748 u31 31),(R u40 (R u34 Z1916 34) 40),Z2991,Z4039⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1109 82),Z2205,Z3536⟩,⟨(R u65 Z449 65),Z1370,(R u63 (R u48 Z2388 48) 63),Z3789⟩,⟨(R u29 Z624 29),Z1779,Z2768,Z3929⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4099⟩⟩,⟨⟨(R Z298 u66 66),Z1182,(R u48 Z2242 48),Z3596⟩,⟨Z518,(R u29 Z1452 29),(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),Z3830⟩,⟨Z657,(R u98 Z1828 98),(R u40 Z2871 40),Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,(R (R Z3200 u61 61) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z964 u81 81) u87 87),(R Z2112 u97 97),Z3335⟩,⟨(R Z347 u87 87),Z1259,Z2320,Z3670⟩,⟨Z550,(R (R Z1547 u93 93) u96 96),Z2664,Z3881⟩,⟨Z716,Z1893,(R u113 Z2958 113),Z3983⟩⟩,⟨⟨Z184,(R u29 (R u23 Z1025 23) 29),(R u98 Z2161 98),Z3465⟩,⟨Z406,(R u82 Z1325 82),Z2362,Z3735⟩,⟨Z601,(R u98 Z1736 98),(R (R (R Z2722 u49 49) u55 55) u61 61),Z3912⟩,⟨(R u95 Z756 95),(R u98 Z1937 98),Z2997,Z4045⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1119 82),(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨Z460,(R u95 Z1379 95),(R u63 Z2396 63),Z3800⟩,⟨Z631,Z1790,Z2782,Z3935⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3112,Z4106⟩⟩,⟨⟨(R u23 Z310 23),(R u32 (R u23 Z1191 23) 32),Z2258,Z3616⟩,⟨Z525,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R Z668 u93 93),(R u98 Z1841 98),Z2898,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),Z2080,Z3223,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4162,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z974 18),(R u34 Z2122 34),Z3382⟩,⟨(R Z352 u87 87),Z1277,(R (R Z2326 u111 111) u125 125),Z3690⟩,⟨Z557,(R u32 Z1620 32),Z2679,Z3885⟩,⟨Z721,(R Z1900 u97 97),Z2968,Z4005⟩⟩,⟨⟨Z194,(R (R (R Z1071 u81 81) u87 87) u93 93),Z2174,Z3491⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2374,Z3758⟩,⟨Z613,Z1751,(R u113 Z2745 113),Z3916⟩,⟨(R u95 Z767 95),(R u98 Z1950 98),Z3007,Z4049⟩⟩,⟨⟨Z247,(R u23 Z1130 23),(R u48 Z2228 48),Z3574⟩,⟨Z491,Z1424,(R u63 Z2402 63),Z3808⟩,⟨(R u29 Z637 29),(R Z1795 u97 97),Z2793,Z3939⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 (R u40 Z2019 40) 48),(R (R Z3119 u123 123) u128 128),Z4111⟩⟩,⟨⟨(R u23 Z317 23),Z1224,(R Z2270 u112 112),Z3620⟩,⟨Z531,Z1500,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3854⟩,⟨Z694,Z1866,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3964⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2089,(R (R Z3227 u125 125) u128 128),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z934 23),Z2097,Z3318⟩,⟨Z328,(R (R Z1233 u87 87) u96 96),Z2294,Z3641⟩,⟨Z541,(R u29 Z1507 29),Z2630,Z3868⟩,⟨Z703,Z1877,(R (R (R Z2933 u49 49) u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u98 Z2148 98),Z3428⟩,⟨Z391,(R u18 Z1293 18),(R u48 Z2332 48),Z3706⟩,⟨Z564,(R u34 (R u1 Z1663 1) 34),Z2691,Z3898⟩,⟨Z729,(R u40 (R u34 Z1906 34) 40),Z2978,Z4015⟩⟩,⟨⟨(R u1 Z212 1),Z1100,(R Z2196 u59 59),Z3500⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2379 u112 112),Z3764⟩,⟨Z618,Z1769,Z2761,Z3923⟩,⟨(R u32 Z783 32),(R u40 Z1965 40),Z3071,Z4093⟩⟩,⟨⟨Z289,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2236 48),Z3591⟩,⟨(R Z510 u66 66),Z1440,(R u48 (R u40 Z2453 40) 48),Z3823⟩,⟨Z648,(R u40 (R u34 Z1810 34) 40),(R Z2804 u114 114),Z3949⟩,⟨(R (R Z826 u96 96) u112 112),(R u48 (R u40 Z2031 40) 48),Z3196,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,Z951,Z2106,Z3327⟩,⟨Z335,(R u29 Z1247 29),(R Z2302 u61 61),Z3661⟩,⟨Z546,(R u32 Z1516 32),Z2654,Z3876⟩,⟨Z707,Z1886,(R u113 Z2946 113),Z3978⟩⟩,⟨⟨Z173,(R u82 Z1012 82),(R u98 Z2157 98),Z3462⟩,⟨(R Z403 u104 104),(R u82 Z1319 82),(R u48 Z2345 48),Z3722⟩,⟨Z598,(R u34 Z1720 34),(R Z2699 u114 114),Z3907⟩,⟨(R Z749 u31 31),(R u40 (R u34 Z1917 34) 40),Z2992,Z4040⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1113 82),Z2211,Z3538⟩,⟨(R u65 Z450 65),(R u95 Z1372 95),(R u63 (R u48 Z2390 48) 63),Z3791⟩,⟨Z625,Z1780,Z2776,Z3930⟩,⟨(R u32 Z789 32),(R (R Z2006 u104 104) u111 111),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4101⟩⟩,⟨⟨Z300,(R u32 (R u23 Z1184 23) 32),Z2252,Z3613⟩,⟨Z519,(R u29 Z1453 29),(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),Z3833⟩,⟨Z659,(R u98 Z1829 98),(R u40 Z2875 40),Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),Z2070,(R (R Z3201 u61 61) u64 64),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z966 u81 81) u87 87),(R Z2114 u97 97),Z3337⟩,⟨(R Z349 u87 87),Z1264,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z551,(R (R Z1548 u93 93) u96 96),Z2665,Z3882⟩,⟨Z718,Z1894,(R (R Z2961 u123 123) u125 125),Z3993⟩⟩,⟨⟨Z185,(R u29 (R u23 Z1037 23) 29),(R u98 Z2163 98),Z3467⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),Z2363,Z3739⟩,⟨Z606,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R u95 Z758 95),(R u98 Z1938 98),Z2998,Z4046⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z472,(R u95 Z1384 95),(R u63 Z2398 63),Z3801⟩,⟨(R u29 Z632 29),Z1791,Z2783,Z3936⟩,⟨(R u32 Z794 32),(R (R Z2010 u111 111) u119 119),Z3113,Z4108⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1197 32),Z2259,Z3617⟩,⟨Z528,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨(R Z669 u93 93),(R Z1850 u104 104),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3959⟩,⟨(R u82 Z906 82),Z2083,(R (R Z3224 u125 125) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R u34 Z2125 34),Z3384⟩,⟨Z353,(R (R Z1282 u81 81) u93 93),(R (R Z2328 u111 111) u125 125),Z3691⟩,⟨Z558,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2680,Z3886⟩,⟨Z722,(R Z1901 u97 97),Z2969,Z4007⟩⟩,⟨⟨(R u1 Z205 1),Z1076,Z2185,Z3493⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),Z2375,Z3759⟩,⟨Z614,Z1754,(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨(R Z772 u111 111),(R Z1955 u104 104),Z3010,Z4079⟩⟩,⟨⟨Z275,(R u23 Z1132 23),(R u48 Z2229 48),Z3575⟩,⟨Z492,Z1428,(R u48 (R u40 Z2444 40) 48),Z3809⟩,⟨(R u29 Z638 29),(R Z1796 u97 97),Z2794,Z3940⟩,⟨Z804,(R u48 (R u40 Z2020 40) 48),(R (R Z3120 u123 123) u128 128),Z4112⟩⟩,⟨⟨Z318,Z1227,(R Z2271 u112 112),Z3632⟩,⟨Z532,(R u32 (R u29 Z1501 29) 32),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z695,Z1867,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3967⟩,⟨Z917,Z2091,(R Z3228 u125 125),Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
