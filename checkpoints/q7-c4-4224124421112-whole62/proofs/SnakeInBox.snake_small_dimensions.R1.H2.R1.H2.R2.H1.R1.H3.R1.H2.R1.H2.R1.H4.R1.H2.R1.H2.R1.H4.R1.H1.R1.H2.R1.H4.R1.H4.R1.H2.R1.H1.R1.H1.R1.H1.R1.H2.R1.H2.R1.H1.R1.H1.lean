import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2568235 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 113261375242286) (lf 141838208024582) (lf 141838208024582)) (lf 1450033) (lf 14832738507) (lf 134156727894194)) (node (node (lf 5570256915) (lf 1982578) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 14564368533) (lf 3162371)) (node (lf 12550627475) (lf 11584834534455803985946) (lf 1135028616360984732) (lf 3342661)) (node (lf 7046766631) (lf 1745097) (lf 130307900137643) (lf 3342709))) (node (node (node (lf 891803995751907463) (lf 131953610063926) (lf 891803995751907463) (lf 891803995751907463)) (lf 106114751783081) (lf 14027448523) (lf 136905641320629)) (node (node (lf 47830433718291) (lf 138554706460786) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957911) (lf 972895731106496662) (lf 3424537)) (node (lf 12684861595) (lf 68723839311931) (lf 57731273482279) (lf 3178841)) (node (lf 32438747504683) (lf 127008023044231) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 10403029131) (lf 1572928) (lf 10403029131) (lf 10403029131)) (lf 63225878454323) (lf 1080978823360086160) (lf 136905641238713)) (node (lf 12282159239) (lf 35737953542169) (lf 1117012018828214424) (lf 3309867)) (node (lf 105563586494608) (lf 103916399599773) (lf 62129454243913) (lf 3457383)) (node (lf 129205167022219) (lf 15638077641) (lf 1925295) (lf 128652524994576))) (node (node (node (lf 5301985297) (lf 119861129461846) (lf 5301985297) (lf 5301985297)) (lf 133603213598867) (lf 133605361344659) (lf 139104664395965)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 120960977551514) (lf 3440955)) (node (lf 100617059377319) (lf 4228341807) (lf 1080992019110232232) (lf 3375473)) (node (lf 15906250925) (lf 120410282221707) (lf 16175177905) (lf 100066027552796)))) (node (node (node (node (lf 9799024774) (lf 126455514972206) (lf 9799024774) (lf 9799024774)) (lf 62125695688745) (lf 15906513101) (lf 2007157)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 1761367) (lf 3285391)) (node (lf 14698373275) (lf 103916399583387) (lf 1576312102422495310) (lf 3359055)) (node (lf 11879653543) (lf 56630151028807) (lf 1941613) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 113262180548666) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 62127843434569) (lf 139104933028021)) (node (lf 47832446984211) (lf 101167352135846) (lf 66526426882073) (lf 3277083)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 1612345848116068390) (lf 3473755)) (node (lf 58827831894059) (lf 1035945575462789254) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 13624369291) (lf 133053792796736) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 63228026200147) (lf 136905573990584)) (node (lf 7896026202252887867526) (lf 66524816023577) (lf 12765570287955625001034) (lf 3457327)) (node (lf 1482925) (lf 139101174472877) (lf 66528037642313) (lf 3309929)) (node (lf 1053944578930204810) (lf 15638012041) (lf 1080992568866095278) (lf 138548129792016))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 1089973376486105234) (lf 1089990970819895442) (lf 139104597278908)) (node (lf 50029725442059) (lf 136902151184537) (lf 68725718556701) (lf 3277117)) (node (lf 127004935774343) (lf 96718788228421268288241712) (lf 59930565173323) (lf 3482023)) (node (lf 8707709976289488486540) (lf 1053962173398221003) (lf 1990771) (lf 117658213859356)))) (node (node (node (node (lf 581639) (lf 136351119769646) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 15906480269) (lf 68727329415221)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 31339772796967) (lf 12617996333166656798742) (lf 3416479)) (node (lf 1286173) (lf 103366643826842) (lf 194621209362531) (lf 3490127)) (node (lf 12416589993) (lf 12027664488512367419398) (lf 68726792478797) (lf 3187075))) (node (node (node (lf 900812294652559497) (lf 128655343566906) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855301943827497320616) (lf 114912858316945) (lf 1135043461982617780)) (node (lf 12282175639) (lf 1515577) (lf 136903762043093) (lf 3178789)) (node (lf 1286289) (lf 68723839311901) (lf 15638257863) (lf 3342687)) (node (lf 10994736874783114616842) (lf 5973352521) (lf 1135037413930401964) (lf 100065222246416))) (node (node (node (lf 95118293049483) (lf 119860592590926) (lf 95118293049483) (lf 95118293049483)) (lf 11289920815357093109778) (lf 63228026183699) (lf 2072701)) (node (lf 10330573028832560988180) (lf 136901614297269) (lf 12765570287405265141786) (lf 3359031)) (node (lf 56628003282983) (lf 9298023808194401697948) (lf 136905372803303) (lf 3441003)) (node (lf 4094009387) (lf 58829174317131) (lf 62129722695729) (lf 113259898847256))) (node (node (node (lf 5436219409) (lf 128657491050586) (lf 5436219409) (lf 5436219409)) (lf 4094074931) (lf 7852433491) (lf 778303)) (node (lf 10404368996933625331722) (lf 9150418326558640242840) (lf 121510733389981) (lf 3440961)) (node (lf 819750800968704134) (lf 11806492703664571351088) (lf 1630362445917470794) (lf 3391859)) (node (lf 3288719399) (lf 1053962173398212746) (lf 1666395641519816786) (lf 128653330300956)))) (node (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 5302214727) (lf 13724936101522781667380)) (node (node (lf 954848893111279762) (lf 133057014022256) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437260579666835947542) (lf 119311441649815) (lf 3547567)) (node (lf 10478164998020038606868) (lf 1548349) (lf 16242229475) (lf 3424599)) (node (lf 15637881001) (lf 118210990497927) (lf 13429788191944845393964) (lf 3416479))) (node (node (node (lf 614411) (lf 138550948364346) (lf 614411) (lf 614411)) (lf 8855301943827363070096) (lf 132505178579089) (lf 13872528070710125199416)) (node (lf 118209782161559) (lf 35737953558553) (lf 136903762043033) (lf 3326245)) (node (lf 1581201) (lf 106115557187765) (lf 15503777959) (lf 3342691)) (node (lf 102815948431499) (lf 14027399367) (lf 1974479) (lf 117657408552976))) (node (node (node (lf 3154255883) (lf 131955220676686) (lf 3154255883) (lf 3154255883)) (lf 133603213615283) (lf 133605361361107) (lf 14020102025498824769596)) (node (lf 14563877015) (lf 101717107875993) (lf 120410684874907) (lf 3506487)) (node (lf 56628003266567) (lf 4362592315) (lf 136905372803273) (lf 3178861)) (node (lf 12684992683) (lf 58829979607051) (lf 13577380161132188794928) (lf 128653061865496))) (node (node (node (lf 5570207763) (lf 138553095848026) (lf 5570207763) (lf 5570207763)) (lf 7852204085) (lf 14832804051) (lf 8658067521)) (node (lf 14698127515) (lf 33539064487979) (lf 1135028616763703500) (lf 3178821)) (node (lf 1035927981531652230) (lf 106115490054320) (lf 15906726115) (lf 3539315)) (node (lf 11879702699) (lf 6241787981) (lf 134706483716275) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 117659421818926) (lf 1138823) (lf 1138823)) (lf 35737416622125) (lf 15906480331) (lf 134156727763122)) (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 16443482325) (lf 3187075)) (node (lf 14698111123) (lf 11584834533905444192282) (lf 6376087639) (lf 3211591)) (node (lf 3825606697) (lf 1745101) (lf 15772442827) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 136351656640566) (lf 13745036271623) (lf 13745036271623)) (lf 97318524493969) (lf 114363102478534) (lf 139104664576213)) (node (node (lf 30238247673863) (lf 138555109113976) (lf 30238247673863) (lf 30238247673863)) (lf 101717107859607) (lf 118761685827734) (lf 3473689)) (node (lf 14832345243) (lf 33539064504349) (lf 56631493189671) (lf 3359067)) (node (lf 58827026571307) (lf 1035945575865450695) (lf 130307900154029) (lf 3408255))) (node (node (node (lf 11476770955) (lf 126456722931776) (lf 11476770955) (lf 11476770955)) (lf 63225475784723) (lf 1080978823225868432) (lf 136905641107641)) (node (lf 14429642887) (lf 66524816023605) (lf 1794139) (lf 3359023)) (node (lf 160532187676712) (lf 139100906021037) (lf 62129454243881) (lf 3506535)) (node (lf 837765199746654346) (lf 14027399305) (lf 1892559) (lf 131951059927056))) (node (node (node (lf 5301985291) (lf 1753174) (lf 5301985291) (lf 5301985291)) (lf 837769598330101906) (lf 1089990970954121427) (lf 139104127525053)) (node (lf 1269787) (lf 136901614280857) (lf 120410617757850) (lf 3473723)) (node (lf 96218610196615) (lf 4228309039) (lf 1117020816129196200) (lf 3408241)) (node (lf 12684992653) (lf 129207314800843) (lf 16175145169) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 128654538260526) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 14027432077) (lf 68727597867123)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 47834326425623) (lf 3293443)) (node (lf 120409073868947) (lf 102816351084699) (lf 1859683) (lf 3408207)) (node (lf 12416524455) (lf 56630687948871) (lf 68727060930667) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 119859250413626) (lf 110511187370119) (lf 110511187370119)) (lf 132503030833297) (lf 62127843434513) (lf 1135043461982863540)) (node (lf 47832446984199) (lf 101167352135830) (lf 66526426865689) (lf 3375389)) (node (lf 1269911) (lf 68723570860061) (lf 1612345298024710182) (lf 3490139)) (node (lf 58827026554891) (lf 1646665) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 13624500363) (lf 136352327729216) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 63227623530515) (lf 1121530463204868280)) (node (lf 31337759301641) (lf 66524279021593) (lf 12765570287955625000986) (lf 3522863)) (node (lf 12081004712) (lf 139101174472861) (lf 66528037642281) (lf 3342697)) (node (lf 1053944579064422538) (lf 8560262142083443769480) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 1140957193) (lf 138552827412566) (lf 1140957193) (lf 1140957193)) (lf 1089973376620322962) (lf 1089990970954113170) (lf 139104060407996)) (node (lf 50031738724379) (lf 136901614182553) (lf 139103053766869) (lf 3350935)) (node (lf 100617059360903) (lf 11806492703664705601592) (lf 59930565173291) (lf 3506545)) (node (lf 1433647) (lf 981897982156300426) (lf 64329148555315) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 8707854109071898132620) (lf 68727597867093)) (node (node (lf 15944596496403) (lf 133056611369066) (lf 15944596496403) (lf 15944596496403)) (lf 34638441930791) (lf 12617996332616565440534) (lf 3449251)) (node (lf 33537051025429) (lf 103366643761306) (lf 194621209395299) (lf 3342675)) (node (lf 11879653513) (lf 118211393167559) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 8855234388183685070992) (lf 132505178595529) (lf 2039929)) (node (lf 14429659287) (lf 35737953558581) (lf 119311441764505) (lf 3227941)) (node (lf 1581213) (lf 68723570810909) (lf 15638257831) (lf 3514795)) (node (lf 10994736881380184383498) (lf 7047094345) (lf 1135039063399170220) (lf 102264245534736))) (node (node (node (lf 774704907479523466) (lf 1687630) (lf 774704907479523466) (lf 774704907479523466)) (lf 102816619602099) (lf 12470404365078758055954) (lf 68727329366077)) (node (lf 10330573028832560988168) (lf 106115288719529) (lf 121510733439179) (lf 3408183)) (node (lf 56628540153895) (lf 9298023808194401632412) (lf 136904835915977) (lf 3457387)) (node (lf 7315267629) (lf 58829979639883) (lf 62129454063665) (lf 117657945423896))) (node (node (node (lf 936845489248239752) (lf 131956025983066) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852171315) (lf 7852466261) (lf 210015311609918)) (node (lf 10537361555) (lf 9150449853405433495704) (lf 139103053766813) (lf 3473729)) (node (lf 1035927981531660455) (lf 12953559225) (lf 1630362445917470762) (lf 3424627)) (node (lf 34637770743847) (lf 1679437) (lf 1666395641519816754) (lf 131951865233436)))) (node (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 6375989323) (lf 13724936103172250435636)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835849238) (lf 118211661586583) (lf 3383707)) (node (lf 10478164998020038557708) (lf 35738222026805) (lf 16242262243) (lf 3473751)) (node (lf 15637749897) (lf 127008023109831) (lf 13429788193594314162220) (lf 3473789))) (node (node (node (lf 2885902347) (lf 113262583201856) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 132505178546321) (lf 13872528070710125068344)) (node (lf 12282159251) (lf 66524816023607) (lf 136903762026649) (lf 3162407)) (node (lf 12953297049) (lf 106115557187757) (lf 1044962122311188646) (lf 3359079)) (node (lf 129205167038635) (lf 14564270279) (lf 1974447) (lf 119856431841296))) (node (node (node (lf 5301739531) (lf 133054732320846) (lf 5301739531) (lf 5301739531)) (lf 102816619585683) (lf 133605361377491) (lf 14020102025498287898684)) (node (lf 119307280507017) (lf 136901614297257) (lf 120960977617098) (lf 3522871)) (node (lf 56628540137479) (lf 4362592311) (lf 136905372803241) (lf 3244397)) (node (lf 11611234445) (lf 120410416455883) (lf 13577380161131920359472) (lf 131951596797976))) (node (node (node (lf 3422740499) (lf 1884262) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 16443416787) (lf 8658034801)) (node (lf 102814874558611) (lf 33539064422427) (lf 995415378645057692) (lf 3195205)) (node (lf 1384489) (lf 630857) (lf 15906726091) (lf 3178869)) (node (lf 11879702695) (lf 7315529805) (lf 134706483585203) (lf 100067235512366))))) (node (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 26941189365777) (lf 13758980237) (lf 1099011914909499570)) (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 14832803989) (lf 3195139)) (node (lf 12550627467) (lf 103916399648939) (lf 6376087631) (lf 3375433)) (node (lf 7046832169) (lf 14228750536) (lf 15772442795) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607919) (lf 1712209) (lf 139104664576181)) (node (lf 47830433718279) (lf 100617327796375) (lf 118211594469526) (lf 3490073)) (node (lf 14832345237) (lf 68723570860085) (lf 1612345848116297798) (lf 3391835)) (node (lf 58827831877675) (lf 963883583378350214) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 32439284424723) (lf 1728595) (lf 136905574121688)) (node (lf 14429905047) (lf 66524279119897) (lf 51133398278219) (lf 3408175)) (node (lf 1417385) (lf 139100906021021) (lf 66527500755017) (lf 3539303)) (node (lf 1053944579064430763) (lf 15638143177) (lf 1892527) (lf 133050571571216))) (node (node (node (lf 5301985287) (lf 126458199326806) (lf 5301985287) (lf 5301985287)) (lf 1089973376620331187) (lf 981902380739747986) (lf 139104597410012)) (node (lf 32437539397651) (lf 106115288604825) (lf 1810525) (lf 3506491)) (node (lf 100616656707719) (lf 1581121) (lf 1117024664621220008) (lf 3441009)) (node (lf 15906349229) (lf 120410416439435) (lf 16175145137) (lf 105563585773596)))) (node (node (node (node (lf 188423) (lf 131953073193006) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 15906611405) (lf 66528306159701)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 3326211)) (node (lf 120409073868939) (lf 846779546229620890) (lf 63229100089443) (lf 3440975)) (node (lf 11342766217) (lf 56630151012359) (lf 62129722712141) (lf 3473785))) (node (node (node (lf 900803498022609030) (lf 1523770) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607913) (lf 62127843418129) (lf 1117027414004367540)) (node (lf 100615582834835) (lf 101167352037526) (lf 66526426767385) (lf 3391773)) (node (lf 1261718) (lf 68723839311925) (lf 15638257891) (lf 3539291)) (node (lf 58827831861259) (lf 5973286983) (lf 1135039063399415980) (lf 83572547584016))) (node (node (node (lf 909820593553113227) (lf 138551351017536) (lf 909820593553113227) (lf 909820593553113227)) (lf 11289668611578937106450) (lf 63228026216531) (lf 136904768684216)) (node (lf 31337759285257) (lf 106115288719541) (lf 12765570287955624935450) (lf 3162419)) (node (lf 1368103) (lf 139100905906333) (lf 13282196222757367775272) (lf 3359083)) (node (lf 1417261) (lf 1663051) (lf 70926084186217) (lf 100065759117336))) (node (node (node (lf 3288473613) (lf 1785946) (lf 3288473613) (lf 3288473613)) (lf 1482805) (lf 1744981) (lf 1056863)) (node (lf 50031738707987) (lf 7084382990303170461848) (lf 121510733455517) (lf 3375425)) (node (lf 127005875364007) (lf 11806492703664705601584) (lf 59930564976683) (lf 3539313)) (node (lf 26941189349415) (lf 1053955576194228362) (lf 64329148424243) (lf 1277980)))) (node (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 35737416572945) (lf 1695823) (lf 68727597867061)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 30239992635415) (lf 119311441748167) (lf 3482023)) (node (lf 51131384569883) (lf 846779546229620890) (lf 133606435250403) (lf 3359063)) (node (lf 15637815465) (lf 113812943986823) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 221195) (lf 133053390143546) (lf 221195) (lf 221195)) (lf 8855301943827497320592) (lf 114912858284177) (lf 66528306077785)) (node (lf 100615582834823) (lf 31339772813337) (lf 136903762043081) (lf 3260709)) (node (lf 1253521) (lf 68723570745373) (lf 15504007367) (lf 3162467)) (node (lf 102816082665643) (lf 7047159881) (lf 1974507) (lf 105562780467216))) (node (node (node (lf 918820095555379338) (lf 126457662455886) (lf 918820095555379338) (lf 918820095555379338)) (lf 100617462112403) (lf 120410953392339) (lf 14020102025498824900700)) (node (lf 10330573028832560971784) (lf 106115288719513) (lf 121510733439131) (lf 3424567)) (node (lf 30239724199943) (lf 9298010295745849426076) (lf 136904835915945) (lf 3506539)) (node (lf 7315365933) (lf 50033081278475) (lf 13577380161132188991568) (lf 1245208))) (node (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 4094107701) (lf 7852499029) (lf 8658067577)) (node (lf 10537361547) (lf 9150449853405299277976) (lf 139103053717661) (lf 3522881)) (node (lf 1035923583082487942) (lf 12953559217) (lf 1630362445917274154) (lf 3473779)) (node (lf 11142112670088899674150) (lf 6241755211) (lf 1666395641519685682) (lf 133051376877596)))) (node (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 6375989319) (lf 139104933028083)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 118761685926086) (lf 3162383)) (node (lf 10537361557) (lf 35738222026797) (lf 1892455) (lf 3490135)) (node (lf 8560118009301034123400) (lf 118211393151111) (lf 139104396091627) (lf 3539325))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 941365585509941392) (lf 13872528070709319761976)) (node (lf 14429642899) (lf 31339772715033) (lf 136903761928345) (lf 3162411)) (node (lf 12953297041) (lf 139101174472891) (lf 1908841) (lf 3408231)) (node (lf 102816082649227) (lf 15638012103) (lf 1925351) (lf 1179664))) (node (node (node (lf 3154255879) (lf 136353267253326) (lf 3154255879) (lf 3154255879)) (lf 133603213631667) (lf 120410953375891) (lf 139104664527069)) (node (lf 14564139161) (lf 136901614297241) (lf 990912328639266970) (lf 3359035)) (node (lf 10847144907794660253702) (lf 4362592303) (lf 136904835670185) (lf 3342701)) (node (lf 15906218155) (lf 113813212455051) (lf 16175177961) (lf 136349643374616))) (node (node (node (lf 5570224147) (lf 1917034) (lf 5570224147) (lf 5570224147)) (lf 7852171285) (lf 14832836821) (lf 8658034753)) (node (lf 102814874558603) (lf 11584834534455804051498) (lf 1135028616763703452) (lf 3227973)) (node (lf 3288670247) (lf 178126521466952) (lf 15906726059) (lf 3277173)) (node (lf 11745452199) (lf 7315628109) (lf 133605898215603) (lf 102266258800686))))) (node (node (node (node (node (lf 1204363) (lf 1425454) (lf 1204363) (lf 1204363)) (lf 35737416622121) (lf 14832771277) (lf 133605831098546)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 16443416725) (lf 3260675)) (node (lf 14698111115) (lf 103916399648923) (lf 6376054863) (lf 3490121)) (node (lf 7046897705) (lf 1630279) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766673) (lf 62127843434573) (lf 139104933028053)) (node (lf 47832447000599) (lf 828762948696850582) (lf 1777753) (lf 3522841)) (node (lf 14832607389) (lf 33539064438813) (lf 1612345848116297766) (lf 3440987)) (node (lf 32438747488267) (lf 1035941177416278150) (lf 139104396091565) (lf 3473791))) (node (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 63227757764691) (lf 136905574121656)) (node (lf 118209782145159) (lf 66524816023593) (lf 50033349713947) (lf 3440943)) (node (lf 1482921) (lf 139101174472885) (lf 66527500754985) (lf 3178857)) (node (lf 1053937981860438154) (lf 14564270217) (lf 1695919) (lf 136349106503696))) (node (node (node (lf 1216014781417340934) (lf 128657222615126) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 1089971177462849682) (lf 1089988771796639890) (lf 139104597409980)) (node (lf 32437539397643) (lf 136902151184553) (lf 68725718605853) (lf 3522875)) (node (lf 127005875314855) (lf 35738222010417) (lf 1925227) (lf 3457393)) (node (lf 15906218125) (lf 129207314768011) (lf 1085497268139327664) (lf 113260167282716)))) (node (node (node (node (lf 319495) (lf 133052584837166) (lf 319495) (lf 319495)) (lf 62125695688721) (lf 14832738445) (lf 68727329415253)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 12617996333166656897046) (lf 3350935)) (node (lf 8043618171440365453450) (lf 103366643826858) (lf 194620672491619) (lf 3457359)) (node (lf 15637749927) (lf 56630687883271) (lf 62129722712109) (lf 3539321))) (node (node (node (lf 900812294652502150) (lf 126456320278586) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030800529) (lf 62127843385361) (lf 1135041812513849524)) (node (lf 10268893319) (lf 100617260679318) (lf 12691900403601361141784) (lf 3490077)) (node (lf 1286297) (lf 68723839311917) (lf 128108608643271) (lf 3318163)) (node (lf 10994520702001000833034) (lf 7047028807) (lf 1080994218401956012) (lf 95667175669776))) (node (node (node (lf 95117487743115) (lf 117661569302606) (lf 95117487743115) (lf 95117487743115)) (lf 11289920813158069854226) (lf 63227757748243) (lf 1121530463204868280)) (node (lf 10330428896601853558792) (lf 101717107974297) (lf 12765561280206010400794) (lf 3277107)) (node (lf 30239724216359) (lf 7084401006900703232156) (lf 13282196226605859799080) (lf 3391851)) (node (lf 3288703019) (lf 50033081294923) (lf 62129722695761) (lf 105563317338136))) (node (node (node (lf 5435957257) (lf 126458467762266) (lf 5435957257) (lf 5435957257)) (lf 3825639475) (lf 6241820755) (lf 1056831)) (node (lf 50031738707979) (lf 9150449853405433594008) (lf 139103053766861) (lf 3408193)) (node (lf 127005875298439) (lf 11806492703664705568816) (lf 58830516477995) (lf 3359091)) (node (lf 3288719403) (lf 1053962173263995018) (lf 63228563054643) (lf 126454307012636)))) (node (node (node (node (lf 11208302727) (lf 113261912113206) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 52232238784587) (lf 13724918087124272185396)) (node (node (lf 46731190542357) (lf 138554169589866) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835947558) (lf 119311441748119) (lf 3514795)) (node (lf 10478020865789331144716) (lf 102816283967642) (lf 15705358563) (lf 3408215)) (node (lf 12416524425) (lf 127008023060679) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 352267) (lf 136351925076026) (lf 352267) (lf 352267)) (lf 8855301943827497287824) (lf 132505178595473) (lf 13872528070710125199448)) (node (lf 118207768879239) (lf 35737953558569) (lf 119311441666201) (lf 3309861)) (node (lf 1581209) (lf 95509714816837451367415836) (lf 15504007335) (lf 3309923)) (node (lf 96218878664843) (lf 99135754527527676485877768) (lf 1974503) (lf 113259361976336))) (node (node (node (lf 918828892453732493) (lf 128656685744206) (lf 918828892453732493) (lf 918828892453732493)) (lf 133602945179827) (lf 133605092925651) (lf 14020102025498824900668)) (node (lf 12416393367) (lf 136902151184567) (lf 121510733373595) (lf 3473719)) (node (lf 56628540203047) (lf 9298023808193998979228) (lf 128108608430249) (lf 3539307)) (node (lf 11879686315) (lf 58829174300683) (lf 13577380161132188991536) (lf 126454038577176))) (node (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 3825639445) (lf 14564368595) (lf 8658067569)) (node (lf 12550643867) (lf 1531963) (lf 139103053652125) (lf 3547567)) (node (lf 1035927981128999046) (lf 12953526449) (lf 1630361895557480490) (lf 3506547)) (node (lf 97318524510375) (lf 7315497035) (lf 1666395090623021106) (lf 136349911810076)))) (node (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 12322848423588720623686) (lf 136905641320661)) (node (node (lf 30238247673875) (lf 136355683172466) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 118761685926038) (lf 3211535)) (node (lf 10537361549) (lf 35738222026781) (lf 57731273482311) (lf 3539287)) (node (lf 1400875) (lf 127007486173319) (lf 139104127639757) (lf 3359103))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 1080978823360118928) (lf 136905641238745)) (node (lf 118209782145171) (lf 66524279136281) (lf 977398781112287384) (lf 3244331)) (node (lf 12953264273) (lf 139100906021045) (lf 66528037642343) (lf 3424615)) (node (lf 129205167055019) (lf 14564335817) (lf 1925327) (lf 126453501706256))) (node (node (node (lf 5301739527) (lf 138552290541646) (lf 5301739527) (lf 5301739527)) (lf 133602945163411) (lf 133605092909203) (lf 139104664527037)) (node (lf 119309428007049) (lf 106115288703129) (lf 120960977617050) (lf 3391803)) (node (lf 10847144912192706764806) (lf 4228341815) (lf 1117024664621465800) (lf 3285391)) (node (lf 12685025453) (lf 129207314784459) (lf 16175177937) (lf 138548666662936))) (node (node (node (lf 3422773267) (lf 1966192) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 16443449557) (lf 8657969217)) (node (lf 120409073885339) (lf 11584834534455804051482) (lf 1135028616763637916) (lf 3293509)) (node (lf 3825541159) (lf 1679561) (lf 130307900334251) (lf 3309941)) (node (lf 96768768688294) (lf 14027432139) (lf 134156727894226) (lf 105564793733166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201a452c45b0939 0x1ffa453c7bd041e 0x1ed2454c20f0436 0x1ebe45487af041a) (w 0x1cea454c3bf0709 0x1e2c36348ab8f42 0x220a457c73f115b 0x1bb2458c87b0a7e)) (q (w 0x1a6437a48b38f42 0x22d63c587888deb 0x1e2c3b248b78de2 0xefc26047898f12) (w 0x12de25b83849173 0x1fea45dc7a10d85 0x18da45ec35d06b6 0x1e7c33948bf8a7e))) (q (q (w 0x1e843c248c18d36 0x23163d0879e9187 0x1b72463c8ab0f09 0x1cbc35b48c98f42) (w 0x232e1be81430dfe 0x14ac466c6950e81 0x23164628784919f 0x234e45f88d18ce6)) (q (w 0x1b42361c8b30d85 0x1e843b048c39186 0x176c46bc79f11ab 0x10d41c248d98ce6) (w 0x104c1c248db8862 0x1acc3c1875a91bb 0x7d22ccc1430b32 0x8341b748df82ae)))) (q (q (q (w 0x238e3d4867291c3 0x239633986990f55 0x1ffa473c31f0fe5 0x2dc25148e986c2) (w 0x218c281886c816f 0xd741ac87fc91d7 0x23b613080088ffb 0x93c35887910d99)) (q (w 0x314096424f8286 0x23be15d82968d9b 0x18c2478c32106d1 0xc9432b48f3850e) (w 0x175a47ac6750c2a 0xba104c2090a96 0xefc25148f7802e 0x235439d48f98772))) (q (q (w 0x18f43c485d68e77 0x23f629c84a291f7 0x199a47fc27f04c5 0x1bb2480c1d903ba) (w 0x12e432649039192 0x241e30e8602920b 0x191216fc2df0295 0x1a6c3ca49098ab2)) (q (w 0x24361ac836c9217 0x1c42387c7690e1d 0x1a4c36a47118e66 0x1e5c3cc86ee921f) (w 0x1c8a489c36d1223 0x1a5c37247238f42 0x245e3cc86de922b 0x221248ac9150e55))))) (q (q (q (q (w 0x1c8c3ca49198cf2 0x1e963d286729237 0xb7a472c8e50db5 0xf6c27042df85ca) (w 0x12cc25b42e589de 0x12de34a86c88967 0x1e52364c50710c5 0xf94026491d9176)) (q (w 0x2248fc8530012 0x1b42490c103020e 0x22dc31d49238f42 0x249e49186ec924b) (w 0x1a5c36c49298536 0x1c663c587188d2f 0x1b2a38ac7a10e29 0x1c6438646cb8d32))) (q (q (w 0x24b627783849257 0x52a497c7990f2d 0xaec4414931831e 0x24d640d89339082) (w 0x52a49bc0dd0555 0x1a243674939843a 0xdf2128c6b504a2 0x1a3c35c46898df2)) (q (w 0x1874324468f8286 0x24e611089388d73 0xcec1bc81d7061d 0x193431089309277) (w 0xcf418849318c92 0x24fe084812c927b 0x201c4a0c1bd0011 0x251608080089287)))) (q (q (q (w 0x35c0964947820a 0x252e082812c9293 0x206a3ffc3630ffd 0x253e420894d86b6) (w 0x1b4a4a8c22506f1 0x18743004953922e 0x255e3d0870892ab 0x1c5c392c7990e49)) (q (w 0x19e433a884a92b3 0x257630e864492b7 0x257e33d867f1095 0x220a4b0c6751105) (w 0x19f444149638cf6 0x233438d49659082 0x25a624889678a52 0x1922456c8ad0da9))) (q (q (w 0x1134437496b8562 0x1fe24b7c88b12db 0x1e7a4b8c321063e 0x1e7e339836d1166) (w 0xc7c3f749738662 0x11344244975905e 0xcc444b4849907e 0x14fc29449778fe2)) (q (w 0x25ee286887c92f3 0x21fa3d4c7330f51 0x94c187496392c6 0x1a543b3497d8672) (w 0x2214273886c92ff 0xe0c22149818fda 0x182c31d44438702 0x26163d0874c9307)))))) (q (q (q (q (q (w 0x261e19581a90601 0xbbe179814705dd 0xbce0a2814905e1 0x1dca4c4c20b06dd) (w 0x2636370898b8f16 0x1dba4c7c8d50e99 0x22cc3a647a18f42 0x22ce34c87788e9b)) (q (w 0x824c8c18b02e5 0x55c4374993873a 0x1e843b049959032 0x1dc43cc86d2932f) (w 0x1dbe485876e9333 0x15d2485c7850c79 0xc424c7c5d9131e 0x1e1a4cdc27f050a))) (q (q (w 0x267632a8787925e 0x267e1b5890305fd 0x2686429850510d9 0x1ac44d1c7910d01) (w 0x6ac4d2c1430002 0x1e643b849a78346 0x17cc3d087849353 0x4dc15f87d48f43)) (q (w 0x17cc4cc829c9357 0x1e6439e49ad8ce2 0x26ac49a49af8ee2 0x24d5c28f1106) (w 0x1cf2340c6830d02 0x24bc3b14683922e 0x26ce30486569363 0x91c17e89530539)))) (q (q (q (w 0xa6c461863c936b 0x26de3cc86c49187 0x11e428049b98dbe 0xae415d87dc9377) (w 0x240e48183008fbb 0x19b419089bd86d6 0xf0c01849bf8ce2 0xde20b9c1731326)) (q (w 0x6a440843c386aa 0x42426f49c1906e 0x27160ab829a9387 0x271e33882470605) (w 0x196234cc6990dcd 0x2f409646e78c16 0x272e04e812c9393 0x14aa4e6c0bb0259))) (q (q (w 0x23243ca49cf82ae 0x274e34a86d693a3 0x275612383171059 0xaec1b749d78476) (w 0x276e29f863c93b3 0x1bca384c8d50e11 0x182433246f38d2a 0x19b418f899e91ab)) (q (w 0x64c4c9499f8ce2 0x22c42eb49938312 0x1bce379876693bb 0x1d9e30483190cd1) (w 0x4b24efc953052d 0x13ac49649e18116 0x214a4f1c4db125b 0x11fc31649e58d92))))) (q (q (q (q (w 0xdac493829893cf 0x1dc64db877093d3 0x23562f8858911a9 0x1d4a4dbc4d50625) (w 0x15dc37187698ed2 0x19ac144866493d7 0x274e4e9874093db 0x27be338852b052e)) (q (w 0x19ac33282890c59 0x14ac34189c693e3 0x27ce28681570352 0x15d24fac24705fd) (w 0x1e643a749f78352 0x119a4fcc6d30e9f 0xb4c1bc49fb88f6 0x27fe2c4866a93fb))) (q (q (w 0x1dce3b9878b0ea1 0xbf2500c5f10ae2 0x55c14b4a038d32 0x281e080882c940b) (w 0x1f52504c4830cd5 0xcf43344a0b814e 0x203410587c2941b 0x28460f5820d141f)) (q (w 0x276a507c7af141d 0x284e25489db8cda 0x191250ac58b0cb5 0x8ec1554a178a7a) (w 0x286e15f884a9433 0x4b250ec01b0259 0x116c2714a1f811a 0x288e2c585d89443)))) (q (q (q (w 0x1f9239fc78b0e7d 0x7c2524a258656 0x11f41c24a278036 0x28ae00f84229453) (w 0x143436d88b30bed 0x125c09648b3853a 0x28be00f84a2945b 0x175a518c1030259)) (q (w 0x15ae0fa85270ad6 0xe12519c0611075 0x129251ac47f078e 0x22b40fa4a37873a) (w 0xbd251cc29b115b 0xa1c3174a3b828a 0x4b251ec6450c9a 0x14842b94a3f89aa))) (q (q (w 0x1b143a985d703ea 0x1a6c34886950ec2 0xc0436e86df0dc6 0x19c4336832b0b16) (w 0x51411a45218352 0x7640ff4235846e 0x1a4611d8316846f 0x1b76421850d1089)) (q (w 0xa6a36fc8d50ae1 0x2356294875393a6 0x14f4520c6090c89 0x1d843ca85d70caa) (w 0x14f43264a438cda 0x1b1c3a0856a948b 0x1a6c34986950ec2 0xa6c36886d50dae))))))) (q (q (q (q (q (q (w 0x19c433682bf0a7e 0x9fc176456b82ae 0x19240cc85608d27 0x1da42ba46958c8a) (w 0xaac0c581748d37 0x127236ac2af0da3 0x268c37c474188f2 0x8c37cc37d0002)) (q (w 0x34c04b8093004a 0x170428b402581a2 0x26924d1c5c501a7 0x18c2523c23d048a) (w 0x1802524c6610512 0x9741574a4b8a16 0x293e29e8646949b 0xaa2528c25d062d))) (q (q (w 0x294e0a382cd02ea 0x179a52ac33b0625 0x11fc3324a578402 0x19c4456829c94b3) (w 0x139c32d48ad82ae 0xd5a52dc66d0b16 0xe9252ec6610512 0xe0c27f43a58776)) (q (w 0x12cc05b44fd89fa 0x13fe24185fe816f 0x191252fc45909be 0x1922530c55d096a) (w 0xdba531c6450332 0x50a493c299124e 0x103c039425184a2 0x100426f4a65880e)))) (q (q (q (w 0x9743034a6789c6 0x29ae12a82aa94d3 0x231633988c50c75 0x1c943d14a6d8c16) (w 0x29c633984c914df 0xf3e1e783d50df1 0x137c26d804907d9 0x19e4198836a87ab)) (q (w 0xa0c2fd862c94e7 0x19f4492836a94eb 0x29de0848310924b 0xc3a53cc58b0ae1) (w 0x129253dc2830512 0x1ccc3bb439b8736 0x180253ec72b0be2 0x8ec3014a7f84ba))) (q (q (w 0x239647282989503 0x2a0234bc6970e39 0xc641894a818c12 0x2a160e08a509507) (w 0x1c72543c18902e9 0x19ca3d4c6730f52 0x1e5c3cc87a38f46 0xdf2544c6550f2f)) (q (w 0x231c31e47018e02 0x1c72545c53f0a4a 0x704476471d8e66 0x2a3e016819c951b) (w 0xc0c548c6990f55 0x274432d4a938ce6 0x1b6e37b86da93a3 0x2a5605382bf11c9))))) (q (q (q (q (w 0x2a5e24e801d093d 0x127254cc32b05fd 0x129c54dca97074e 0x7c00e82ac953b) (w 0x2a8616d864c953f 0xaac551c01b02e9 0x51c5514aa58552 0x19ca551c2a90556)) (q (w 0x14fc29248d791ae 0x2aa616982a8954f 0x1802555c08b0555 0xdf2556c62104ae) (w 0x154432246fd8dfa 0x2ac630e8664955f 0x1934559c18f0ac1 0x2ade3048658956b))) (q (q (w 0x18c237fc6ff06f9 0x2ae62ff86070506 0x153a3d3c7a70ce5 0x2aee292852b0302) (w 0x136a395c7330e55 0x4342714abd88fa 0x2a465488672957f 0xbfa560c0e30259)) (q (w 0xc641bc4a919522 0x19cc53784ca9587 0xde2562c0eb14df 0xe2c20f41998332) (w 0x2b260a68526958f 0xdba492c2c91249 0x6c1544acb8572 0xb5c3244acd8556)))) (q (q (q (w 0x6360c688f6959f 0x292247bc365141d 0x19fc43f4a0f8906 0x22fe33d88be9493) (w 0x23c2104c67b0411 0xd6c47748f186b2 0x25ce33c897291df 0x2345c68b0001)) (q (w 0x1a14000468d8d1a 0x634380008d0b 0x50a343c6b10285 0x1ad40a146b18d66) (w 0x50e35b81428d67 0xeda1bec6fb06f9 0x1c141db46b58e0e 0x14263988508876f))) (q (q (w 0x1ab2339c7ab0ce5 0x1e2c35046ad8f32 0x1a9639986a48d43 0x1ad2357c7330d5d) (w 0x1bdc35346b58e66 0x1ade3c887348d4f 0x1aea34ec7910d39 0x1e4435e46bb8f22)) (q (w 0x1a163c986848d7b 0x1ac21bec79306f9 0x1e0c37e46b18f06 0x63af80008def) (w 0x1a2a359c75f0d65 0x1cbc37f468b8e5e 0x1a36375868c8df7 0x23c2375c47b14e9)))))) (q (q (q (q (q (w 0xd844c346fd8cf2 0x1c161e98ac68dff 0x2a62383c7250e15 0xa8447f472f81d6) (w 0x1cce18f836a8e63 0x29c239ac7250f45 0x244300475f87a6 0x151c465478388ca)) (q (w 0x30454345478a8a 0x71a3c5c2ab0552 0x22c36a4791808e 0x7640e34793800a) (w 0x23c3ccc3170622 0x230437647ab800e 0x261e46b85d891e3 0x1382538c6f30bb1))) (q (q (w 0x13fa53ac10907c2 0x11ec30344ff88f2 0x7942d74a998c02 0x3dc1884ac78cd2) (w 0x2b4e48d84cc95a3 0xcac27380eb0cb6 0x2b5e05d800895ab 0x235c2ea4ad98182)) (q (w 0x2b6e045846491af 0xdb256ec50b0c0d 0x26c432b4a7194e2 0x23c6478836e95bf) (w 0x22de1b788b70c79 0x8ec570c4450c05 0x2b96163824e95c7 0x2b72573c0c50945)))) (q (q (q (w 0x232a56ec23b088a 0x8ec5254ae9834a 0x97c05d82aa9497 0x2bb619e866a95d7) (w 0x12924c3c58b130d 0xe842524aef88be 0x17c44c5870c95e3 0x2bce497873c8e1b)) (q (w 0x25662658959091d 0x1494264872b0e85 0x52a57ac3d30716 0x2be61708af785ce) (w 0x2bee3ce86f506e1 0x196439785ed0995 0x1754384841e8bdb 0x1cbe37d87488e13))) (q (q (w 0x2b9a3a4c68d0e95 0x16dc54d4ae7870e 0x15c43b4871a95fb 0xf4c1c5850d091a) (w 0x4242704aff889a 0x165c2ca88ca9603 0x2c1656386649607 0x127a583c6270cc9)) (q (w 0x18243244b09888a 0xc843cf4b0b8562 0x139c07585ec961b 0xdbc37985da8bdb) (w 0xcc44898a5a961f 0xb5c32649138ce2 0x1e4e04887929623 0x2c4e071823b0621))))) (q (q (q (q (w 0x129253eca7d0991 0x2cc24f4b15870e 0x13d427b8384962f 0x2c6e347875c9633) (w 0x11a252cc47d14b1 0x2c76251849d0116 0x2cc2514b1f872e 0x2c8e01a86809643)) (q (w 0x2c9631184570bfd 0x1802593c0b90945 0x343464b298c4a 0x15c2595c41f0072) (w 0x100c1f64b2d8832 0x2bc60638af0965f 0x15c2598c3870945 0x1d2a1fac3fd07ea))) (q (q (w 0xe5c24e43fd8d1e 0x2cd630486009667 0x2cde18b8343038d 0xc4a59cc1c7062d) (w 0x23cc5514b3b867a 0xa041334aa38c62 0x2cfe18b8b3d8626 0xc4a5a0c23b0531)) (q (w 0x2d0e0e080fd81fa 0xaaa5a2c6ed06dd 0xe2c2464b47811a 0x1eae04887aa9693) (w 0xe2c2484b4b88ce 0xc440eb8790969b 0xcec0dd8312969f 0x109c2ca85d496a3)))) (q (q (q (w 0x2c7e1c08b1e8b2b 0x13825a9c4450be9 0x1c0478b5587da 0xaa25abc3d508ce) (w 0x142c59a4b5984ba 0x2d6e1a1814a966b 0x1d9e462876706d5 0x13b627884ed0709)) (q (w 0x6c25aec6090c8d 0x128a0d8c6b10d7e 0xb5c1bc46b18732 0x2d7e2d286648d7f) (w 0x138422283cd0dbd 0x9fc13446df89be 0x5bc5b0c2af055a 0x12c41c24b638182))) (q (q (w 0x12ec1c24b65896a 0x101c45444bd897a 0x156451e48a988fa 0xa140a54b678702) (w 0x2dae190836a96d3 0x5c25b6c3211219 0x14ec00d818b0546 0xb4432342a38946)) (q (w 0xa8c3264b6f8c52 0x19aa5b8c3970547 0x19a25b9c5a10686 0x99a5bac629067e) (w 0x2dde1878313011a 0x6ba5bcc5bd0a31 0x17c25bdc6870d7a 0x1ca5bec7a51316)))))))) (q (q (q (q (q (q (q (w 0x96c1574b7f805e 0xb443244b81817e 0x2e16144862e9707 0x19325c3c5551541) (w 0x2745604b898322 0x2d262268b489583 0x18845c147a98f52 0x2e2e4968ab09707)) (q (w 0x16a45c6c22b0bcd 0x2e3e0f286688b53 0x2e46206840309b5 0x2d925c9c4ef1561) (w 0xe125cac45b1722 0x9741884b97880e 0x188412c86029733 0x2d945ca8b929737))) (q (q (w 0x199c1a284fa9727 0x199a5cac61d1562 0x16945584b9d8b4e 0x11644968b9f870a) (w 0x1e0e3c185fe9743 0x2a925d1c33b06f1 0xcac2f64ba584ba 0x2e9e0ca85608bdb)) (q (w 0x2ea61c086270d29 0x2eae2ad855102e9 0xe125d6c5a10ccd 0x192a583c92d160e) (w 0x193a5d7c6090562 0xe4c58e4bb18c12 0xdf43814bb38702 0x1c0e1a3814a86fb)))) (q (q (q (w 0xe0427d4bb58692 0x84410b868e976f 0x93e137824e9773 0xde429e82010bad) (w 0x1dfc30b4bbb8c8e 0x10045144bbd8df6 0x134c5638ab0977f 0x127a563c61d07b6)) (q (w 0x17fa5e0c45f017e 0x127a5e1c4570c3e 0xa041314bc588be 0x2f2605882aa978f) (w 0x15da126c6cf0499 0x11dc23446cf835a 0x23c043839a9797 0x2f3638e87768737))) (q (q (w 0x16ba5e7c4090709 0x11342474bd18706 0x2c862598b2097a7 0xc425eac8d10c79) (w 0x24541804bd791da 0x2f6e11d82a897b3 0x108a5eec65d0c89 0x18a43244bdf879a)) (q (w 0x2f8e206866697c3 0x191a5f2c47f0c8d 0x2be40a58be78c52 0x19125f4c229045a) (w 0xbb25f5c6651152 0x1a641804bed818a 0x2fc6173864c97df 0x18ba5f9c1e10ccd))))) (q (q (q (q (w 0x2fde3238bf588fe 0x191a5fcc1390465 0x2ec1344bfb8512 0x132a5fec2a9055a) (w 0x24d431c4bff81d6 0x300e04580089803 0x30c0964c058036 0x30261ce84a2980f)) (q (w 0x1af634386bd0365 0x208a605c1bd0625 0x1843fd48238592 0x3036195865a8ff7) (w 0x15262a4854b1605 0x288a2a5c1c1062d 0x81c34346f38de6 0x240c5b64c0f8406))) (q (q (w 0x81c0a149038642 0x4242714c118406 0xc4c14083169827 0x3fe07f8312982b) (w 0x305e23f84770bfd 0x2b6a60cc47708c9 0x1c544854adb88ee 0x306e12c830e9217)) (q (w 0x22da60ec2610621 0x14a245bc20d0a7e 0x1802463c63d118e 0x205a60fc2590c42) (w 0x4140e34c2180c2 0x2341874c23861e 0x3ac37f4c258626 0x107c1fb85d4984f)))) (q (q (q (w 0x1d843a18711084e 0x12e43ea4c299156 0xc2615c2b9126a 0x210206fc0df032e) (w 0xc6419e8c2d86da 0x30c61ce8422985f 0x15ca619c92d09bd 0x26bc2f84c358b12)) (q (w 0x30de1418266935f 0xac42f889990535 0x2666322864d0c12 0x30e624e8c050945) (w 0xa6c4e9c9d30a55 0x30f64cc88829877 0x10f261fca791109 0x2f45184c4187fe))) (q (q (w 0x1fb419588849463 0x310e4d084ed125a 0x31163f681331081 0x311e4d08c4309c1) (w 0x19c433682b913d1 0x3126140835693d3 0xc7c4f44c4b83be 0x313e1528316989b)) (q (w 0xdba493c2b9124d 0x2f2c25149299252 0x314e1ce8a3718a3 0x2262ac0c30011) (w 0x11e45cb4c578112 0x98a5cbc4e309c2 0x316630385ff0506 0x316e16e83770281)))))) (q (q (q (q (q (w 0xe9a62ec5930cad 0x317e252849f0776 0x19344d588b111a9 0x19c40a681770316) (w 0x1d9445a863891ab 0x22c433385db0c12 0x19342d788831356 0x10ac1ba8377043a)) (q (w 0x4cc09c85010f7a 0x214c2e085c50cda 0x8042e385bb10fe 0x181c4ea88808ecb) (w 0x248c4eac2990476 0x210415c836f0dda 0x23540ff82010eca 0xef427184df0096))) (q (q (w 0x126c24c837f0702 0x19c43368387074e 0x21fc2e2887b1346 0x2cc3ea809d0b76) (w 0x41c09680c51036 0x27944d08a310012 0x8040ff47658b8e 0x1ef4215814d0bb6)) (q (w 0x1934420853d0272 0xa6415889ab0572 0x26a43698763053a 0x19c433689d70bee) (w 0x2742dd887f10a6 0x31440d80b30faa 0x21f428689e5025a 0x171c2e2887b0b82)))) (q (q (q (w 0xc641bc884091ab 0xa6417e82b10572 0x17dc3bc86db0d32 0x7e40de882d048e) (w 0x111428688d5033e 0x19c4452849d1102 0x170443e85c510f6 0x206c05987d5013a)) (q (w 0x24083812d018a 0x171c4f289a11462 0x1b6c4ea47658eca 0x220c4d589db0f1e) (w 0x138c533804b16ca 0x206c3b284a7092e 0x41c096809d018a 0x21ec4d186710012))) (q (q (w 0x28c42dd887f0b8a 0x1d962e389e51342 0x220446ac45b0c0d 0x318611d824713ab) (w 0x116c2ff82830c0d 0x25fc511888498c7 0x17cc26087750c52 0x3196336860908fe)) (q (w 0x319414684810131 0x30c252849f0732 0x7444d24c6593ca 0xc0c17f81ad18cf) (w 0x11142fb87790d32 0x2204135850d18ca 0xddc0a5826d18c6 0x8041ba821d0442))))) (q (q (q (q (w 0x27c0a6815303fe 0x21ec3388299052e 0x28c42e0887d0b8a 0x4dc3ea828f0016) (w 0x210409c87bd0856 0x1fb44d18c61133e 0x42441680e301f2 0x27943b280c3025a)) (q (w 0x21fc2e388531342 0xe6449641538b76 0x111430484a50cd2 0x319628685f70be6) (w 0x116c63182630c0d 0x176420b8a7898c7 0xbfc371897f0ed2 0x19c4336832b0b16))) (q (q (w 0xdd4314834e882f 0x27c4332866b03be 0x24b41f683831722 0x80420b888513c6) (w 0x289c25281ff0732 0xc2dd887f10a6 0x318407c87ed01c6 0x318c440850d105a)) (q (w 0x30c0968109051e 0x26844f28a310eca 0x21ec2e0887d1346 0x52a20bc5c70b8a) (w 0x19a410e82210c52 0xcac420888506f2 0xac44d58319063e 0x1b6c34c815305fe)))) (q (q (q (w 0x111426a85f70ef2 0x318c440850d082e 0x268c338828f18c2 0x170443e85c510f6) (w 0x42441680e31462 0x30c09680f90fda 0x171c4d089e50eca 0xddc4cf884082a7)) (q (w 0xab40ff823b0562 0x54c40d816b055e 0x1fb4084882d01c6 0x1d94061812d01f2) (w 0x54e2e389a113ca 0xe6420bc0dd0981 0x129424f847f0c86 0xab4134845b0bfe))) (q (q (w 0x22124f1c0c3055e 0x262c2b98c650b16 0x143437186e10ed2 0x318c63088810606) (w 0x5240ec89e31036 0x54c0cf81fd0392 0x4b40718109105a 0x28c43b280030186)) (q (w 0x279443d887f10fa 0x17142dd85c11342 0x54e33885c71346 0x249a3b2c1bd167d) (w 0x2682493c6710cda 0x1bcc5b64c659242 0x26ac4c146f38436 0x278a4c1c66d1106))))))) (q (q (q (q (q (q (w 0x31a615782ad04fe 0x24a2635c6a70f1d 0x274c14e49298572 0x2f400449d38a1a) (w 0x26e41804c6d8186 0x31be0d4887c9373 0x6a4638c5bf10f9 0x30ae615881a98e7)) (q (w 0xe7451b84770945 0x28e63388a3898eb 0x15da63bcc6f1059 0x69c3454c798a16) (w 0x1a641b483011822 0x1d14122823d0dea 0x19c4336852b13de 0x277c17f41a782ae))) (q (q (w 0x55c0d3850b18c2 0xe1c1d08c2b10f6 0x201c33884a5093e 0x206c4f2836502a6) (w 0xce413341a78016 0x9a24efc313062e 0x27be15782ad059a 0x62c630c2690555)) (q (w 0x31ee5b08175028e 0x2ac42fd89371171 0x229c29088850cca 0x23e41c284090862) (w 0x128c21184571152 0x201c09580e3094a 0x2f8c334443182a6 0xac44cf884106e6)))) (q (q (q (w 0x22c4294814d055a 0x38c24a85fb0d2a 0x8ec28e887f0256 0x22fc4414937870e) (w 0x17fc25386090c3a 0x2c941c28937093e 0x296a49bc87f0256 0xe4c49b4be38656)) (q (w 0x159c28b887f0862 0x22d437188cd0a3a 0x19c411d83030dc2 0x38c0a988070352) (w 0x23243ca8be3110a 0x31ec36a823b0606 0x21b402480e30ce2 0x147443f80f50fda))) (q (q (w 0x41441688070352 0x54c09589210012 0x83409c88408727 0x10c60a98807114e) (w 0x220c4d588b10c71 0x19b430086090c3a 0x22042908885126f 0x22d4181823b138e)) (q (w 0x7d436286c7122e 0x145c1c9881b02ae 0x38c33885670352 0x20b407a87ed100e) (w 0x10c40a98009020a 0xe4e638851d10fe 0x309c273832b13a1 0x5444d249c78cda))))) (q (q (q (q (w 0x16e41c949d182b2 0x22021c9c5c310f6 0x27cc28b8be38c0e 0x54c403887b0ace) (w 0x1b54071881b18e2 0x4ac252838702a6 0xe6c503808d011e 0x103427d43938726)) (q (w 0xc1c1cdc6690cce 0xb2445b49f38c02 0xc044c685f0940f 0x31fe28685f098fb) (w 0xbfc4c6c98d0be9 0x207c4188893048e 0x264c17383789903 0x182463e417382e6))) (q (q (w 0x19c433586650632 0x14844818c449327 0x6a421886710cda 0x220a290c153100e) (w 0x2104334861d140e 0x48409184690faa 0x19b407c812f0266 0x4860a988070ce2)) (q (w 0x143447c8bcf1325 0x136426a88810846 0x2214090810f08b6 0x38c41681a90a42) (w 0x111463a80050006 0xe7425184a7146e 0x16fc43e8153100e 0x170c43d85b910fe)))) (q (q (q (w 0x19aa090c3930256 0x108c1f78401185e 0x176c2eb84250b12 0x1e3c3c686f512fe) (w 0x187444188b1117e 0x19c433689f30c12 0x3dc084843110f6 0x24c15880d48a43)) (q (w 0x18244d3864700de 0x195429e85430666 0x17642eb857514b6 0x1a9c4bf87690f2a) (w 0x1cb439487230982 0xf341f784cf06fe 0x133e2c584a70cda 0x1824300825d02e5))) (q (q (w 0x24bc52d86550632 0x109445c8a230ec6 0x1f543de84cf0846 0x244c42081370272) (w 0x148444289810b16 0x3dc234886d0fda 0x21ec21881210212 0x170c43e851710fe)) (q (w 0x129c40385bf0b72 0x31d451b84a3088a 0xc002800b073a 0x19b4071812b0726) (w 0x67c348412182a6 0x22ec49181f5053a 0x271c441882d1486 0x16fc43e858b0ad6)))))) (q (q (q (q (q (w 0x201c0ab84310ce2 0x206c3ea817382a6 0x27406280b3092e 0x1fb44428121025a) (w 0x31c21c9c98110da 0x201c21888830ad6 0x109421144cf82a6 0x2d9451183dd0a43)) (q (w 0x16fc0b9887d0932 0x1f5426784310cda 0x274062881b0166 0x12645ef41738242) (w 0x288c5218a79084a 0x1956336858b0a1a 0x1fb436b897f02e5 0x7d402e89a682e7))) (q (q (w 0x1d8432a46918ce2 0x1a4436288bb0e9e 0x10c412485bf10fa 0x133c0a9880702ae) (w 0x31440d80b30faa 0x145c30344cf813a 0x133c44085bf0cab 0x8ec42081390f7a)) (q (w 0xa7415e82b50572 0x1f540ab81730536 0x2cc06180091036 0x19c404e80bd018a) (w 0x21b40a988070a3a 0x4844c08393025a 0x4840964173910a 0x182456f85d68727)))) (q (q (q (w 0x133e32686490a7a 0x165c267849709c5 0xaf415a868f066a 0x30c00487d507ca) (w 0x26ac1c980bd0166 0x10c4090866d0562 0x10542618509110a 0x103c28043938912)) (q (w 0x1384271891f08aa 0x2451c83e5033e 0x4b4518809d0186 0x48420a81570726) (w 0x1fb42188153100e 0x5ce420813302e6 0xa6c49186ed06de 0x55c21886710cda))) (q (q (w 0x201c09086cd1036 0x5ca1c9c09d02a6 0x2cc3ea83930572 0x4b409086cd1036) (w 0xdf41c841738242 0x24a21c8c05d06fb 0x1b3440d4393841a 0x26a42fa45098242)) (q (w 0x1a4636982470b2f 0x15ac28683c11879 0x220443e892d02ae 0x16fc40384310faa) (w 0x111424b849b0846 0xf9451084e109c6 0x5cc09081530ce2 0x1d8e059809d0a12))))) (q (q (q (q (w 0x15ae218856b1105 0x13419e83490389 0x22a4204840b0cd6 0x12645b283dd0846) (w 0xdcc27d86689207 0x187434a864906fe 0x7d2489cba90266 0x1d140cf89298d96)) (q (w 0x14344d6852b13ae 0x27409086711102 0x2c741c3850902ae 0x1a5430481731752) (w 0x244c28e85cb1766 0x54c2b3856b1206 0x5cc28e85cb0242 0x210409c87bd041e))) (q (q (w 0x142404e81570726 0x31c43b1866d0ce2 0x2cc0a987d5100e 0x5ce05e80c30012) (w 0x4b21c9c247052d 0x199a090c12102e6 0x170c43d41738506 0x2b2a090c1210a13)) (q (w 0x1b0c0fa4763841a 0x240e28689ea8d87 0x21fa489c2291745 0x48609089938b72) (w 0x26b61e283bd0945 0x91c440845b034d 0xdb437688c905fe 0x38c338866d063e)))) (q (q (q (w 0x1fb4084882d18ca 0x69e14789a101f2 0x4e44e3c0610f79 0x10c40d3884113af) (w 0x4b44298153100e 0x18440341a78242 0x26f24f5c85302a6 0x21043ea831f0572)) (q (w 0x27ac3de8139026a 0x20b407186710cda 0x268407c87ed0212 0x27ae2da887c937b) (w 0x21fc4de8a078352 0x20b40a98807034e 0x4844d0812d0212 0x54c5038806834f))) (q (q (w 0x26f64d08109105a 0x14ac2bb874f0e79 0x2204286841d0836 0x26840a68a2708b6) (w 0x21f428b8c690837 0x26f42db887b0b6a 0x2684632810910a6 0x13042c18abc883b)) (q (w 0x37428b884105ae 0x2bc44f1899f0732 0x8ec15884a5093e 0xabc156845b04ae) (w 0x25fc4ee473d96c2 0xbfc55986e30c8e 0x16242d9832b06fe 0x70c3348587110a))))))))) (q (q (q (q (q (q (q (q (w 0xa7c0a482810506 0x19c4336823b04d2 0x21fc218882d02a6 0x22dc44141c38a32) (w 0x19b416682d11082 0xac40a988070ce2 0x201c4eb82f48b67 0x26fa4cfc85302a6)) (q (w 0x19942c38885033e 0x2d9432188410b46 0x16cc0a5899f05ae 0x70c15582b101ba) (w 0x129c43d816510fe 0x116c28c801f1872 0x20b439e816f144e 0x6a420d41c39342))) (q (q (w 0x136426a81c310fa 0x1cf40b78a2710f6 0x1fb40d3881b083a 0x54c403882d10a6) (w 0x3e40848c6501c6 0x4844d0812d020e 0x70e2db887a834f 0x4844d08a31034d)) (q (w 0x129c1cb88a4834f 0x1824241863b070a 0x26ac14c823b0c06 0x274338866d1106) (w 0x299c26f80c51036 0x69c09581211342 0x180c47f864a8837 0x14bc1cb83850906)))) (q (q (q (w 0x22d420d8b65114a 0x15dc3ab87510db6 0x314631850b0a2e 0xbdc1e68a6709be) (w 0x21f40a988070352 0x2409584e307ce 0x26840d380bd0186 0xcac3f9441b8242)) (q (w 0x245c2ba82fd0b16 0xa6436b86d30ed2 0x22142db848312d6 0xe5c619838509da) (w 0x4ac04e89a10ce2 0x91c0a988070352 0x69c062881b1102 0x10760908b65093a))) (q (q (w 0x107443d815713a5 0x19c45b2849d070e 0x91c04e8153100e 0x69c062881b1102) (w 0x18243338884883b 0x1274253863b1306 0xc6443d8c43072e 0x15dc17e85890a1a)) (q (w 0x1da448b87850aea 0xa6436b86d31246 0x91c20e88831356 0x19b40d4841b1102) (w 0x2740a988070ce2 0x299c26f80c51036 0x138c1f3887d079a 0x2f406180090256))))) (q (q (q (q (w 0x106e09089a1034e 0x13fc45285350a2d 0x210419e850108fa 0xc64093826713d2) (w 0xc5c189823b0502 0xf9c025841b105a 0x268427184df14ce 0x31440d812b013a)) (q (w 0x1f5405e80c30012 0x106e09081a70166 0x2214369860b0b2d 0x220c4d586670532) (w 0x14ec2db85530b5e 0x31440d809d0ce2 0x22040d3849b088a 0x11541c2845b0a36))) (q (q (w 0x107609089a10836 0x13b633881571165 0x16dc1bf86490ac9 0x13b443d853b083a) (w 0xc4c0e0887d0a36 0xa0413f828302e2 0x8ec13381470292 0x4ac04e8153100e)) (q (w 0x30c00480c51036 0x126c24b8445017a 0x106c22d8881034e 0x22120b8c1211342) (w 0xdac420833d0dce 0x1b4c491892f0dda 0x107618c86710cda 0x24b419f85570295)))) (q (q (q (w 0x1b9c3c386388a33 0x14f428c88850c16 0x107414d814d0a76 0x19c433688831356) (w 0x146627283191342 0x298c142837305d9 0x19845c245578c92 0x10744e2887a8acb)) (q (w 0x19c444189ab0a32 0x155c2728153100e 0x6e428d84e10aca 0xc5c18881c10096) (w 0x4ac059809d02e2 0x30c00480c51036 0x69c24d8497017a 0x106c22d888108aa))) (q (q (w 0x15a0b8c1211342 0x221402684ef0692 0x24bc17e86e7033e 0x26ac14c86d3122e) (w 0x134c2b285571106 0x2684338866d09ca 0x27a442081390266 0x206c44082470632)) (q (w 0x18242ab441d8faa 0x262c14c85f51356 0x6a417e86e1121e 0x107427083e710fa) (w 0x201c4d086710632 0x2204123844502a6 0x154c151441d9036 0x194c4f888848547)))))) (q (q (q (q (q (w 0x15d417e85f50b12 0x1b4c3b489171352 0xa8c4d582990dae 0x146c0d484ed10f6) (w 0xf841f3838510fa 0x201c33884e1079a 0x24095809d02a6 0x125c22280bd0186)) (q (w 0x20b412384550936 0x106c22d888102e2 0x69c062881b1342 0x79c02642a38242) (w 0x13b40e1451983ba 0x54c403887d0b5e 0x17d4305888509de 0x26ac14c86d31352))) (q (q (w 0x91c2228671013a 0x31440d8171105a 0x146422d88811106 0x268420d82a309a6) (w 0x2f409080c30012 0x1fb2276c1a70256 0x15c09c8841189a 0x1464276857d009a)) (q (w 0x115420e87d50cce 0x2f40618009092e 0x182426980b30256 0x182c44284f309de) (w 0xa6436989a90bea 0x1114338809d1356 0x206c0b8882d048e 0x220444181a7018a)))) (q (q (q (w 0x4844d0841b08b6 0xc844f444ed8546 0xa6458585f48acb 0x168e338890f1316) (w 0x1340cf8c4705f9 0x4cc280837f081e 0x19c444285651082 0x19342a9887a8acb)) (q (w 0xa6414e82b102ae 0x16ce0a988070ce2 0x210462687630fe5 0x156428c814b05c2) (w 0x192453186450cce 0x1b4c4d485f50c12 0x1594279892d0b66 0x13b42d186f10dc2))) (q (q (w 0x91c20e82a309a6 0x11544408171105a 0x106c222849708b6 0x201c4d086710cda) (w 0x206c095809d02a6 0x2f40618009018a 0x4840d380b30faa 0x138420685868243)) (q (w 0x129c598417187be 0xa8e4d6855e834f 0x201a1efc4c1093d 0x40c4f0441b82a6) (w 0x13b630e85fe883b 0x159607c84f309c1 0x27922d1cb370621 0x13822d9c1210b7e))))) (q (q (q (q (w 0x1cf655f846708f2 0x22ce00180070191 0x502491cad90259 0x19c07880690222) (w 0x4058869f0d52 0x10744fd40f18d0a 0xb244418ac70cd2 0x172c338866d06de)) (q (w 0x23ac1f188850862 0x15d2342c12113ca 0x1a14376898513fe 0xf341f1887d0352) (w 0x13cc2b287d509be 0x1fb444280f9025e 0x23ac4f2831f0642 0x1a1618c81210836))) (q (q (w 0x9406a80770d15 0x5442c6806f0286 0x175c2ed805d00b2 0x1b2c353897f03ea) (w 0x19b44ed878f0f1a 0x22fa012c53f0ce2 0x78445a86670c12 0x6240fa82330d8e)) (q (w 0x16ba03bc5cb029a 0x1bac34fc6670a32 0xb9400483e509c6 0xaa409580c10176) (w 0xde440d8077055a 0x12a401282b11356 0x106c0a986710c66 0x1fb443184310b96)))) (q (q (q (w 0x1ef409b87d50266 0x21ec2df887d0272 0x4844f288eb0b86 0x119c30e869e804b) (w 0xf9427184e108f2 0x30405d82e50012 0x1de2df82ad0256 0x199c155861d04d1)) (q (w 0x5240f080050182 0x1dc0c4823302ea 0x170c09c82d706f2 0x22d449b888080ef) (w 0x22b4363823b048e 0x206c0ab80a703ea 0x6a4012888300ee 0x170c43e851710f6))) (q (q (w 0xc8c19388850b7e 0x4dc3f687d50656 0xc6434288410266 0x23ac4f281530ce2) (w 0x218c21885cb0836 0x2202191c2f70242 0x8ec123832792aa 0x21ec0d4856b115a)) (q (w 0x16fc2e1887d0a2e 0x29c218841b13ca 0x48443181370faa 0x7d448e86568d0b) (w 0x21ec30081570c12 0x19c433685c30a2e 0x21f42c584310836 0x1a7e09089e50b7e))))))) (q (q (q (q (q (q (w 0x2794354c8ad0a11 0x6a421888ad8242 0x1a7c440491d8836 0x6a448e823b048e) (w 0x106c4f285bf10fa 0x4dc3ea80a70646 0x1a14442812110c6 0x1a7e2d9887c8d0b)) (q (w 0x19c40fa891d8352 0x243437688bb0836 0x24de33683230862 0x279449b81570a11) (w 0x1a14420841b0242 0x3c409645099036 0xd400780e300fe 0x19c417e81f50602))) (q (q (w 0x48447584c30d92 0x22ec1b285090836 0x10c448686ed1192 0x2794639866d0646) (w 0x106a078c41b0242 0x12a445f4685923a 0x46c03580ce923b 0x1b1436386ad0d42)) (q (w 0x18dc63580d080d7 0xb5c44188b10952 0x1ac0fa814d0552 0x19c4336809504de) (w 0x48443184310836 0x4cc3f685090646 0x4e43de81370faa 0x8ec34280f11082)))) (q (q (q (w 0x220c0e6802480d7 0xb4c16b88f30296 0x19841aa402586e6 0x5d40a2818906f2) (w 0x182403580250552 0x54c11d8a530c02 0x2104099850905ee 0x170c28b868501e2)) (q (w 0x139409089e50b7e 0x71402b891e804b 0x48447586c902a6 0x220c304891c80d7) (w 0xd2428c80770cce 0x285444282e500d6 0x1b8446488b50f2a 0x11e4233802505fa))) (q (q (w 0x1384271800909ca 0x27409580c10176 0x23ac0a986710cda 0xc8c17b88630b96) (w 0x1f5409c81330a12 0x1a140788841026e 0x170c43d85bf10fa 0x220a012c12113ca)) (q (w 0xab415882d71426 0x12dc45a81f5029a 0x38c18086e30dc2 0x170c43d8025025a) (w 0x10c420d89e50ce2 0x1424191812110c6 0x3c442081370faa 0x5345ed40258d0a))))) (q (q (q (q (w 0x1b2c34c81f505fa 0xaa40608c5680d7 0x287456b4077855a 0xc0411d80e30556) (w 0x7d4362891705fa 0x106c3388077029a 0x1a1428483230862 0x2794475802507ca)) (q (w 0x25406a411b8242 0x1fc2c7806f134a 0xc042ba85db02a2 0x26144bf81f505fa) (w 0x1e3436586a70d32 0x12a44ed878f0f0a 0xac416b88831162 0x21f42e1887b0236))) (q (q (w 0x16401283cd07c6 0x1f543de868500ba 0x4cc09b81390fda 0x19c433680f11082) (w 0x10c420d88eb13ca 0x1424191812110c6 0x1be3c38656804b 0x301400480910555)) (q (w 0x137c1f28077143a 0x20b408489e509c2 0x35609088eb004a 0xc5c078c2a50259) (w 0x46e0a681f5033e 0x2afc137c47908cd 0x1dc05d825d07ca 0x2a1a172c2ad0552)))) (q (q (q (w 0xc8e19e83790b86 0xc8c4428a150d3d 0x287427281530cda 0xb9408d86c5125e) (w 0x23ac08489e501aa 0x10c40908025105a 0x19b461686710836 0xb9408d88bb0dda)) (q (w 0x23ac08489e501aa 0x10c40908025105a 0xc4208dc6710836 0xb9408d831901e2) (w 0x20b408489e501aa 0x35609088eb004a 0x23ac08482a10259 0x145c30040f18242))) (q (q (w 0x170c2338a0f0237 0x52c270847905b6 0x71c05d83e5157e 0xa140ec85b3025a) (w 0x3540788311062e 0x20b408489e502a6 0x35609088eb004a 0x249c0a2823b1671)) (q (w 0xdcc142884105da 0x8ec0cf88ac81e3 0x22cc07883110626 0x4b404e80d70faa) (w 0x10c420d81530b66 0x23ac012882d0212 0x3c606a881b0242 0x170c2338a5d0235)))))) (q (q (q (q (q (w 0x138423c812f026e 0x1c1f28abf1166 0x4b418b81d9038e 0x78c02b42e58212) (w 0x13840978135081e 0x15e1f288b3009a 0x162c2ae84bf099d 0x22142b58a5f033a)) (q (w 0xdd443d85170296 0x21042e18a55067a 0x6c00a87d513d2 0x99c02b8c57015e) (w 0x8ec04483050502 0x54c336831905ca 0x206c218841b13ca 0x16cc43e80f101aa))) (q (q (w 0x20b4084812d013a 0x15e09088eb004a 0xc4c11d819f0d51 0x4b404e80570622) (w 0x20b408480d51036 0x23ac4f28431004a 0x9643f841b0242 0xf0a02bc15710f5)) (q (w 0x51c06ac1450312 0xaac15480c102ea 0x27942dc802481e3 0xc9417e40258242) (w 0xaaa090c35f047a 0xc8e05d8153943e 0xea21e1c50d10e1 0x162c32b43e3877a)))) (q (q (q (w 0xea61dd83a88837 0x29fa218c50d0be5 0xc1413145098c3a 0x199c20082810b0e) (w 0x161a28cc59f0cca 0x199433384d3060a 0x16ce33189b68ad7 0x19a4336c30709c1)) (q (w 0x15ac2bd857d0b66 0xf143c1864711fe 0x24428c838516ca 0x305c30e86010bfe) (w 0x16841a186668a33 0x298c47f827f0296 0x17fc04885190c92 0x1f0a28cc61d0c02))) (q (q (w 0x822b5c85900c2 0x10ac2ed457b8746 0x30c05784be8b67 0x1a1660b812d078a) (w 0x1a7e45e87ff1029 0x98c18586851519 0x2441e28561028e 0x206a342c6010bfe)) (q (w 0x28b43c1405780ae 0x305c1e2838502e2 0x41400441718bfe 0x125c24a80210d43) (w 0x51c1318c170f06 0x42430085ff0122 0x17fc048814704c6 0xcc43f646a78c02))))) (q (q (q (q (w 0x66c55986a68d53 0xf14342856102e2 0x1a16502880682e3 0x1a9e3428363100d) (w 0x22141b186770f49 0x1a9c487887f100e 0x9fc5a88af68d4f 0x206c353887a8d93)) (q (w 0x191c15880250b82 0x180411d851902e2 0x64432341718b7a 0x5c62da81708d4f) (w 0x17523c3c04907d5 0x41462a478f8cee 0x1ffe47f81e50626 0xcec456c0b305d9))) (q (q (w 0x1a544d687ff03d2 0x23fc0dd85b50b7a 0x298c324827f0296 0x191430085ff0122) (w 0x1e1c18947ff82e2 0x6ec0f081df0b0e 0x161c02283ea8f0f 0x116c3c387ff03ce)) (q (w 0x16f434a837f0b7e 0x52c47f81bb0b6a 0x244531864904fe 0x79e0b886010bfe) (w 0x2417680af0041 0x9fc26c83e70d92 0x13664c8809111fe 0x794364c1090625)))) (q (q (q (w 0x79c3c184d90b0e 0x1a541c083bd0792 0x6ec2da85c10b7a 0x191447f827f0296) (w 0x2440b8864914c6 0x192a0b8c6010bfe 0x19ca0f3c3bf0782 0x192e19084d99406)) (q (w 0x6bc360c68b0d81 0x16242728aec835f 0x67c0718575099a 0xcf4338830f0622) (w 0x1ffe0ec81c88f0f 0x5da45ec109062d 0xc4a0bbc1ff0b8a 0x11e423448eb820a))) (q (q (w 0x2bec50a491d89aa 0x18b248fc33109ce 0x2852493c6670906 0x19c433783d315a6) (w 0x1e863d08638926f 0x1be337806f0c71 0x1ba4b5c1b50295 0x23ca037c58b0a7e)) (q (w 0x21024c1c6011532 0x404096499f826e 0x26de06e8b169343 0xc3a474c8e9104d) (w 0x23c30149bd850a 0x16844938b72937f 0xd0c5bb49278686 0x274e23c8464938b)))))))) (q (q (q (q (q (q (q (w 0x16ba4edca090c59 0x199c0e3840d0b76 0x71a4eec9010cd2 0x19ac0ee85af0b76) (w 0x27864ee83830906 0x26f24f1cb8f0cc9 0x62c0ff49bd84fe 0x4dc4a749e58322)) (q (w 0x18ae4ed862a93d3 0x21f43f6891f10d9 0x18ac333888510fe 0x2c43378109149a) (w 0x77c0f0812f105a 0x16ec0ff85c10402 0x267c1ac82b102d6 0x27a416e82cf1292))) (q (q (w 0x276e4a3882c923f 0x25244cf8359123e 0x25261ae8806923f 0x267c1ae891f100d) (w 0x27c639184d0923f 0xb64167891f0295 0x6d44a4491f93d2 0xb3c16c891f0296)) (q (w 0xd64416899f13d2 0x37461c491f933e 0xc2c00482af003e 0x252605880470202) (w 0x5b44f4c5c7074d 0x127c1dd808d055e 0x314004808f094a 0x201c1b089da93ff)))) (q (q (q (w 0x281629c86d49407 0x129404682af13fe 0x27fe0628009011e 0x276a503c9a30c01) (w 0x5d2504c84106b2 0x23e425188fd13d2 0x23f423b84c091fb 0x27c43c248fd91f2)) (q (w 0x21b443e863b07a6 0x281c30488531106 0x38c338866f0b82 0x11dc21184691406) (w 0x1c15884a7092a 0x23f4222829f020e 0x247c06280490316 0x31450284a291fb))) (q (q (w 0x10ac1e9870893d3 0x21b43de887d1162 0x7a42c4887f10a6 0x171c2e085bb0296) (w 0x128c1c389e902da 0x11c338866f11fa 0xa7c0c581070082 0x4e41bb82cd05ae)) (q (w 0x3144ff8a0906e6 0x5b42e38c5e8083 0x1042528a05018a 0x23a2020c0c5053e) (w 0x87c0a047fd8ffa 0x27940ff83770296 0xabc13f8a0311d3 0x27fc02380f50082))))) (q (q (q (q (w 0x158a020c0c5123e 0xd8440348fd935a 0x10602086cc93d3 0xbd40b5827f055d) (w 0x7224f8c91f0ffa 0x62c3fe81ff0b82 0xc0a282d30322 0x11fc1cc84c093ff)) (q (w 0x116c2ff849f094a 0xc096810f1346 0x4cc1b08807000a 0x27c44f7891f105a) (w 0x10400280c513fe 0x5ac4f4882c93df 0x37a4f7c04113de 0x27c62518021096a))) (q (q (w 0xfc40ee844111b9 0x268c2e38bc30392 0x7260ff85bb0b82 0x268c5e183f111b9) (w 0x8e422081e10b82 0x3e408f83990392 0xc0a089f10246 0x190c2ff411f825a)) (q (w 0x4c408f41c9893e 0x268c0e4845b021e 0x2d8409685bb0b8e 0x27bc16b87fd02d6) (w 0x104001800513fe 0x206a020c91f018a 0x104416811f86be 0x1a3c39c85108473)))) (q (q (q (w 0x14461e9841e86bf 0x27940bb48dd8856 0x9fc142830c93df 0x27940bb837705da) (w 0x4ac00481bd13ff 0x8e448f80c3018a 0x289c00f8c509407 0x253c09c87bc940b)) (q (w 0x284e10f814a9413 0xabc13f830b11d1 0x3dc504800902d6 0x247c501812d020a) (w 0x299c1f648e98472 0x4044e44a0389c6 0x23a611c88e91413 0x4246038a310011))) (q (q (w 0x27240044a1d837a 0x6f4518cc07145b 0x162c3844a398472 0x294e0b582ae9487) (w 0x23a4034891f0281 0x841e380de94b7 0x1e1c4c040df8946 0x1c2c392874f099a)) (q (w 0x1c2e33883d3083e 0x21f4385842b10fd 0x37c1c3886d10a6 0x1a42dd85c703fa) (w 0x19a44c040df837e 0x19c439584cd09ca 0x287406f88e88e17 0xc2c52d80090472)))))) (q (q (q (q (q (w 0x28e4071812b0202 0x28c206fc239037a 0x8e40de80df01ee 0x41436689fe81bf) (w 0x3dc0a047878006 0x23a40348009180e 0x247c11c80df0f0e 0x240b581fe80d3)) (q (w 0x175428f841e93ff 0x1d543b5870f14f2 0x162c264870b0e52 0x21ec442898107a6) (w 0x19bc43f842b10fa 0x27cc429886d0ce2 0x11dc17882670c86 0x30e44de830f088a))) (q (q (w 0x171c4d18a27003e 0x4242e285bb0b82 0x301c4f281ff01c6 0x27fc1b9813311d2) (w 0x8e43c3806906ee 0x27fc4f780df123e 0x37c3c3806906ee 0x8e4504891f0472)) (q (w 0x37e1ae884080d3 0x1dae034870b900e 0xc2c0048a27055d 0x268406286cd020a) (w 0xb840a54787818a 0xd8c03087b091d3 0x170c4f7c853100e 0x40400489f11322)))) (q (q (q (w 0x125c24a813905ae 0x41411c80690ed6 0x264624b812d0472 0x27fe18981b91461) (w 0x27ba51ccc210f61 0x4042518009073a 0x26444ff812b020a 0x1a457c82d70472)) (q (w 0x26463b583730272 0x4b252dc2670621 0x27fc11c4a5f98ae 0x27fe3b5837315f2) (w 0x4040048a3713dd 0x26444ff812b020a 0x1dac16b82390272 0x11a41ef499180d2))) (q (q (w 0x1b321efc37f0706 0x27fe00489ef820a 0x206a52dc99b14b5 0x27fc543c80706c6) (w 0x8e450480690472 0x28262c2851693ff 0x2934187898302de 0x1844284a8d84ba)) (q (w 0x4246034abd8f76 0x2b2e11c89ff158f 0x8ec393898b0be9 0x7c07182af0996) (w 0x11a423b84a3180e 0x30c0028671088a 0x18ec2c4899c95a7 0x2a5c3c384a703d2))))) (q (q (q (q (w 0x21b44c0805515a6 0x22043058acb07be 0xb4c1668a8d0296 0x19bc4418885150e) (w 0x1a411c891f0562 0x4e41bb81331322 0x14001876b06e6 0x19a21efc9ff0186)) (q (w 0xeec4f384c108fa 0x289c54b84a5149a 0x52c0ee8aec8c77 0x9741bf830f09f6) (w 0x1423b84690982 0x247437586688f0f 0x301c00f8a4d055e 0xb3431d87870946))) (q (q (w 0x2a1c061800505a6 0x4cc4c88069123e 0xf7c4ff876b06e6 0x8e44ff8ac70472) (w 0x16d42db85168473 0x18ee133831687bf 0x199a3b5c67112b1 0x143440e47878c3a)) (q (w 0x26460fc89bc92b3 0x6fc4cec40d0b5d 0xc3a4ffc6690cce 0x18245704a8d867e) (w 0xf4c215898e9597 0xd6c41f498f8cde 0xd6c4124ad39032 0x26fc60e4ad7909a)))) (q (q (q (w 0x199c4ce8668937f 0x88c0b181fe933b 0x101c49684fa82c7 0x2aca56fc4831632) (w 0x191c3248ae1878a 0x11fc1c08ab495ef 0x110255acaf70c5e 0x11a221fc43f06fe)) (q (w 0x14fc2eb44418c3a 0x1234495841e95f7 0x3fe1a280fe9257 0x19aa585c33d06f1) (w 0x158a56fc66715be 0x199a598c5e70b6e 0x2c2a59bc629067e 0xb9c3234b3985ce))) (q (q (w 0x2e3e1e984cc96a3 0x14925e7c43b0709 0x141d349af935e 0x290a610c469163a) (w 0x162c46b4a438cee 0x2d9460c48d78cee 0x30be0d48572985b 0xd461a8814906a5)) (q (w 0x22121a9c2d71745 0x2464420496192c2 0x30f616b82a89233 0x310e2dc85c30ac1) (w 0x233e28688cf0f4d 0x220c622c4a90fa9 0x31360488268988f 0x2102628c2830bf6))))))) (q (q (q (q (q (w 0x311c4314c5586b2 0x2372634c2d718cb 0x21f43de88530e22 0xe1c0a685290e86) (w 0x14fc02084a3055a 0x21ec43f888310c6 0x10633884a7188e 0x21fc42989371109)) (q (w 0xd244c088dd90fa 0xa0c1bc814b0632 0xab4155816103f6 0x4ac02082d7159e) (w 0x38c25381330272 0x17142dd85c10b8e 0x24de14182a88083 0x315408f82f70081))) (q (q (w 0x1a4634404190da 0x24840b582ad00d3 0x315408f80410256 0x1dbe3b786568083) (w 0x31a624e83bd1535 0x290a579caf30a4d 0x214c43f838b0856 0x21f43de887b110a)) (q (w 0x1341e688630ce2 0x240a5834903c6 0x4b41bc80bb0512 0x17042dd81fb03fa) (w 0x5840b6816b0b8e 0x2c4429e8acf0272 0x47c02086cd18ca 0x1402521cc55094e)))) (q (q (q (w 0x137c533861d0c3e 0x2ec1418c5104d2 0x4cc52182ad0552 0x1043668c65159e) (w 0x129c08f8c5505ee 0x47c3668c6505ae 0xd52521c04118aa 0xde211bc375046e)) (q (w 0x9a430e82371272 0x1952635c2a50506 0x195630f84650b82 0xde2639c5bb1569) (w 0x1954639828903f6 0x4cc63582a902da 0x2b3c09680bb05ee 0x1a402086cd18ca))) (q (q (w 0x129c62a8a43023e 0x290e1a4814a8cab 0x195431481fb06f2 0x2ec63582a902c2) (w 0x2b3c09982f7025a 0x10403486cd18ca 0x106253811f18aa 0x1a610e834906f1)) (q (w 0x201a32ac19f03fd 0x267a020c3610082 0x17da020c04106b2 0x267e2268bd3179a) (w 0x19325e6c9470d99 0x2263ec49d077a 0x31924d0c9a11296 0x315a641c4a70c9a))))) (q (q (q (w 0x32161888313037a 0x10ce219843b1471 0x28e61bf8383097d 0x247256dc49715b5) (w 0x3114431491d811e 0x2db633c8b6c988b 0x288a2d4c4390b51 0x19d43734a238cee)) (q (w 0x285633b8a148dcf 0x294a5e9c50317a5 0x14143824a53818e 0x2d262828b488e0b) (w 0x249a615c3651855 0x12d463e49278292 0x2d8e0028b6298fb 0x1bca3d4c5050f51))) (q (q (w 0xd6c3b146f38cfe 0x234e33d88d28ec7 0x2c32536c67514d9 0xd643254b0d86b2) (w 0x24ae283892a8c97 0x2bd245bc35d116d 0x19dc2674af58a0e 0x1ae1b0806a899f)) (q (w 0x2eca2cac6770b29 0x9844df4bb3896a 0x1d960038764937f 0x1d7a3b1c67f0ec5) (w 0x19e4586475f8a0a 0x192e33c864a961b 0x22da57fc50715fd 0x8b78cfe))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(18,95),(32,5973205051),(43,126456051392551),(52,1139516820946280621),(53,1072111691360620170398830813226),(55,2535600817008984079946625629782072),(59,101167352037514),(91,968386083359498375),(105,15436898479),(106,623980117333645621125616820380),(111,12885418031),(120,5111736730875826035725387250909340),(126,846779545692643467),(127,1139531114798727325),(141,1099011915446534322),(143,12214329403),(144,11585118260682304167978),(161,222104838832168),(169,101167351906451),(177,788223404620783751),(184,9187577560622870315190),(185,1139540460714762419),(187,6715407572583371309190),(198,109962371203209),(204,1049444828667314345),(211,118207567044679),(215,17531121683048928624328710),(216,32038452888361113923944458),(225,1974374),(228,75264598406562216347639958),(243,1121530461661241528),(260,13577348635934796931113),(282,1080969475564880016),(283,623980117444335092767531516060),(284,14429921343),(294,14757656497436332810258),(295,34456489031063754745643026),(296,34456525915544702910005266),(311,1089992620221554834),(337,9150666052579047956630),(367,106115288629401),(370,4746626129676867028476385343979694),(375,1116998273120780440),(377,1116994424628682904),(401,12349530259),(403,1139547610090455154),(424,1135012671898730652),(425,9187347846252058771629),(431,4206317070397085155368),(446,25995004526041467670028294),(456,212951077077331703152872120337),(457,93695994050526330485137446),(461,9335151499467107565724),(466,977398780709625990),(468,1035947225669755014),(475,124523196739434889154707464),(481,8634058074443668545626),(487,27506161805062804009533446),(490,8634067138824709456076),(495,1974499),(497,1049465171377447046),(506,1630361895557636173),(510,198465338834984),(523,1117012018828214457),(525,114852675792886373922201660),(526,14698569875),(536,13651113095330943262770),(537,8892272006363257159727),(543,131955422773392),(544,76473745672675772358877330),(545,131955691233424),(601,119311441690777),(603,3481903),(606,136903761952921),(615,616559428347343398083389521968),(620,38689094494810157191938090),(630,1139547611231699154),(638,138553297944732),(639,133605831188693),(644,9335174031210079281335),(648,100949253964441708053258310),(652,9335174031210683580598),(656,113813011087441),(675,36573880323514957748928556),(676,37783396483989687744757812),(677,1058448728715903115),(683,9187577545776375971992),(690,139102919409821),(693,1080977169931173935),(701,569517103203583678677785837703),(714,13577366650333038239821),(715,1878064824006098994),(716,37480722275684918531293224),(721,76473192009122789901680778),(724,1085495067303846033),(729,111225898279992691517685777),(758,517286693199637728055689100903967705489437),(789,9150688575525389566132),(797,73146911988722732079726738),(805,4612109392530448465962),(810,96768768655403),(822,8117553791813956362419),(825,237503102304318),(832,213856219643910),(833,2941243),(834,93698170950976262201860146),(835,213308745809960),(836,213310893555784),(837,222652312666118),(838,224851335921670),(839,224853617901608),(840,11474397294631538090039),(841,7084382990303103352984),(842,9187577558973267247304),(843,2810167),(844,3547451),(845,1914089222441615402),(846,3186959),(847,105565331505215),(848,102814740267142),(850,3514649),(851,1121530463204548777),(852,85770296107069),(854,3416349),(855,3514653),(856,972895730502123655),(857,220455571390504),(858,129661131472797063147208712),(859,3187043),(860,1139547611231617208),(861,3186983),(862,32038674276311596202786826),(863,1121502422705299632),(864,164378196393990),(865,11843088944889862635558),(868,120409141239978),(869,3547439),(870,14429905050),(871,13355924648406880313355),(872,69519986937908557633470598),(874,8486326530506415587462),(877,3547447),(878,8634112159971199967296),(879,7505387898412236316570225952514146),(883,14020088512500852293692),(885,136355885244595),(889,37783101309046965024546833),(890,3547457),(891,218258695880776),(892,3099395317538511470598),(893,222656742391880),(894,11806479192865622130736),(895,94905289007684416478355482),(896,224306009833544),(897,1139516821281800360),(898,100949254004974105169363023),(899,2842959),(900,2596428236361126785952045410631750),(901,12886327359),(902,1508769654561849426),(903,3481935),(904,3514703),(906,3383639),(908,3449175),(910,3514711),(913,3383643),(914,3416411),(917,3514715),(919,198467486580808),(920,837771247530205330),(921,96718788228421268221132829),(922,190773858123838),(925,3023207),(926,599229175598864247485581377675),(927,3449191),(928,995414279334830278),(932,198463056855046),(934,2974017),(935,3416427),(937,13245041498890371907606),(943,38689574245281106435366974),(945,11806425149669825175577),(946,8929066404873044705419),(947,53174251825758666165099982740552925240),(948,3481963),(949,227808473537925018619830550550),(951,13688060632172052971580),(952,3039535),(953,3039595),(961,9003105606939157643476),(963,1139547611231781052),(964,3088753),(965,8486331036855090684078),(967,13577366650333306880080),(968,1053937981860438171),(969,1035943925054292115),(971,209465555796030),(972,8633918497494601515146),(975,4722789856972907184176),(976,316949224343263289145656016946),(977,228707009282110),(978,230906032537662),(979,233105055793214),(980,316947410474810426097557692478),(981,1053958323832209555),(983,864786795631353905),(1006,1116976274834137143),(1021,819750794995089425),(1022,105565599940671),(1023,1053946229137170570),(1041,9150404751430072582169),(1060,8929206021953145167936),(1106,1094495120471548102),(1107,95667176218673),(1108,14832836817),(1109,3383655),(1110,64986847187276621310918807),(1111,2941231),(1112,136354877808745),(1113,963870386017198219),(1114,3449209),(1115,36574175471422335386845231),(1116,1117012018828288152),(1117,3383599),(1118,120409074057386),(1119,13872496542763753201752),(1120,227057741840446),(1121,2596448042192239092483072089964566),(1122,38690090862203211029659704),(1123,316949223900487379383126261798),(1124,3383611),(1125,3099395317540793450536),(1126,3481959),(1127,316947410622438425180156444710),(1128,207266532540478),(1129,36574286196931022201487422),(1130,1094498968963571890),(1131,37783101309060161110409278),(1132,38689795660254835611516976),(1133,116562259992721),(1134,5111761502068838849762031684780058),(1135,91277699689437103546294314),(1136,96718788444595699803684911),(1137,235304079048766),(1138,38689094494807957900247062),(1139,8855139778499468304443),(1140,1121502422503882920),(1141,103366643761291),(1142,1094477525801844870),(1143,11437526296992653131814),(1144,4722789856972907151408),(1145,1135043461982617785),(1146,14020088512500382261301),(1147,1080959577744744497),(1148,118211527385238),(1149,316949224232551299505336025136),(1150,9150634525731381903510),(1151,837771247731761298),(1152,139104596893867),(1153,11621966739224950030378),(1154,1121523864993988761),(1155,1139547611231568050),(1156,1121530463808848073),(1157,12655042961844489355320),(1158,11806492703664571375664),(1159,3449143),(1160,3121473),(1161,1085473625619234989),(1162,2842939),(1163,3416379),(1164,16913006721),(1165,3121499),(1166,133055739748507),(1167,12416393279),(1168,14698111110),(1169,12282183818),(1170,36574286084320138648584217),(1171,9335169527061300076717),(1172,15975159617400802197542),(1173,26599578134329822517215302),(1174,139103053766856),(1175,3416445),(1176,9187573042176412975271),(1177,136352327213111),(1178,136352328237113),(1179,1103483076057931942),(1180,106114953126063),(1181,869297544769192109),(1182,1139516821147631770),(1183,14698373270),(1184,842269349062525062),(1185,842267148361449518),(1186,102814740201606),(1187,12550627462),(1188,64986662719836433367130265),(1189,12550586507),(1190,12214345791),(1191,12886392895),(1192,1085473625686343855),(1193,2580791),(1194,1139547611231699122),(1195,3383631),(1196,8486321992267675230262),(1197,136352327803005),(1198,1139547611231748312),(1199,136352327802993),(1200,16913465473),(1201,16644964481),(1202,16644571265),(1203,1544791853705510950),(1204,257522661479598424338324570134),(1205,842272098110234792),(1206,8486484121853924925523),(1207,8929260079443331440723),(1208,1134992872366907451),(1209,4612109392530649776157),(1210,8486340029205837258813),(1211,9298212941231439749181),(1212,13208413754460270542886),(1213,128650578813027),(1214,869297544702107818),(1215,3481969),(1216,138553096110173),(1217,9298276039463032791218),(1218,3383659),(1219,316950433158366405036788400176),(1220,96718788228421268019732497),(1221,3449203),(1222,1418697662014308402),(1223,2292179712603247737977171568050193),(1224,842274847292006575),(1225,1695856),(1226,8486484158686758821927),(1227,3039601),(1228,41376927422658410936198717563786805270),(1229,102816753819802),(1230,9335151511563211866284),(1231,284755831186615783449415794710),(1232,12550586502),(1233,1859759),(1234,1918659564040838266886),(1235,32340684347767820887670790),(1236,3416435),(1237,16643465271),(1238,128107534688406),(1239,35063091988392191936053318),(1240,3121521),(1241,14020628948305098670140),(1242,284744949599716521441556217878),(1243,118211594363033),(1244,11179006164834193850394),(1245,1135028616293875868),(1246,102816753819818),(1247,1099011912359174291),(1248,9150422825756194070571),(1249,120960977617083),(1250,76473487157030168680571050),(1251,9664323631),(1252,14429667475),(1253,1261591),(1254,12282183827),(1255,13208332681418425950255),(1256,31131758528153741401669642),(1257,995415378779332754),(1258,1017933926738837618),(1259,12952657967),(1260,96718788480624496822640688),(1261,10402971706),(1262,9335151508261589835914),(1263,73147133372170714242826386),(1264,9335106460720444039306),(1265,139104597278893),(1266,101716571013289),(1267,1117027414004408500),(1268,11677458491),(1269,1974378),(1270,139104060407989),(1271,118210050842763),(1272,616559126632667573607482916999),(1273,5132053817913626334644123978662043),(1274,94904919870141509616984090),(1275,13355929156954310008879),(1276,2974007),(1277,1103514963975757970),(1278,869298094457880745),(1279,626471413208682846405227020459),(1280,35063092006408789468790858),(1281,8634062630277010899082),(1282,73148055835466941607329927),(1283,134156727500975),(1284,15436898475),(1285,83568722632727),(1286,1139544860908855483),(1287,136355885326525),(1288,1080943079768596527),(1289,810745251451175057),(1290,14020088508102268911676),(1291,136905573990505),(1292,101167351906355),(1293,9150449786876590481433),(1294,986406528444915883),(1295,12013715603),(1296,1094495120404332698),(1297,13577366650333239574576),(1298,7084252354570109820987),(1299,118211594215559),(1300,121510599164104),(1301,936862535503896711),(1302,118207835881606),(1303,972895728220422279),(1304,14429667466),(1305,927847080649941009),(1306,134704738697353),(1307,968389382498336903),(1308,119311374590104),(1309,9150449853405299318936),(1310,9298280542513307254996),(1311,121510733439126),(1312,136904768684149),(1313,1139516821281865896),(1314,136903694680169),(1315,17833685210871661313736710),(1316,16107184193),(1317,134156726853683),(1318,1094477526070509718),(1319,136905573728361),(1320,1094477526070542490),(1321,968374537145409671),(1322,869297544030929050),(1323,1085497268139327537),(1324,139104060383445),(1325,73146948904731627220058258),(1326,9039899997201130422428),(1327,98416626581638),(1328,1121530462063894697),(1329,136905573990569),(1330,995408229403074696),(1331,120410617782426),(1332,1094498968359362743),(1333,828762948898046099),(1334,37783396492988639521259576),(1335,38689094629935189986885658),(1336,316946806196318507278103183408),(1337,11806479192865823457309),(1338,990912328303599755),(1339,120409141239986),(1340,13356005721448725102666),(1341,134702725243050),(1342,287236849347507371761057022026),(1343,1099011914909311159),(1344,133604756594739),(1345,102815746965565),(1346,8966176068551893532811),(1347,12215238719),(1348,38690238436163497690366014),(1349,316949224232528778208664404024),(1350,1139513522210095274),(1351,4706014259679983407852216439144582),(1352,38689094494810157191938074),(1353,38689094494809606832078874),(1354,316949223531480426020239458329),(1355,118761685926023),(1356,133605831123122),(1357,8486475169637500305608),(1358,8486470663288825380953),(1359,109413756493959),(1360,1121523865061089449),(1361,623996742240588306150480822446),(1362,8486331036855090659496),(1363,13208413754460270772294),(1364,869295345343209638),(1365,950360688727310483),(1366,1121529913046130869),(1367,1121530463808970968),(1368,1139547611231781084),(1369,1080992019110232231),(1370,623997044361407791257462669479),(1371,14020628948305098539068),(1372,9298276039463033012434),(1373,891425031574052344718489616454),(1374,981897978128842799),(1375,986403780672577675),(1376,221207),(1377,106115221553213),(1378,316941063208429076372567580701),(1379,120410953179271),(1380,1612380482799722594),(1381,133602609111123),(1382,101167352135815),(1383,1121530462130938039),(1384,103366643826845),(1385,981890284097585215),(1386,316950432973840415854866948125),(1387,1135012671428460607),(1388,12282159242),(1389,119861331779735),(1390,133597307232307),(1391,1139540462124204220),(1392,1080992019110371495),(1393,134156726722611),(1394,2454453832017956928785391987032082),(1395,118761685704775),(1396,264944558653512676857186967592),(1397,133603012305043),(1398,1139540462862344379),(1399,1094492920239800467),(1400,1040449725516931207),(1401,1715928639545819174),(1402,2170475350252355925755882562535503),(1403,9187577558973266985127),(1404,136902151184556),(1405,111225898316026438285582384),(1406,8892303539259110441160),(1407,284758853980834210783664201807),(1408,120960977551547),(1409,37783101318056363772248104),(1410,9335151511563212128460),(1411,9335174027361318961352),(1412,118761685434451),(1413,1139516821147680944),(1414,563001634830377008),(1415,316946806048744554688426737712),(1416,1121523865061171383),(1417,103366642786331),(1418,118211594076231),(1419,118761685926041),(1420,139103053611165),(1421,200664362090536),(1422,8929206035155875692742),(1423,8929264583050610270409),(1424,118211191816345),(1425,213856823689222),(1426,1139544311555875029),(1427,972895730301067417),(1428,1139544311555596466),(1429,1012735900909727103666564030482),(1430,13355929156955920785479),(1431,1067481768373346442),(1432,74962293209714411527602344),(1433,1040450275608510665),(1434,133602609111139),(1435,1139547610761617589),(1436,9335174003719671251113),(1437,1139516821147566234),(1438,73146911988722182323912850),(1439,8929066404872709161106),(1440,11437787504121840328726),(1441,1058449279075721355),(1442,15200693613227263066160),(1443,828762947153215635),(1444,103367400792108542938767439),(1445,73148646126798443791212718),(1446,103366958029716727928578070),(1447,70729097265498520244568235),(1448,1121530463204679849),(1449,1666447868389384242),(1450,70730278001249820706291850),(1451,599233709292125307270466224332),(1452,1094477526137757862),(1453,1139514622124392616),(1454,136904768422005),(1455,1139544862318362829),(1456,8929061901822569136274),(1457,1089998115900416135),(1458,136903762043084),(1459,9298280542513911234761),(1460,103916265373864),(1461,96718788498638895332155448),(1462,1441220604597854256),(1463,1139547610493149365),(1464,616564265785070719723181252782),(1465,1139539913106481325),(1466,1139547609687875765),(1467,8929070911221921120426),(1468,16242270435),(1469,17531343052985563827470346),(1470,38689906390261073732845630),(1471,515043509127709528072547041414),(1472,968376736504135827),(1473,1121529912375042229),(1474,1135041812513849533),(1475,1121523315305275561),(1476,1121523865061040297),(1477,9335174031210750632136),(1478,8892393620597372199057),(1479,104576031423286146071388186),(1480,130306826453197),(1481,9335174031209609765079),(1482,626472924476854018960980017339),(1483,986403230916870298),(1484,1094478076094898330),(1485,1121529911972421813),(1486,1139544862318100653),(1487,76473745663681218024734920),(1488,76473745663681217957617864),(1489,869297544769175725),(1490,73450729886136926427529384),(1491,1080992019110232241),(1492,9335174029561080512725),(1493,9187564044322335940742),(1494,1139544861915447469),(1495,1121523865060548665),(1496,1121523865061097589),(1497,9187568539678377894089),(1498,139101174472872),(1499,995415378108162204),(1500,1842034374364004401),(1501,7464543302034975121872213387386988),(1502,36272091640008665385730100),(1503,121510599155912),(1504,1094493471136735379),(1505,1121529913046393045),(1506,1094493471136465043),(1507,851282596369686674),(1508,101167352135833),(1509,1089990971155439762),(1510,118210050842758),(1511,1085484072456257681),(1512,1080994218402029740),(1513,12618090910408166268950),(1514,38690090808160015501213752),(1515,8965964399367460831366),(1516,12802319643320634392602),(1517,101167352037427),(1518,9335174027911947329752),(1519,114363102445643),(1520,1139547609419415733),(1521,124258908258418),(1522,1121523865128444088),(1523,1139547610493157557),(1524,9335174030110970355889),(1525,9335174031760506552529),(1526,64986847187275520993853591),(1527,15975159623998677270554),(1528,1121523865061171369),(1529,1139544858761240749),(1530,1135041812513890484),(1531,76171514204269013099806900),(1532,8855306447427124691112),(1533,1121523863249158325),(1534,8929061902373466046630),(1535,104575551798932480008347677),(1536,931005870027791523546487750760),(1537,116008611299462),(1538,116009685147786),(1539,14429667463),(1540,972895730904776839),(1541,846779546028163211),(1542,114852675792881974466011165),(1543,1747432393037717551),(1544,1819489987075645487),(1545,120410617757883),(1546,102816485294234),(1547,133605831155925),(1548,981904030141407378),(1549,1094478076094881962),(1550,1094478076094660755),(1551,1121529913046163637),(1552,4908912642396202648349303235002568),(1553,70729097265498520043225243),(1554,103366643761299),(1555,94905289007702009469853725),(1556,888879638002563292213115723846),(1557,977399328853729337),(1558,9187460452737296728210),(1559,13355929156955920621615),(1560,968388282987135111),(1561,1139531116342476954),(1562,1630433364417462314),(1563,1103514961828012178),(1564,972895730300936330),(1565,255045269358192319330250965014),(1566,1121502422369714342),(1567,13356577678601401155658),(1568,941365585442832528),(1569,128106997809320),(1570,117657945710681),(1571,136349643120727),(1572,9298023808193931870364),(1573,9298023808193931911324),(1574,1089987120784113843),(1575,6899906535768877908119),(1576,134704335896755),(1577,73148055835488931839885447),(1578,12885418043),(1579,98416425255046),(1580,8966135548799832473746),(1581,9187311815255613735056),(1582,114852675792886373519163437),(1583,8486470663288824971398),(1584,73146875104243433853862034),(1585,73450582456316567458594962),(1586,136353804386393),(1587,18438037404183536125165574),(1588,8597218685024632193230),(1589,338961948975591245474855358221814965919890),(1590,14429642890),(1591,128646820257835),(1592,1695850),(1593,623997044361362729972153049255),(1594,968391031765778567),(1595,128655343083563),(1596,1630427866859126826),(1597,599232499111764944048062873734),(1598,1121514518809747640),(1599,13651113095330943262802),(1600,40213893416909664665295346865459920922),(1601,1044952773643403353),(1602,6936818041062713122950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8a643c1dd0b5d 0x135c1f74c8985e6 0x18c43004c8b8092 0x5ac5b046319532) (w 0x1ffe3ff81fe991b 0xde2647c50d0a4d 0x16ec4034c9185e6 0xb341a383789927)) (q (w 0x325e1b08c92992b 0x14a264cc2cd06f1 0x2ec5354c9b8716 0x32762dd880094d7) (w 0xaac004809118bd 0xb340a54c9f8472 0x2341344ca185a6 0x9a400281749947))) (q (q (w 0x329e1d384a2994b 0x4b2654c16d15ed 0x23c30340f381e6 0xaac1418ca29957) (w 0x290c6394ca3825a 0x2ff44f485c502c2 0xa2408f82d705ee 0xe2c215892a9487)) (q (w 0x1ef4429887b10c6 0x301402683cd10fe 0xa940958607088a 0x31ce08f8041018a) (w 0x24844c088dd10d9 0x31cc09688dd81c6 0x268c0fe816b03c6 0xd542e285c10b8e)))) (q (q (q (w 0x290c30e8807046e 0x47c1b082f70512 0x78e09981390632 0x3145fe8c17097d) (w 0x32a42b082ad028e 0x191c1e285c51346 0x78c5678807046f 0xb5c1b082f7026e)) (q (w 0x47c64b86bf023e 0xd8665482ac83c7 0x78e1ac81e31081 0xd661c589671691) (w 0x21fa4b3c67112d1 0x242c2484969992e 0x19c4337838b0a7e 0x17542b48a8a9217))) (q (q (w 0x218c215838b083e 0x255c4bf87bd10fa 0x14fc31e87850f1a 0x10444186710cde) (w 0x171443d885303c6 0x4e44b485c70b82 0x255e62a82390562 0xbdc4ab87ff06f1)) (q (w 0x2a9a4abc5c118aa 0x23342ea841f0ad2 0x124438d897f0e1e 0x21f4431842b0716) (w 0x19bc45888531106 0x1ef40f180410ce2 0x4b4366809d10f6 0x4e44ab81ff008e))))) (q (q (q (q (w 0x171462a811f12d2 0x52a2b4c5c70b82 0x14fc45145d594d6 0x19bc4634957911e) (w 0x290e2e38852918f 0x315409c87bd0856 0x2d2664b887f1517 0x31ce05d8007193d)) (q (w 0x2cac24684470e01 0x1c4438e86b51102 0x1d0c61480cb15d6 0x231c29489670562) (w 0x1f5442988630716 0x19bc44188b110f6 0x1d408f80410ce2 0x5ac0a681e318e6))) (q (q (w 0x4dc08f856902da 0x171c4b48b4918aa 0x2cae49086cc80eb 0x317c251847708d2) (w 0x31ce0b6816b018a 0xe9c490838108d1 0x31462f8c730d9a 0x15a40b6816b10c6)) (q (w 0x31ce03a85c7023e 0x21b404e89210259 0x22041c5835912ce 0x31cc458887b10a6) (w 0x78c0b6814d0082 0x25a408f856902d6 0x11c434443598b8e 0x1a0435a848d0c6e)))) (q (q (q (w 0x294065871d0f0a 0x1d0c4558c290142 0xcc4bc8967118e 0x1f5442980090716) (w 0x19c433788b110f6 0x25a45a4814d0082 0x315409b81e300ea 0x15a40b585c702da)) (q (w 0xce0f18883023e 0xc6446e80690295 0x1b3412b85c106f2 0x325c11c80c50556) (w 0x4cc2b4816b02c2 0x47c1ac85c718aa 0x1a2a019c03310c6 0xcc4f4407580b6))) (q (q (w 0x2861fe854c8067 0x191a052c5370c01 0x5245fc40cb8aa2 0x30463041e3828e) (w 0x2ff40c48175000a 0x1dc0b5800886b3 0x153654589e887fb 0x15a63de842b10a5)) (q (w 0x95c3108ca90551 0x1ad61a786688d13 0x47c62a82cd1271 0x2d1a3a1c9e90066) (w 0x24844e648c78176 0x8dc56748dd8012 0xbdc0fd82a918d6 0x4b405880070b96)))))) (q (q (q (q (q (w 0x27a40838133023e 0x8de3a1803318aa 0x220a4b3c5c710b9 0x17541fe4237846e) (w 0x25a609582ac8bab 0x1d0c08f82370ba9 0x27a462a8221043a 0x2f4c43142378066)) (q (w 0x2a2e44085d590da 0x2dba5a3c1fb0551 0x1dac2ed89810a7a 0x1c6c075844d12fe) (w 0x2a2c43687ed10c6 0x804020866f1102 0x31404e82370a9a 0x4cc08f85cb0d12))) (q (q (w 0x27a4110821d0296 0x220c62a87430066 0x1a26141814a846f 0xab415588831952) (w 0x315410e8221046e 0x27a4019811f0e86 0x7ec15642378b96 0xddc4f48033023e)) (q (w 0xf4c26847438066 0x1d0e3a18c548ed7 0x214c43d8b4d10c5 0x1c542e285c70ce2) (w 0x10433785db0ec2 0x15344f480330402 0x47c3a180c5013a 0x1062e2887a8067)))) (q (q (q (w 0x8dc019853f13d2 0x47e1e985768067 0x27a42dd803310fd 0x8de23d849e8067) (w 0xd4a017c3c9005d 0x21c18843c98452 0x25f43c883108a9b 0x27f2338c3390292)) (q (w 0x9744c14715845a 0x1e462d3866a8e87 0x27a631881670a2d 0x27f62d3862b1739) (w 0x162c2868af30cad 0x10bc5814af38cde 0x2e940c48b589607 0x15602a81e89693))) (q (q (w 0x2d360ff829f061d 0x94c0a54bf9836a 0x315610e8ba29853 0x2262630c47b0c5d) (w 0x21da635c89d0c16 0xde243bc7f709ce 0x31ce19c897d03ee 0xde2374c6b30dd1)) (q (w 0x145a64bc2e70442 0x14fc31c4c9f8b8a 0x32b622d85fe9953 0x26c650a89b11445) (w 0xc3a2c3cb790b0d 0x6c1554b7984ba 0xaaa657c25d16b2 0x6e00d81651852))))) (q (q (q (q (w 0x1e82658c62b0ccd 0x247433447a18cde 0xeec51446eb8dd6 0x1192514c49f094a) (w 0x2f443164cb389aa 0xa1c5e8c99d1962 0x32de0da81fe996b 0x32e61e083bf0c99)) (q (w 0x18ba1cac3950845 0x2bca65dc25d04a6 0x32c2579c60b0a7e 0x17ca65ecbd103c2) (w 0xf342714cbf96ba 0xab40b38c289983 0xc141bc4cc38556 0x19d43cb86e6998b))) (q (q (w 0x132c56586588dcf 0x230439587950f2f 0x2fdc5884acb91c6 0x1932664c55b198f) (w 0x1554665c64717ea 0x29c4614ccd85ce 0xa62461c2bf0952 0x1dbc2f94ccf848e)) (q (w 0x191c5a888e88edf 0x2d4616d814a91d3 0x11ec54b4cd185a2 0xc42317cbf50c5e) (w 0xbb43244cd3867e 0x335e060800899ab 0xc0a66cc7ab0c05 0x136c0718445131a)))) (q (q (q (w 0x30924c6c03309c2 0x62c0a54cdb836a 0x337615782ab050a 0x205a66fc2d30295) (w 0x1dc670c85502ae 0x2692671c14d0b6e 0x1b408b80950126 0xc0437286af00b2)) (q (w 0x179a02cc2050066 0x16d41f685a507fe 0x19840f385e680db 0x21442708663125a) (w 0x1f4402c80e301d6 0x1f9c18c87b7026e 0x1b4173817b0696 0x16ec40081a90016))) (q (q (w 0x8b42ad85b510ae 0x20a41a483470296 0x11c41be4059867a 0x17cc1d783f70916) (w 0x15dc2b9829d0bee 0x243c4c5852b0a4e 0x1b8c37088cd0ed2 0x216c123850d05fa)) (q (w 0x98c42a851712aa 0x5340b28169102e 0x2c41488570066 0x7d407189b880db) (w 0xcc02c8ce3025a 0x1b40ce8029002a 0x16ec40088290352 0xc6419e85b510ae))))))) (q (q (q (q (q (q (w 0x242ad82e7045a 0x1661a483470296 0x143461787730be5 0x7d2049c24700db) (w 0x2fa208bc5f30ee2 0x2d720b4c3790bca 0x2ed40b441e78a7a 0x6746518178840b)) (q (w 0x1425f802d017a 0x32e41c28439026e 0x189c2db85e70b76 0x191c326865f0c3a) (w 0x8b40b4855b067a 0x1874323437d840a 0x214c1e9886c8d5f 0x13460380088dcb))) (q (q (w 0x43c0018c5e8ee3 0xd8c409477388d2 0x1843d949b98066 0x18463f87c496bb) (w 0x222c123898c97d3 0x1b844c58be9103a 0x136c2228b5d0602 0x6a45ae498d9372)) (q (w 0x1644dc8c81131a 0x1dcc26d8107088a 0x1dc4071812b1946 0x201c21e84bf0816) (w 0x32e4620864d038a 0x189c2db85e70b76 0x191c30486610cbe 0xcf418c81370b72)))) (q (q (q (w 0x5a42da834b0692 0x156c357837d045a 0x10e41c24059840a 0x197c31385e71972) (w 0x8142ad822d02d2 0x8142ad80590c8e 0x30bc4fc829680b3 0x169c0a5416982ae)) (q (w 0x81602c82e705c2 0x91c1b1850d02d1 0xdf619e830e82d3 0x153c1fb84710e5d) (w 0x17dc2f983af030a 0x7d4293852b0aee 0x12dc28681a902d2 0x26a436b8769119a))) (q (q (w 0x55c12382970da6 0x2be402c416986c6 0x1cbe19e86668cbf 0x101c313813309f5) (w 0xd2433386410bce 0x81432f822900b2 0x296c0488a028ee3 0x1b2408481b90622)) (q (w 0xb5c2da85b90ee2 0x197c1a4878700b2 0x72c02a4771840a 0x1434123883080ab) (w 0x216a3b9c9990bea 0x26a43b987c500c2 0x1dce0ab829b0da6 0x20bc4458691199d))))) (q (q (q (q (w 0x27422284330ee6 0x114219c12d09c6 0x12c21946919372 0x16dc4dc869103d2) (w 0x15408385e70b72 0x4e4099843d09f6 0x179c20385b903d6 0x190c31385b50452)) (q (w 0xac433386090c82 0xd243c3805905ae 0x1dc464982050cbe 0x204c0d4881e80ab) (w 0xd2402a866a8867 0xe4a02ac2050cbe 0x24a433942058066 0x299c51484de8727))) (q (q (w 0xf14452443d88b6 0xefc452465f877a 0x19dc3d346918772 0xdc63347718066) (w 0xcc548477383ea 0x149c3048a4a8f8b 0x243c39f863911de 0x9645944929916a)) (q (w 0x26e60dd8b78931b 0xdb24fcc9c710a5 0x2bc0964a4b841a 0x2d76122829c9523) (w 0x2fa648c862912c9 0x214a620c13913f1 0x1ebc4234c6780c2 0x64411847af9422)))) (q (q (q (w 0x19fc33e889a98ff 0x338e2c58c2e9903 0x2de2478c2bb11e1 0x52a672c33b0372) (w 0x180a673c2e305d6 0x16140e34ce984ba 0x52451d4ceb9346 0x19dc21589869477)) (q (w 0x2f665ec84cc8857 0x1e02468c8d10c71 0x9e430b8ced9772 0x33c605a82ac99df) (w 0x57a679c5e917f9 0x5720afc1f5001e 0x1aec0af40138026 0x30a4154415d8d0e))) (q (q (w 0x97c555860682bf 0x33de3b4857299eb 0x230267cc16b1341 0x33dc3b84cfb8066) (w 0x2fbc3394cfd8b16 0x151e2a3852697df 0x230267fc21b0b65 0x340e3ca8d01804a)) (q (w 0x2a642324d058cae 0x15b42664d078c0e 0x1c943cb456d8cb6 0x5340ff4797925e) (w 0x342e17086489a13 0x139455b4d0d8c42 0x343e238861a956f 0x2d4a35dc6bb0d0d)))))) (q (q (q (q (q (w 0xcc4fa4b538c12 0x3446012867293eb 0x1f12689c61d0cd1 0x19ec6544d15848e) (w 0x34662ae864e9a2f 0x2c32685c6291a15 0xebc2a74d1b841a 0x195a2a7c5270a56)) (q (w 0x149a59acc2f166a 0x6a426c4d1d8a26 0x347e11d84d98066 0x343e2f98d0f0bed) (w 0x1a3c35b87810a1e 0x145428c450f8d0e 0x1ade2aa88e88a2b 0x98a0d0c1a103e9))) (q (q (w 0x188c33448e98122 0x16f428d853a9a43 0x2f3e21c8bce9a47 0x52a692c1a905f9) (w 0x2c32693c22f0456 0x1fc1274b0d804a 0x93e019830105fa 0x34a657b82831569)) (q (w 0x34ae14382850ccd 0x2e9a696c50d0bed 0x2e9e35c86af078a 0x1abc68983c51631) (w 0xf143244d2f8d72 0x34c65b786290ac2 0x1862699c2571651 0x11ce31c863d08e6)))) (q (q (q (w 0x166a30ccb1b0b35 0x1e046874b1b87ee 0x236629f88d89a6b 0x14343d1874f0aed) (w 0x1a3c3a5854e9a6f 0xa0414282a89a73 0x27de1e989f69a77 0x1f8269ec16117f9)) (q (w 0x82c4ec4d3f8576 0x3f60de80fc93b3 0xc4418b81d906ad 0x350e3458c109a83) (w 0x85615b821506dd 0x1f9a19bc6e9066d 0xe2c4e746e98662 0x17ec2fe81709a8b))) (q (q (w 0xe142ae864c82e3 0x35262418cba9a8f 0x352e46086ed1311 0x12fa6a6c67710fd) (w 0x1924323847d078a 0x1f7441187cc9a9f 0x1f7450d87ce8f9b 0x208e51987b48fbb)) (q (w 0x192250dc20d0f3d 0x1e0a519c62905c6 0x16943354d518c3a 0x233a6a9cb19070a) (w 0x1e426aac1570716 0xaec3d84d578686 0xdac1058d598f8e 0x16045974d5b86da))))) (q (q (q (q (w 0x121c04d4b2f8096 0xcc444e4d5d810a 0xac43264d5f8fe6 0x358e11d87c49ac3) (w 0x2ff23c8c34d0f21 0x16d442b4d6582ce 0x35a62a8864c9acf 0x357a6b5cc291549)) (q (w 0x334a6b6c36b11c2 0x2252669c14b1852 0xc1d349c19382 0xcdc13888ee874f) (w 0x35c61a189b89adf 0x23c25dec3b31779 0x286a6b9c67d041a 0x32ec3244a1b8cfe))) (q (q (w 0x35de0a683929aeb 0x35e628b816f0011 0x14aa64dc1571935 0x9641884d7b8716) (w 0x34fe69f87f69afb 0x35fe40b82bb10b9 0xbae17585550c8d 0x47a6c0c4f30cd5)) (q (w 0x8ac3db4d838352 0x361e03289a49b0b 0x17fc300809111fd 0x362e31080ca9b13) (w 0x3b607680ef0d15 0x191a077cba91a8d 0x17e43234d8d8c42 0x364627d866a9b1f)))) (q (q (q (w 0x323a6c9c1d70295 0x8b40a54d9582ae 0x27f26cbc33d17a2 0x32a441b4d998692) (w 0x2672654c82f1066 0x22426cdc149068e 0x2f226cec8330352 0x5241194bc98476)) (q (w 0x3641564d9f828e 0x368e0ca8b0a9b43 0x19a26d2c22906f1 0x36a63148da79a9e) (w 0x2f826d5c38b1111 0xfbc1ca4dad85a2 0x36be07b8312872b 0x18da6d8cd3b17f9))) (q (q (w 0x1e9445a8a890b9e 0x344c4f187028b9f 0x305c3c147038c3a 0x1ae41e28c429b67) (w 0x157425f4db58d5e 0x36de35786b9182e 0x36e630e8d4f0e05 0x26e26ccc1491b31)) (q (w 0x7c62f4dbb8676 0x181a6dec2ad094a 0x363a6dfcc3d0a6e 0x14c44524d8f8a5a) (w 0x126429d48a59622 0x32b4452863f054a 0x229622d8dbf1b1e 0x23cc1c1848307a9)))))))) (q (q (q (q (q (q (q (w 0x36fe62886469b1f 0x27a60a389e91551 0x1d0c6e0c5370a2d 0x9741558a4d05ae) (w 0x2fc06380089b87 0x371e1e684dc9b8b 0x372644e8a6d1131 0x372e41c81a9112d)) (q (w 0x35aa6b2c1471ac9 0x19c26e6c2d70792 0x14cc6634dcf84a6 0x37462de82d71b9e) (w 0x332616981471991 0x2b7a6d2c3491b49 0x169c11485e711f2 0xf7c699814b0692))) (q (q (w 0x23e62db805511fa 0xab42ff88a515b5 0x1554299852d1b72 0x229630e86af0d72) (w 0x17fa47ecbf31339 0x2fce30e86b915b6 0x13026e9c3491759 0x375624f84a50776)) (q (w 0x28aa6ebc61d15ed 0x130445c837f07de 0x22e6001839d1872 0x1b526ecc53f17a9) (w 0xde26edc2af1172 0x37761548aa50312 0xd242d0862b1ba5 0x279c11b862c8c57)))) (q (q (q (w 0xb4c6578008846f 0x34cc534814b0f26 0x11c2e48dbb0b0a 0xcf45bc825d0622) (w 0x8dc51486688c5b 0xab40c48c289bbf 0x37326f0cb0b0556 0x12641d24de39992)) (q (w 0x6a46bb4499803a 0x37960f082329aef 0x1e543a7823b1669 0x2cd646087a309b2) (w 0x379e6cf82890d7d 0x5d26f4cab517f9 0x32945fe4deb803e 0x31ac2184ca5954a))) (q (q (w 0x106a6f6c8991122 0x223c44588870c16 0x375c6d0441b9112 0x1c0a445c2d50d72) (w 0x12ec25c8783125a 0x222c2aa85530a5a 0xb5435786b90c3a 0x52a02cc2d500b2)) (q (w 0x9742de893b1b9e 0x2a2225dcb5902ce 0x14dc31847038b16 0x16f412e8b591b9e) (w 0x24672814a9117 0x9742de89e90ce2 0x2a264898d6a8ce3 0x248a672ccb915bd))))) (q (q (q (q (w 0x116c0ba8003021e 0x2bac0628dbd055a 0x1c4638a5e9ad7 0x285443948c784d2) (w 0x35ac06a82ac9b43 0x3560788257018a 0x191a6b5c1eb0b91 0x1da6f7ccc71bce)) (q (w 0x179a6f8c00902de 0xdfc65c85b18b62 0x2d242ad8931097e 0xb5c6e683c9187a) (w 0x18c454c80c50162 0x16d46e783df1b86 0x378a1e4c25d0b6e 0x18442e4de38b6e))) (q (q (w 0x10046454df38f8e 0xbe0cd802e9917 0x1eba145c28b1ab9 0xcc17f47af83d6) (w 0xc06019830085ff 0xbf2181c0330605 0x141428842fd8066 0x33fe33f8cfe8a23)) (q (w 0x18aa6aec0551b31 0x2242a6462b8292 0x33360a38ccc8a9b 0x2bea470c67f11c1) (w 0xd744c44afb8cf6 0x8561ad82149313 0x27f2664c0551991 0x76466e49fd8292)))) (q (q (q (w 0x2f660198bd899bb 0x276266cc26119b1 0xd8c6b949d986ba 0x2a4e0198a929ae7) (w 0x2fba478c35b11e1 0x141c6aa4bef8066 0x331e16b8cc68a0f 0x333a2f6c0330bd9)) (q (w 0xd744704ccf8066 0x14162828b8e91c3 0x27625c7c0331a49 0xb3463949d98cfa) (w 0x140e281899e98e7 0x261a478c67d11e1 0xd8c28349878cee 0x12c21185c88a0f))) (q (q (w 0xeec65c8009150a 0x12ec57b861f097e 0xc5c5ac8caf1262 0xeee12e83110676) (w 0xeec4458a090c61 0x4ac18883170672 0x97409b82ab15d6 0xc440958dc28777)) (q (w 0xeec65083731372 0x75c52a43bb84ba 0x37440af44bb9746 0x37b4444415f999a) (w 0xe0c5aa488b9136 0x24c6501846708f2 0x2e940828a8513d1 0x32bc12e86710012)))))) (q (q (q (q (q (w 0x28145e6467195d6 0x36424cfc0c50212 0x7040258c8709c6 0x189c25f837f00ee) (w 0x654323864d13f6 0x12ec0a5825b0312 0x4cc19e8b3b0622 0x281602a8b0b026e)) (q (w 0x32f2504c1dd0295 0x5341534aeb9b3e 0xd1c6cf8c9896ab 0x341c2c28dc0974b) (w 0x4ac0848101055e 0xcf412e8b790622 0x34962bc8516999b 0x36e46a78db71562))) (q (q (w 0x71a452c8a50c3a 0x24745144d5583ae 0x32c4334840d0d9a 0xcf45d280c5046e) (w 0x5bc45c85c89b23 0x278408481010012 0x29345bc8311008e 0x31419e8d9104ba)) (q (w 0x378245cc1370272 0x23e44fe4d9199be 0xcf46e78d91028a 0x31346de4d918b6a) (w 0x366666f8c4d8556 0x326415585e102e5 0x35746cc82cd068e 0x1fc20b9cd910b72)))) (q (q (q (w 0x267c25d4db981d6 0xab41558de104b6 0x152432b4dc1818a 0x22d449784e90c6e) (w 0x1e943d186e7058a 0x182c019832b14da 0x162c638885289d3 0x1e344bf8afb0b66)) (q (w 0x220c458887b0c6e 0x31c62e189f88a93 0x7ac45387bd0a92 0x4e444188850c16) (w 0x4dc4318c471102 0xb2c581454990fe 0x175c2ed86150c26 0x2cd2581c6370c7a))) (q (q (w 0x2cd6019832b0b16 0x22d45818c711161 0xcc3b887a512fe 0x229c2a483bb105a) (w 0x4e43de81eb10fe 0x4dc62387d51106 0x319a2a4c88510c6 0x4e43de8dc38b72)) (q (w 0xc4a2a4c5491ba3 0x7842be8de10256 0xcf46588b0b15d6 0x24aa575c139174a) (w 0x214c2b486e5070e 0x14f445885c30a76 0x21f428d844d11f6 0x1b24493829f10da))))) (q (q (q (q (w 0xb4c504814b061e 0x32c42c48aeb0562 0x4dc6238883067a 0x21fc4538ba51102) (w 0x163c0a148fb8272 0x18342df86fb10fa 0x10b421782c50596 0x176c5ea863710a6)) (q (w 0x1e9445a85d70b66 0x214a162c7a712fe 0xb1445880610b86 0x229c47d882d0066) (w 0x4e43de81eb10fe 0x4dc62387d51106 0xb4c585442d9102 0x23ee29e85e68c1b))) (q (q (w 0x10b2493c5b910a5 0x218c09c87bd1b86 0xc64127442d8a92 0x18242c4858f0cce) (w 0x234c0a88afb17aa 0x214c2e1887b1162 0x19cc3b0869900c2 0x220c0d483931182)) (q (w 0x16fc633492b8066 0x229c495887d15d7 0x21fa495c7bd03d6 0x3334416892b1b86) (w 0x311c2a4842d0bd2 0x4e409b87bd10c6 0x365c306442d851e 0x32c459d8a0903ba)))) (q (q (q (w 0x7cc2934549867a 0x12ea0f9c50d0ae6 0x14cc0af8077020a 0x23040f9887b05ae) (w 0x175c3b088ab130a 0x37bc2c588a70a7a 0x221416b8de310fe 0x57e43e81eb1102)) (q (w 0x229c07885b710fd 0x19cc26c806b0476 0x20b4019832b0352 0x4cc09c87ed02be) (w 0x7ac442842d05ae 0x2bac3de415f90fa 0x57c306c1390a67 0x13ec203842282bf))) (q (q (w 0x7c2e48aed1916 0x37841568df103c2 0x276c0848101020a 0xbdc0998a050256) (w 0xb5c58588fd0c4e 0x35da495c055067a 0x24ac4168bfd0066 0x229c5d282d710fa)) (q (w 0x10b40af805510fe 0x4e43de8aeb03d6 0xeee1e483ba82bf 0x21fc11d85b701e1) (w 0xb5c0f58b3509b2 0x20b444287ed0656 0xeec299887d0266 0x4e40f5842d02be))))))) (q (q (q (q (q (q (w 0x3c402c88a481e3 0x16621682d702be 0x22ac4c281f31181 0x3c62c58afb0ec2) (w 0x1fe20afc50d0a05 0x260437341f381d6 0xeee4418881110a 0xcec1e4c3390295)) (q (w 0x51c0ca8cc6885b 0x2f4c1c5886e914b 0x162c57d492b8922 0x82447a835e940b) (w 0x20b2104c58b19c6 0x2f521afc87d09b2 0x21ba47acc451162 0x201a575c7ef01d6))) (q (q (w 0xc140ff4b358442 0x201c0b08bfd0552 0x16459a8379028e 0x2f6c3b74b3585a6) (w 0x182c2c5850d029a 0x1e2445f476f95e6 0xa94186478995f6 0x25a64b48312917f)) (q (w 0x5ac4d0812b117d 0x20b41bb81f912d2 0x182c2e748bf8066 0x221443f887d130e) (w 0x260410088bf1102 0x173e09b8c650266 0x20b245fc25b0011 0x23d46e449698066)))) (q (q (q (w 0xac40a58bf912d2 0x2cd42e78c9906f2 0x4dc6328059100e 0x182c3c445cf9106) (w 0x21fc43e887b0b16 0x319410088851102 0x250c05a82a68f13 0xc441878c730216)) (q (w 0x8740a5882d1852 0x2812153c80706f2 0x21fc43e887b0ec2 0xa9c01988c1110a) (w 0x8042e78b350f12 0xa9e441805906f2 0x20b411d81b5061d 0x22c428680330f42))) (q (q (w 0x21f443d860b14da 0x52c442888110fe 0xb5463282cd0562 0x201c59a82a71106) (w 0x16440385c500b2 0xa9e02c88070b82 0x20b2000c0010499 0x21fc3ea87ed09d2)) (q (w 0x319421688851102 0x2cd409981371106 0x93602c8c93054e 0xa9e3188c7316b1) (w 0x97440389a30e86 0x173e49c880689d3 0x201c2e78257168d 0x173e1bb8059049a))))) (q (q (q (q (w 0xcc44188f510fd 0x1e2615882d5105a 0x173c02c84e906f2 0x13a44b445cf849a) (w 0x1bea502c24d00b2 0x84c0a183f9085e 0x2c0c1658a1511ae 0x4e43de87d510fa)) (q (w 0x23043c287950ec2 0x234c13c88850c26 0x319418c853f11ea 0x10be09987f28597) (w 0x21fc43d82cb1105 0x235c0388afa8597 0x281416546138b16 0x173c02c88070b82))) (q (q (w 0x1ef4309887c8597 0x14fc4608761027e 0x220c43f888510f6 0x201c2e082cb12d2) (w 0x1714126805909d2 0x2a9209fc059100e 0x9743a185bb13d2 0x324a126c5b50a2e)) (q (w 0x3c209fc13f00b2 0x220c442887d1162 0x3c6440887f10f6 0x21fa165cac90551) (w 0x173e09c84e9914e 0x17d2078c80701e2 0x8ec22285b3132e 0xaac6de860b1162)))) (q (q (q (w 0x21fc441888510a6 0x3142e787bd1102 0x4fc07885bf0272 0x182c45888d08c27) (w 0x220443f8883110a 0xac409f823911a3 0x18c24cbc61311eb 0x27a612e85171b9e)) (q (w 0x27a46dd8ca10ce1 0x5ac5e64671932e 0x265e0628239055a 0xab412981610295) (w 0x23424f4cc550556 0x265c06289e90562 0x14aa502c671027e 0x9741534a6d8e76))) (q (q (w 0x170428b8a050e86 0x7ec5b042a78ce2 0x24e409f8255018a 0x3141554255854e) (w 0x4fc07882550ce3 0x20c43b7882e84ab 0x1dbe01988351066 0xa940488b150a51)) (q (w 0xa045fe8269029a 0x1cfc29f867104d3 0x281618c876f0f4a 0xaa4237814d0a8d) (w 0x143411d824116fa 0x1b9c32b85910b26 0x31ac448888b1066 0x1cfc20d8a051132)))))) (q (q (q (q (q (w 0x1e8c3d287951352 0x106e18c876f1182 0x1e9439f82690595 0x255c41c850d0066) (w 0x228444e8897111e 0x150c2a088ca84d3 0x6946d8814d0a4e 0x15cc308860f07ea)) (q (w 0x23343b486570cb6 0x1dc42c5850d0f2a 0x223441b889519f6 0x9a420d889f1136) (w 0x4fc15383790632 0xfc5bd425584aa 0x15c42b98afb02fa 0x22ac4c2897f0a4e))) (q (q (w 0x1e843c2878d04e2 0x143403781cd1952 0x52c305853f0b16 0x20d44198831105e) (w 0x7ac46880331072 0xa9c16682d301e2 0xfe44182550562 0x2852037c2a712d1)) (q (w 0x1ef2078c3191302 0x3c409ec13d00e2 0x1824656853f11ae 0x8041bc83190cae) (w 0x21f409f858b15f6 0x23043b08795110a 0x21ec01f851700de 0x3c63048cac80df)))) (q (q (q (w 0x20b2037c06f10fd 0x30343f64255854e 0x235c2c5813d1302 0x18e43048cad0066) (w 0x25fc3c287950bae 0x95401987711182 0xfc28b813f0b16 0x21f429f806f0562)) (q (w 0x363a09ec87b110a 0x956656845b0b8e 0x309c11d88d510e5 0x2fba134c32b09b2) (w 0x21cc27380eb0ada 0xcac134880d04aa 0x19cc34c8891113a 0x1e8c39288c10f2a))) (q (q (w 0x4f4419842f0066 0xa9c28b813f00de 0x3c443b406f807e 0x1fdc1958c0d0cae) (w 0x4fc46087950266 0x22542c588370066 0xfc03788a31136 0x201a01fc2a70a2e)) (q (w 0x1704309406f8b82 0x367c1ac40f1807e 0x17042df80d4827b 0xfc153813f01e2) (w 0x3472078c8f501ab 0x1bec347873702a2 0x12b425586150e02 0x37640e686390b2a))))) (q (q (q (q (w 0x52c3ea88b110a6 0x2334460878510f6 0x20b42f4877112fe 0x2ffa12ac2b10ace) (w 0x232439182ff15c6 0xb54166825484d3 0x35411c85bf05a6 0x3c42e08807027e)) (q (w 0x221443f82a7007e 0x3560a38d3c807f 0xfe4418133007d 0xfc078c13918e1) (w 0xcac1dd4255900e 0xa9e44287ed105a 0xe12165c2d31ac9 0x171412a43599666))) (q (q (w 0x6c5e6403f807e 0x9560628913055a 0x23145be84a71611 0x143412a82b10472) (w 0x21ec440887d0c16 0x4fc062803f0b6a 0x11146e34255910a 0x1bfc5be857701c6)) (q (w 0x19cc34c850d0352 0x27ac01987a30e9e 0xcac15386e709ca 0x22043f680330c16) (w 0x4cc416888510f6 0x220c12a803f100e 0xd7a12ac03f0b6e 0x235443642a79432)))) (q (q (q (w 0x13645f7823b01d6 0x1fb443e832b0352 0x201c28b882d110a 0xfc126813f0b6a) (w 0xfc2db813304aa 0x35616980d4827f 0xfe01f85bb027d 0x377a09fc059100d)) (q (w 0x28241be82a10dd6 0x32f40a28ba30b56 0x373c2a48bd11962 0xddc6e0424d867a) (w 0x337a12ac03f027e 0x18ac12a8b0b1932 0xfc19e813f049a 0x16fc45c8ccc827f))) (q (q (w 0x4fe01f813f0c5a 0x27f40a582cd1511 0x3332126c33d0e2a 0x1e4c00480c11b22) (w 0x145c1888607008e 0x9342da825d16f2 0x4fe01f833d027e 0xcf465e81f912f9)) (q (w 0x32c45048b4c849b 0x9345858c9905a6 0xfc09f85c1067a 0x6d4554814a849b) (w 0x2de428b8b2903fa 0x16ec12685c104ba 0x4fe01f833d027e 0x4f61bb81390279))))))))) (q (q (q (q (q (q (q (q (w 0xe4455341fd827e 0x16cc2c683b10956 0x2bec6ec850d0bb6 0x1f5443e87bd1162) (w 0x21fc440887b1106 0x25fc40381390b9e 0x8e43d287a70e7e 0x12241bc82b105aa)) (q (w 0x7f60fe880700b2 0x21ec43e88b1191d 0x1cfc126c87f1102 0x25a46d887a5029a) (w 0x7f609f81fd06e6 0x326412ac0c51b31 0x7f42df862b027a 0xfc09f880700b2))) (q (q (w 0x16fc3158254827b 0x4fc403805903fa 0x4f601f813d068e 0x5340fec0c50559) (w 0x20b443e81a90726 0x1644b483790402 0xe6a12ac13f100e 0x375422d8ddb0bf6)) (q (w 0x145c59280c50266 0x1642e4825505aa 0x183401f813d100e 0x314153413d900e) (w 0xdcc306880700b2 0x4fc403813d0632 0x22c410082c4827b 0x1f543de83471932)))) (q (q (q (w 0x52c43f88811106 0x4e409b8c6512d2 0x4fc06a803f00d2 0x67c17e4255827a) (w 0x8ec0ff86990632 0x584554867306f2 0x25a4416814b0442 0x145c6998069027e)) (q (w 0xfc12a813d0b82 0x25a212ac13f0f12 0xac403442a7827e 0xb1643d814b1bb2) (w 0x314156814d0499 0xb343d2873f04aa 0x3541538883058a 0x21fc01f813d027e))) (q (q (w 0x7f2126c13d0b82 0x220c16282d302c2 0x9344b485171a66 0x4fc12a813d0b82) (w 0x14920fec87f007e 0x14343d2873f15ce 0x21f445888810066 0x7f4253882d10f6)) (q (w 0x4fc09e82550b82 0xe1c288886c849b 0x127c251856908b6 0x1c4442980c50272) (w 0x20b443e803311c6 0x9342e384a70b82 0x7f409e8255027e 0x3ac282413d90fe))))) (q (q (q (q (w 0xaac18c8d1e83fb 0x5cc47c82d30e2a 0x16d443e882d018a 0x201c09e803f00b2) (w 0xfe09e85bb027e 0x171401f80f1100d 0x7dc187403f807e 0x11fc6ea40598552)) (q (w 0x2f0412f80bf0c06 0xb2445b40f188be 0xf9408384e0827b 0x9743688a4c827f) (w 0xf9c1f285c882e7 0x341c33084e0849b 0xc5c28b804b14fe 0x334a12aca850622))) (q (q (w 0x952153c3130686 0x6e4669425584ba 0x1c12a42a7854e 0xb1645f831084ab) (w 0x31ea16ac6c306d9 0x33b4239435f8bd2 0xeee22b86028723 0x20ea20dc4f309bd)) (q (w 0x10be422883f0ed6 0x502255c7070a21 0x121c09444ad8162 0x151e1ae8d4a890f) (w 0x11a41c08477194d 0x15b62268d2c8a93 0x181a2a4c54918bd 0xaaa2c6c25f0f26)))) (q (q (q (w 0x1bb43b342cf859e 0x1c39e45919182 0x165636482c50096 0x1cf2162cc0b0589) (w 0x2aaa1f3c00707ce 0x31424f45b38122 0x183e0468caa8b9f 0x2d52309c50d023d)) (q (w 0x1b342ca46158562 0x18e612089d08c57 0xde235ac9e30d69 0x145b046c3860e) (w 0x1b9e060812c8da3 0x314a37fc743195d 0x41c0964707800a 0x1cde0de83168e2b))) (q (q (w 0x1ca3a1cc7d0709 0xeea3b3cc7f032e 0x117c30343bb8c46 0x279417a476b84be) (w 0x1e2612d85a28edf 0x43439e478d8216 0x6a4180473d800e 0x246e28aee8f43)) (q (w 0x8342eb480d8a36 0x21de0a6853a906b 0x23ba445c3e50e79 0x287418b489f82ae) (w 0x22ae11f88ee9143 0x2f1245cc47707a9 0x1a4c30040bd817a 0x1812349c64914c6)))))) (q (q (q (q (q (w 0x128a465c4790906 0x1f7440a45318a62 0x217c282887891a3 0x7cc43c48d5912e) (w 0x23d639a850483e7 0x23542658da110e1 0x23e6012892f0e4a 0x19d633a86771135)) (q (w 0x13f2489c03316d5 0x4c43d9497d8266 0x1cd6012873493d7 0x15d428282fb1429) (w 0x23043b4872b0f2a 0x19dc019877111c6 0xbee1e980250b16 0x2b2a502c0c318ad))) (q (q (w 0x286601280331ac6 0x2a261bf838109f1 0x2e3c2bb8add0991 0x1c8c46483d30352) (w 0xc02554c025130a 0x23d443e4aab922a 0x2a8247ac02510a6 0xbec4224ac98ab6)) (q (w 0x171440342fb908e 0x21f42c5887e9597 0x1b32571c65b15bb 0x3ac50c4ae78246) (w 0xc844204a198656 0x2bce22f826295df 0x2c0e50a8aa90f29 0x1412584c0890e61)))) (q (q (q (w 0x33ea48dca151236 0x14bc2ff4b15804a 0xb845794b338c8a 0x2b3c32485ff0c02) (w 0x2cce599849c95e7 0x943d1892f15c5 0x21fc581887c925f 0x214c4368acb15de)) (q (w 0x2b8e27285bd0b6e 0x8ec2648915171d 0x18242ff8601088a 0xf4c55487950cb2) (w 0x94420887d0642 0x214c2dd88071232 0xc8449749158a2e 0x245417d803309ca))) (q (q (w 0x139457188531232 0x9468d42fb90da 0x21fc2e08807122b 0xbee17d88410b6a) (w 0xbea497c1370981 0xf4c53c42fb92fa 0xbee17d888492fb 0x2f424f80c518b1)) (q (w 0x257c64088469553 0x2de1cc80b692bf 0x31408783a70945 0x1d7c43e410f8d9a) (w 0x21b4571c4e5074f 0x1114577c85312ca 0x7f60fe87ec9607 0xcc3d1872510fa))))) (q (q (q (q (w 0x2f6259ac965004a 0x1b940d480eb063e 0x2d1e012887d0fda 0x2cd64368b3510a5) (w 0x7f25aac0eb0fd9 0x9401987a30e4a 0x2cd62728b3496d7 0xd64222896515c5)) (q (w 0xcc42984f709ea 0x2b8e17d8b3510da 0x2aa4222803315dd 0x2b8e17b8ae30a2e) (w 0x9dc03c82bb15c9 0x73c08c8bff06d6 0x1e7c35687250dea 0x1e8c33987c517de))) (q (q (w 0x21043f680eb063e 0xcc2f484e51106 0x16d44af4079804a 0xe4203ccae300f2) (w 0xc6c2da887f1162 0x1944019836b06de 0x4bc3ea42779106 0x1bd43c282770592)) (q (w 0x17a42de86731182 0x220c4b28ae30066 0x1e401282fb1082 0xdfc5db407990da) (w 0xe4606386b084ef 0x940198ac50fd9 0x1ac610683688d5b 0x22b2298c0c50a61)))) (q (q (q (w 0x14bc1cd84a3050a 0x14c447f89550776 0x187453186450d72 0x23fc30043bb817a) (w 0x2f41dd8517021e 0xbdc13b86b90c3a 0x1cc205ec2fb00f2 0x145c634860108be)) (q (w 0x2f458c8553135a 0x187432286b905ee 0x34aa05ec2fb00f2 0x31428c82ed0af2) (w 0x9dc2da86948777 0x2c3a298c5bd0c3a 0x210443f867f0ad2 0x26b459083ba8af3))) (q (q (w 0x14c427b8b19077a 0x191453186b9017a 0x1e617d80790c3a 0xe6c1a3810f04c5) (w 0x17fc22f8601164a 0x1e417b85b70a2e 0x214a05ec27705f6 0x43e4b1887d16d6)) (q (w 0xeee24e85351551 0x2f4272810f10d9 0x43e0998078817b 0x6642f340bd817a) (w 0x8a40a541999662 0x2b7c0ccc199045a 0x1894507865d04ee 0x2f603c82fb017a))))))) (q (q (q (q (q (q (w 0x21b21ddc3bb1535 0x14c62228853074e 0xcc27289630776 0x43c13b80bd05ee) (w 0x43e4b186ac817b 0x111408781391579 0x16d413b85bd1536 0x2f42e0880709ca)) (q (w 0x2f603c813300f2 0x154c29787410709 0x374c3c38517081a 0x2bcc170814b176a) (w 0x187435c864514c6 0xbec17b8079017a 0x2f65a3884080f3 0x21b427285bb100e))) (q (q (w 0x6a463c410f8b6a 0x111430488070bfe 0x1d7c462874f0b76 0x1b9442980330f46) (w 0x1f54164802510fa 0x139444188410966 0x259427b8079094e 0x16d443682fb021e)) (q (w 0x21f40fe8852821f 0xcc27287a30e4a 0x239c42341fd804a 0x43c4af81fc8777) (w 0x234c54087c483fb 0x21ec075831f088a 0x21043f6887f0d5a 0x944af80331106)))) (q (q (q (w 0x129c27281fd0b7a 0x7f64368079021e 0x31411d88e51035 0x18245148603013a) (w 0x13943af88c5088a 0x9443e88530066 0x14be44187d50592 0x14bc2de8dd910f5)) (q (w 0x21fc25987d50592 0x129c01988831082 0x13dc087895f00f2 0x21b401282fb03fa) (w 0x7f63e6836e821f 0x11f413b892f021d 0x43e087813300f2 0xbfc11d8c9f12a9))) (q (q (w 0x1cb40d48699100e 0x1b94075850517b2 0x94429887d0fda 0x11f41cd831909ca) (w 0x1e408782fb0c3a 0x12d417d8b1910da 0xeda259c079021e 0x1c0421483890a82)) (q (w 0x24341b58bb9019a 0x25c2da887f1492 0x1bb43558119012a 0x21ec42080eb04d2) (w 0xcc42987d50fda 0xc6425c861d094e 0x31044034095804a 0x254066c5c1012f))))) (q (q (q (q (w 0x13ec1cd83f310da 0x187423e84e50b7a 0x12cc03c810f05f6 0x1e408784b51632) (w 0x943cf407985f6 0x228c33e884c812b 0x1ff43af410f92b6 0x29fc12e8aa28233)) (q (w 0xbee374885e84d3 0xede5268a2f02e5 0x2444259c35d1495 0x1efc0ab87b08a5f) (w 0x1ab607e8bd68d57 0x2932374c8ed0f31 0x22396c16f018e 0x1cb45e640fb81f6))) (q (q (w 0x20a408c88308e63 0x9a434f8b028233 0x2ae422285bb0232 0x13fc03c84e5021e) (w 0x20b2087c5b70a2e 0x24641d3411980f2 0x30ac2a387bc84d3 0x18fc2f38d27004a)) (q (w 0x9a42228a9b0bfe 0x9a648c8517183e 0x214c13481311045 0x16ec272869f100e) (w 0x13e420684071512 0x13f42db851709fe 0x13f4573810f0232 0x30ac11d8684821f)))) (q (q (q (w 0x1e9454d8607121e 0x21ec40d83a7088a 0x9a601285171082 0x13f4099810f10d9) (w 0x21046158578821f 0x3f407d86ac89f3 0x3f656e888481f7 0x97466881670551)) (q (w 0x14be2978a148af3 0x201c356c131138d 0x3dc603474190a6 0x13f42e287408f3f) (w 0x4ee09d82f08e83 0x20b43cf812701f5 0x1d042e4807909fa 0xaec494410f821e))) (q (q (w 0x11e423e8a9a8e83 0x11e42418ce88ffb 0x24093854c915b 0x234e07b879f025a) (w 0x239e44481571041 0xc4a488c1c111a5 0x13f448880f7024e 0x2212087c10f0232)) (q (w 0x298c66a49119a9a 0x24a623c84831736 0x2d02497c0250f49 0x28a430386db013a) (w 0x13943af84450ce6 0x94478495b804a 0x28be6b9887e92bf 0x21044418acb004a)))))) (q (q (q (q (q (w 0x1d02524c81b0b6e 0x23c43d2820111f6 0x217440b885519c2 0x1e9601289651076) (w 0x21b44b284e504d1 0x9dc2dd88070f4a 0x2c9427d8407081a 0x9a6524810f0a2e)) (q (w 0xe9c2228a9d1bb1 0x220c43d893510fe 0x9dc436802512ca 0x1394524826910a6) (w 0x55c3a04269929e 0x238443d88b10de2 0x259443f88830576 0x170440385b51036))) (q (q (w 0x9a642082690b7a 0x22ec1e2887703e9 0x17ec2fc86ed06b2 0x321c47b866703fa) (w 0xc4c1888131033e 0xe5c1a280f7025e 0x220a1acc5c5100e 0xd621cbc025145e)) (q (w 0x259427a84f70b6e 0x46408782691632 0x1b6c6b7836a86b3 0x19cc10382030dda) (w 0x35fc67088f11182 0x21f21d3c02510ba 0xaec2fcc86d12b6 0x145c087896509ee)))) (q (q (q (w 0x16ec40383a71106 0x2594088865100f2 0x1e6087835904d2 0x145c4b287dd0bf1) (w 0x3ec1cb8806874f 0x1e442983a7016e 0x4641a28b1909ee 0x206c1ac810f04d2)) (q (w 0xd145a188d280f3 0x43c134811900f2 0x1e7c07d40799082 0x9a41a280790d3e) (w 0x2a6a03cc119021e 0x4dc4b184c10a62 0x13942e285bb0ffa 0x23f464440fb80f2))) (q (q (w 0x1e2134c33d133a 0x66207dc0fb012e 0x263427d8407081a 0xcf428b87fd0b92) (w 0x9dc07d4199821e 0xd660128a6e81f7 0x4cc03c80cd01f5 0x7e458540fb80f2)) (q (w 0x2a6c2fd823906fa 0x9a459282770982 0x3ec2e285bb1346 0x2a1c08780790232) (w 0x1e409b80cd01f6 0x2e9a03cc0790266 0x375c0ff40cd8322 0xc140a580cd13ca))))) (q (q (q (q (w 0x2c9460f839b0686 0x16ec2e28517140e 0x43c03c861d0232 0xe5e56d812c81f7) (w 0x1ff42ff89f30d26 0x9dc30e85b707be 0xe9e08780790232 0x1aba298c47d1251)) (q (w 0x17e6296814b0ece 0x17e42ff89f3072d 0xd0c19f81410aae 0xe9c2e4861d0736) (w 0x13ec207840701f6 0x43c03c81190a62 0xe5e5ad839a81f7 0x1e430e81190ffa))) (q (q (w 0xe5a1d3c277021e 0xb8c1d38b3308f2 0x3ec25c86b914c6 0x43c03c861d0232) (w 0x29943d784f881f7 0x5020cdc53d0336 0x66c357819714ca 0x1a7c40385b5019a)) (q (w 0x298c25c84fb0b82 0xe6c19f83430296 0x4642de82770ffa 0x1e4087861d01f6) (w 0x1a5423c8b3281f7 0x10345b282770736 0x3ec02a833d0e5e 0x43c03c861d0232)))) (q (q (q (w 0x1a4c06b89ac81f7 0x19142a98d2f0a2e 0x66e30e834516ca 0x16842bf89bd0295) (w 0x34bc530819b0a32 0xd1458c861d09ee 0x28240918b3a8337 0x34bc530819b05c2)) (q (w 0x13d41a28b951632 0x1e430e80fb09ee 0x28ea03cc10f0232 0x240e38caf1292) (w 0x283c5cc8b79008e 0x16ec1ef876b14fe 0x2e640238b7881f7 0x1e439881188337))) (q (q (w 0x283c0cd800885c7 0x145c2e48a7f14a6 0x46407d825d05c6 0x14d462f40fb80f2) (w 0x117c056876b101a 0x3ec002800701e2 0x105c15540ad80f2 0x170412e80c5076e)) (q (w 0x2b445682770b7a 0x2e62056c0790232 0x464056834501ee 0x662056c10f00f2) (w 0x258c2db85bb04ee 0x2b403c8119007e 0x9741888123004a 0x2b408c833d00f2)))))))) (q (q (q (q (q (q (q (w 0x16f431640f1821e 0x9741be81bf0b6a 0x43c056811901e2 0x15e40a540ad80f2) (w 0x240cd833f0686 0x1874674845f0e5a 0x3ee56d82aa81e3 0x145c6b88cd10d72)) (q (w 0x142412e8ce901e2 0x1e405681190c3a 0x942464079821e 0x3c601284cc815b) (w 0x1322087c0250995 0x942484119804a 0xb8e01284928333 0x13421cbc025091d))) (q (q (w 0x9420f43a7804a 0x103e0128972876f 0x2a5220bc02511c9 0x94384441f804a) (w 0x123e01288c4891b 0x238a248c0250f45 0x943d34493804a 0x132e0128a7c8993)) (q (w 0x17b2266c0251525 0x9456a44d1804a 0x14c6012864a89f3 0x235a2abc02517fd) (w 0x944674579804a 0x17e60128b7c8bdb 0x2f62316c0250f89 0x94215464b804a)))) (q (q (q (w 0x19ce01287708857 0x136234fc02519f9 0x944c344d9804a 0x1c2601287968de3) (w 0xe4a396c0251a6d 0x945f74393804a 0x1d9e0128d728e63 0x34523b5c0251435)) (q (w 0x946ec4771804a 0x1c0e01287028f2f 0xfa3d1c0251255 0x942a3403f804a) (w 0x10be012842e8a8f 0x16423d2c02511b1 0x156c5f84025804a 0x156c1738bf70b23))) (q (q (w 0x6623d3c055028e 0xf7c2ff47c58e3a 0xc601880208fbb 0x52a07dc0fb0c09) (w 0x2e7a302c7830c42 0x298a3c1c61d1212 0x3ac32547fd8c3e 0xcf41708b768c97)) (q (w 0xb844b5480d9616 0x21de5858b39101a 0x1922456c28705d9 0x14ea460c2d1126e) (w 0xe962aa8b87074a 0x7fa29dc0c71811 0x4360de810d189e 0x1582462c4e51429))))) (q (q (q (q (w 0x5fc0fa48cf935a 0x143c98c5e91a7 0x236607b812c91af 0x572471c1870141) (w 0x2acc156415d91a6 0xb74251864d077a 0x4142a548d38972 0x2396681865a8a97)) (q (w 0x1daa478cd010dd9 0x6a4266476b86ba 0x9633e8024899b 0x267a484c3310965) (w 0x21c18b4929995e 0x312c0ff492b84b6 0xc644624937854a 0xd5c09384e0918b))) (q (q (w 0x97428b82551a0e 0xb6c15542559732 0x25ae0b383a492b7 0x25ce21185bf1915) (w 0x30c08089290559 0x312c0a281769253 0x2e4c35c41779892 0x11341ac498797e6)) (q (w 0x26b622683a686b3 0x20ea4f9c50d15e9 0x10041f54a1b8b72 0x21fc33f884087d7) (w 0x22040b4881a8803 0x199a517c87b10fa 0x28ee48c8b3716b6 0x155a524c5b90801)))) (q (q (q (w 0x113418f80eb1556 0x28ea2abc8810fda 0x192c3f24a4b8ab6 0x26f45bb45578aae) (w 0x29862ac8bdc8c97 0x21ec2b9850d1101 0x2996416887d0352 0x4b2537c2471065)) (q (w 0x33445174a7d810a 0x21c45c78db89503 0x2a4e39585049513 0x24645b284f70179) (w 0x139443689651492 0x2a565248852817b 0x18c007844f0e91 0x1cfc0fa80ad1576))) (q (q (w 0x1d5c3a886cb0e32 0x18cc33781a914ca 0xbdc20085cb12ca 0xe2c43e88810a1a) (w 0x36ca3a4ca9510f6 0x21b457f88810c3a 0x2a544b284a71232 0x12c39e4a6590c6)) (q (w 0x2d5a551c1c7153b 0x23fa554c61d0cba 0x9fc048814b05b6 0x259448c89550bfe) (w 0x191c1588a811557 0x16dc2e589650c66 0x16ec40383df0b6a 0x2772540c82d0802)))))) (q (q (q (q (q (w 0x2d445bb4a9d953a 0x2d5c3318a9d137a 0x10042da8aa90b4e 0x198e48c8a4912ca) (w 0x1c7c36d86851035 0x29fc11d8445015a 0xac433189550bfe 0x169c55486471502)) (q (w 0x129c52489190cde 0x16ec1ef85b512ca 0x16dc43d88630716 0x28ea331ca950802) (w 0x1b22342c9650d4e 0x16ec2da81451546 0x75c36446a78802 0x19843538a3b8296))) (q (q (w 0x2cdc342861d16ae 0x16d44b28a491232 0x2a02353c6630802 0x18743c38a9d83be) (w 0x804353882d0e92 0x218c53286630bce 0xe041d583c5096a 0x2594253891906fe)) (q (w 0x21f42db887b07be 0x10042dd88070b6a 0x278c2ee8a808757 0x100448c892d0cca) (w 0x2d9405e8b5e8cc7 0x259448c866314ca 0x21f42db887b07be 0x10042dd88070b6a)))) (q (q (q (w 0x1e2c40d4663905a 0x24c03685e70476 0x190c1c288810b4a 0x1824313861d0c7e) (w 0x259448c882d0cc6 0x16d443e85b710f6 0xeac20085bb100e 0x1941c486f880db)) (q (w 0x1cfc0fa852b0356 0x1d5c3a884490d96 0x19bc1e985711402 0x4243cc41ab8a1a) (w 0x6ac436892d14ea 0x16d443e8a950492 0x55c100891907e6 0x16ec40385b710f6))) (q (q (w 0x2cb429541ab8802 0x17cc3ba88cd0ed2 0x1e2c40d81570356 0x14342dd8807152a) (w 0x16d443e85b710f6 0x19b433541ab8802 0xf341e9886d125a 0x17cc3ba87690ae2)) (q (w 0x14342f381ab0476 0x190c1c288810b4a 0x1824313861d0c7e 0x21ec54a89651232) (w 0x10042da887d0b6e 0x1a120d5c06d0756 0x112620085e50bc2 0x10044b28a4b0bcd))))) (q (q (q (q (w 0x299423e88b88bc3 0x17842d28b65070a 0xeac03681ab0892 0xf7c4b28a491232) (w 0x16d443e85b710f6 0x35442ab406d8802 0x6a405e83d310c6 0x13dc277882d10da)) (q (w 0x17841c2831909ca 0x18fc1e286670cca 0xf7c54a89650bce 0x16ec40385b510fa) (w 0x1b42c48a590802 0x2a7433340bd9232 0x10042f289190892 0x55c12381168357))) (q (q (w 0x349c4e341178cde 0x16ec4038a950802 0x162405e81ab0c52 0x10044b2891900da) (w 0x2f64e38a9480db 0xc642da8c6f0601 0x1b20d5c82d0802 0x2f3c52c84010bbe)) (q (w 0x2f4200891900da 0x2342036c4011926 0x14b428b43ab8f9a 0x1c14286870c8893) (w 0x55c61d4557889a 0x21f443d82b90a1a 0x177e33787d51036 0x127c1c3809d018a)))) (q (q (q (w 0x201c036849d162e 0x10042db85b50b76 0x1786226844510c6 0x31f429582b10ea5) (w 0x210c54d81570a1a 0x201c52488450b6e 0x27424e83870cde 0x16d4331c06d093e)) (q (w 0x127c062881512ca 0x1b42dd85e1107a 0x178622684450802 0x2abc336cc690c89) (w 0x2c7c2ef86628d0b 0x16ec4038afd0b6a 0x27424e83870bd2 0x31458b8a491036))) (q (q (w 0x1f722efc06d093e 0x198e48c88810c3a 0x100422285e112ca 0x220448181aa8bc3) (w 0x16940d487830cd6 0xf5443e887b0706 0x1b452485b50b6e 0x137c07184db079a)) (q (w 0xf52353c82d1232 0x201a37cc5a50b3a 0x1a9e4e185bb0d4e 0x1140f4822b18b5) (w 0x502022c3ed0096 0x7c00b83cb0876 0x41c00480c10da2 0x52c02284e30206))))))) (q (q (q (q (w 0xac45178ac905ba 0x193440386290cc2 0x16dc2da85bb0c8a 0x13bc31985cb1492) (w 0x24b42ac895d09e6 0x20b448c806d0d4e 0x2fa4695864e808b 0x201a081c06d1232)) (q (w 0x11443640bd817a 0x100422285e112ca 0x12c0dd8a028da3 0x42427183430d92) (w 0x1c025863a8e1b 0x18ec2da8a028c77 0x138c386814b1592 0x292408186d10212))) (q (q (w 0x1a9c496855912ba 0x17844b2806d10da 0x2f7448c8401088a 0x21b4353892d0ab2) (w 0x246422285e112ca 0x29822f0c40100da 0x11448c896500da 0x259420086a7125a)) (q (w 0x1b4627181091232 0x52a3a4c5b50801 0x2924386863b1592 0x1b4496855912ba) (w 0x259435384d71232 0x24b42ac8103008a 0x1a9c277874907da 0x292448c840112ca)))) (q (w 0x24b42ac8bdd0da2 0x100403689190d4e 0x1434500404592ca 0x16dc322887b0c12) (w 0x2574440887d0b12 0x16741e6896500da 0x3ed9232 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(13,6899911046515666509959),(18,76472675203001665288912952),(23,128103306305670),(24,495235863741076723981301710983),(25,516155),(31,136352395354240),(32,1433702),(34,120410617675905),(42,139104932995265),(43,126456051392551),(44,56826413432934087280435375),(52,1139516820946280621),(53,1072111691360620170398830813226),(54,14564196481),(55,1925166),(58,1824001281002446854),(59,101167352037514),(60,1094496220117393614),(73,287236849716500806075570118703),(74,576496490592567344),(75,13826007214),(80,36271648864101102147436584),(82,1099011915244781735),(86,1540279456911474758),(91,968386083560824967),(94,105564794388609),(101,1121530463808970936),(102,76473745663680668939722921),(105,15436898479),(106,8929093428670369226921),(111,12885418031),(118,1824007880823758854),(119,626472924366146531820909822121),(120,1558296054712582170),(121,10537320595),(125,604188189753717388217981264050),(126,138554573144173),(127,1139531114798727325),(129,9187541525775651348609),(134,66195588530440015264800907),(135,1558296054712647706),(139,21436154476303134535663187721095340074),(140,1558296054712647754),(141,1099011915446534322),(143,13355924648408021327914),(144,11585118260682304167978),(157,74960522092585459421347997),(158,36574175471422335386771481),(159,120960977592459),(161,222104838832168),(169,101167351906451),(174,50180425800181940729301195231133532202),(175,284758551601751309691830812694),(177,788223404620783751),(180,2434173912501107104681488659439663),(184,9187573052623585460403),(185,73450729886136376067539078),(187,5111642646223766930734879345967238),(198,109962371203209),(204,1540279456911376406),(205,1094478076094898315),(208,91276187042908412123127846),(211,118207567044679),(213,94907761240755287494090778),(215,17531121683048928624328710),(216,32038452888361113923944458),(225,1974374),(228,75264598406562216347639958),(241,1080970025589153966),(243,136901546647657),(249,9298140883638609731611),(254,792356585258758943291015151664),(258,11437499272096421175334),(260,4237642543515028428393852329292736487647207468),(266,11806492703664235683857),(282,1080969475564880016),(283,9150688575523980214422),(284,14429921343),(294,8855473103705027756171),(295,6368958884011645846577117779017768),(296,34456525915544702910005266),(298,22199165617246654666798821398578661615708828483723),(308,5132063721736688653471193010454680),(311,1089992620221554834),(315,121510666248348),(325,134700644655253),(337,9150666052579047956630),(339,9334894775043940892811),(354,6936818045462168944774),(357,8929264569304701395113),(359,824258249557745814),(362,316932297389292595607324934182),(367,106115288629401),(369,1540278906820018198),(370,4746626129676867028476385343979694),(373,1121530463137374361),(375,1116998273120780440),(377,1116994424628682904),(381,9298086840439994327101),(382,1414163272303001642),(383,1414163272303001626),(384,1414163272302936090),(385,1414162721943142426),(401,12349530259),(403,1139547610090455154),(411,37478951172067865624117276),(424,1135012671898730652),(425,9187347846252058771629),(428,38689869393186286123597850),(431,569508639874179046496250413171),(432,75264635363083714307678358),(446,1139516821147631786),(456,972895730502393991),(457,4722645732437975711782),(458,579421832517504857892526833799),(459,1540279456911474710),(461,9335151499467107565724),(466,5050891987919620723782104919621766),(467,1558295504352788506),(468,1035947225669755014),(469,1116998272919207993),(475,1504246261309063238),(477,8855301932278463569979),(481,8634058074443668545626),(484,869298644482097320),(487,27506161805062804009533446),(490,8634067138824709456076),(495,1974499),(497,1049465171377447046),(499,73148683042805687247913099),(501,995415378242396298),(502,72846525433419072969646162),(506,1630361895557636173),(510,828762948495360138),(512,16107700353),(519,562985691710357533),(523,4722645736836559159318),(525,1139531116342124698),(526,14698569875),(527,38690090731581227435180057),(533,37783101309046415067316241),(534,106115557187752),(535,856725237389638869256136818714),(536,13651113095330943262770),(537,8633913996085943459883),(542,1094495120403939478),(543,131955422773392),(544,76473745672675772358877330),(545,131955691233424),(548,15705383139),(569,7627107077052457967525339045756980),(579,74054823978158554413744268),(582,316946806196426601916638249030),(583,4722911482202137542712),(584,27918336062),(585,28723642430),(588,119310837670039),(597,12802522322347705884742),(598,864791744239296656),(601,11806492730053185994799),(603,3481903),(605,869297544769151130),(606,136903761952921),(612,28455206974),(613,35063091961364546388115530),(614,4722848400468722704410),(615,616559428347343398083389521968),(616,7708172398800220013494626989596701),(620,4722848401019082522671),(628,131953073455153),(630,1139547611231699154),(636,38690238400125353480118301),(638,138553297944732),(639,133605831188693),(641,34760233285634986286137366),(642,12765628834750780792858),(643,316947410622438421332469669935),(644,9335174031210079281335),(647,61479310120983581885907971940762877992),(648,12322906976431257542726),(650,9335174031210683621558),(652,9335174031210683580598),(656,113813011087441),(663,316950433158366403936270123055),(664,562985691509047338),(665,15771762735),(669,972895730905047175),(675,576496490189807633),(676,599232500292500697545736077446),(677,129205167079563),(678,103366643605651),(679,891425031574052344718489354278),(683,287236849679589296934451019855),(690,139102919409821),(692,113259362263121),(693,1080977169931173935),(694,111829881547431942942285874),(700,4612194984016132833342),(701,569517103203583678677785837703),(707,1090000867967975594),(710,8966153571994233585811),(712,1121528812863496361),(714,599229175598801197092744413318),(715,1878064824006098994),(716,37480722275684918531293224),(721,76473192009122789901680778),(724,1085495067303846033),(728,623994626214584615929455706284),(729,116010826260627),(743,118761685926071),(746,12618554848791562485782),(751,616566985388499963826395947123),(752,12885958739),(758,38689869460746876463071270),(764,4722888963654916128830),(770,616567590146571189319584022696),(774,15772164143),(775,133605830647955),(777,109412029908202684592807978),(778,824256598410469415),(780,37480832969660159670714408),(789,73148092607368896418365574),(790,576493741612089370),(791,9298262528113656627335),(792,9298276039463032750258),(796,2332732137901572505995236178280458),(797,73147502307052189104947339),(805,8929070911222122463402),(810,96768768655403),(815,1094502817254269129),(817,9187564031679159869554),(822,75264635318065312367788238),(824,118209849516210),(825,233104854622267),(826,136355549028477),(832,213856219643910),(833,2941243),(834,75264635367604908268863694),(835,213308745809960),(836,134702188298408),(837,222652312666118),(838,224851335921670),(839,224853617901608),(840,1094495120404390089),(841,616567893005251421378190950552),(842,9187577558973267247304),(843,2810167),(844,3547451),(845,1914089222441615402),(846,3186959),(847,4612194984015730008106),(848,102814740267142),(850,3514649),(852,85770296107069),(853,8486322008206566809616),(854,10536738863),(855,1139547611231748280),(856,792320314938127972792055300143),(857,220455571390504),(858,76473561092630749182853276),(859,9187577554022981533865),(860,1139547611231617208),(861,162181455118376),(862,32038674276311596202786826),(863,1121502422705299632),(864,164378196393990),(865,7121285486749288890523),(868,120409141239978),(869,3547439),(870,14429905050),(871,13355924648406880313355),(874,8486326530506415587462),(877,3547447),(878,8634112159971199967296),(879,7505387898412236316570225952514146),(882,119860592730187),(883,12282183815),(884,73450877460084016599351430),(885,76473708765672976156090523),(888,4612194984014522073136),(889,37783101309046965024546833),(890,3547457),(891,218258695880776),(892,76473450488742895968469198),(893,222656742391880),(894,11806479192865622130736),(895,76171477315281164759916679),(896,224306009833544),(897,38690238436166247341850686),(898,100949254004974105169363023),(899,8929206034605582499975),(900,8458366497383761163934009743867930),(901,12886327359),(903,3481935),(904,3514703),(906,14698070155),(908,3449175),(910,3514711),(913,3383643),(914,3416411),(917,3514715),(918,38689869460746876731506730),(919,1139544861982597307),(920,576493741612023834),(921,96718788228421268221132829),(922,23287824446),(923,842270998598467723),(925,3023207),(926,8929210537655118815371),(927,3449191),(928,8539496120686536751460355525763110),(929,9187446939189568438456),(934,2974017),(935,3416427),(943,38689574245281106435366974),(945,11806425149669825175577),(946,8929066404873044705419),(947,544997681681326127),(948,3481963),(949,62126769537071),(951,74960485199096212155089048),(952,4722884429816101527578),(953,50179614501320403205255507223513284614),(963,1139547611231781052),(964,626468388938756412872705859722),(965,8486331036855090684078),(966,626468390119366052937771147402),(967,13577366650333306880080),(968,1139543211641249949),(969,1035943925054292115),(971,38690090848697359949873208),(972,8633918497494601515146),(975,118210050629767),(976,11585037196439035699226),(977,846820508149126327687409426454),(978,38690090848697359413002288),(979,1121529364297031849),(980,316947410474810426097557692478),(981,1053958323832209555),(983,1080969473349263407),(994,1932092624492609558),(1021,819750794995089425),(1022,1121529912375287977),(1023,70729134154481968390389898),(1030,626472924439766858985140256938),(1041,927847086018789423),(1050,111225898279994892218802223),(1060,8929206021953145167936),(1083,626472924439766858985140256943),(1093,8929210537655454359691),(1103,93696215596106098189680687),(1104,8080642281020952273050),(1106,76171514204247570341306537),(1107,95667176218673),(1108,14832836817),(1109,93696215650149293718151206),(1110,9039769388963176186008),(1111,2941231),(1112,136354877808745),(1113,963870386017198219),(1114,3449209),(1115,36574175471422335386845231),(1117,3383599),(1118,120409074057386),(1119,842273747645841542),(1120,1121515066753458342),(1121,316949223900415307494430392345),(1122,14020520895449146466411),(1123,73146875104243433854099590),(1124,3383611),(1125,1094498969097773234),(1126,3481959),(1127,8855486620552029077654),(1129,75264487744112170787610774),(1130,856730678146176996341057290266),(1131,69521167655635012883234963),(1132,12550643862),(1133,116562259992721),(1134,120408805294214),(1135,91277699689437103546294314),(1136,1441214007528063023),(1137,36271648864101102483046444),(1138,4722929492202868949052),(1139,8855473083357954695207),(1140,950361788171845811),(1141,103366643761291),(1142,1094477525801844870),(1143,11437526296992653131814),(1144,21542993982),(1145,1135043461982617785),(1146,70729761082525511001292826),(1147,1080959577744744497),(1148,69291121041790809157195973726378098714),(1149,1085497266528452713),(1150,9335151511563211866289),(1151,837771247731761298),(1152,139104596893867),(1154,1121523864993988761),(1155,1139547611231568050),(1156,96718788498665283812450333),(1157,2454451367623817491130021256298518),(1158,11806492703664571375664),(1159,3449143),(1160,16913399937),(1161,11806492736650255753272),(1162,563012080190840879),(1163,3416379),(1164,16913006721),(1165,309519165923766794971609792538),(1166,133055739748507),(1167,12416393279),(1168,14698111110),(1169,12282183818),(1170,36574286084320138648584217),(1171,1974350),(1172,7932942225992777425031),(1173,842273747041968275),(1174,139103053766856),(1175,28186771518),(1176,599233709255209296722970951818),(1177,136352327213111),(1178,136352328237113),(1179,5111642646223803824223026765070487),(1180,106114953126063),(1181,869297544769192109),(1182,1139516821147631770),(1183,14698373270),(1184,842269349062525062),(1185,842267148361449518),(1186,102814740201606),(1187,12550627462),(1188,64986662719836433367130265),(1189,12550586507),(1190,12214345791),(1191,12886392895),(1192,1085473625686343855),(1193,2580791),(1194,1139547611231699122),(1195,9298276032309361516649),(1196,8486321992267675230262),(1197,1121496924475957398),(1198,1139547611231748312),(1199,66524816007216),(1200,16913465473),(1201,16644964481),(1202,16644571265),(1203,136351186878542),(1204,1523775),(1205,616563963369094326633557729414),(1206,8486484121853924925523),(1207,8929260079443331440723),(1208,1134992872366907451),(1209,995409880751325339),(1210,8486340029205837258813),(1211,9298212941231439749181),(1212,13208413754460270542886),(1213,128650578813027),(1214,109412398870107956041179215),(1215,3481969),(1216,138553096110173),(1217,9298276039463032791218),(1218,3383659),(1219,76473745663672971351752855),(1220,11806492703664302841873),(1221,3449203),(1222,1139544311555645621),(1223,2292179712603247737977171568050193),(1224,842274847292006575),(1225,1695856),(1226,8486484158686758821927),(1227,968376736504209471),(1228,41376927422658410936198717563786805270),(1229,102816753819802),(1230,9335151511563211866284),(1231,73147945028910507017592978),(1232,12550586502),(1233,1859759),(1234,1918659564040838266886),(1235,32340684347767820887670790),(1236,3416435),(1237,16643465271),(1238,12765664862997775466522),(1239,35063091988392191936053318),(1240,37783101309053563100954672),(1241,14020628948305098670140),(1242,284744949599716521441556217878),(1243,118211594363033),(1244,8966176069101918019757),(1245,1135028616293875868),(1246,102816753819818),(1247,1099011912359174291),(1248,9150639005139001606187),(1249,120960977617083),(1250,76473487157030168680571050),(1251,9664323631),(1252,14429667475),(1253,1261591),(1254,12282183827),(1255,13208332681418425950255),(1256,31131758528153741401669642),(1257,995415378779332754),(1258,1017933926738837618),(1259,12952657967),(1260,11806461178466844139537),(1261,10402971706),(1262,9335151508261589835914),(1263,73147133372170714242826386),(1264,9335106460720444039306),(1265,139104597278893),(1266,101716571013289),(1267,1117027414004408500),(1268,7121285486749557317782),(1269,102265117949968),(1270,139104060407989),(1271,118210050842763),(1272,616559126632667573607482916999),(1273,2332742055024220923773504356761679),(1274,11585073225236054728730),(1275,109411771653779054783848495),(1276,13825605679),(1277,1103514963975757970),(1278,9335169527061702738093),(1279,626471413208682846405227020459),(1280,35063092006408789468790858),(1281,8634062630277010899082),(1282,118209513709706),(1283,134156727500975),(1284,130304208887976),(1285,83568722632727),(1286,1139544860908855483),(1287,136355885326525),(1288,1080943079768596527),(1289,810745251451175057),(1290,14020088508102268911676),(1291,136905573990505),(1292,73446966471072129072193565),(1293,132504036687936),(1294,986406528444915883),(1295,12013715603),(1296,1094495120404332698),(1297,13577366650333239574576),(1298,7084252354570109820987),(1299,118211594215559),(1300,995413729243398294),(1301,936862535503896711),(1302,118207835881606),(1303,4908922549542039583741427319242799),(1304,14429667466),(1305,1139547609419391129),(1306,134704738697353),(1307,968389382498336903),(1308,119311374590104),(1309,8080520683831147503784),(1310,9298280542513307254996),(1311,121510733439126),(1312,136904768684149),(1313,1433678),(1314,136903694680169),(1315,17833685210871661313736710),(1316,13893107841),(1318,1094477526070509718),(1319,136905573728361),(1320,1094477526070542490),(1321,968374537145409671),(1322,869297544030929050),(1323,1085497268139327537),(1324,139104060383445),(1325,73146948904731627220058258),(1326,9039899997201130422428),(1327,98416626581638),(1329,136905573990569),(1331,120410617782426),(1332,1094498968359362743),(1333,101167352160403),(1334,1661884893925785638),(1335,8855274888140710928435),(1336,316946806196318507278103183408),(1337,11806479192865823457309),(1339,120409141239986),(1340,13356005721448725102666),(1341,134702725243050),(1342,10067550355),(1343,1099011914909311159),(1345,102815746965565),(1346,8966176068551893532811),(1347,12215238719),(1348,52176945458194211648724393209652174875),(1349,12618662937388286410774),(1350,1139513522210095274),(1351,4706014259679983407852216439144582),(1352,10336018567),(1353,15827788350986566361114),(1354,12885958734),(1355,118761685926023),(1356,133605831123122),(1357,8486475169637500305608),(1359,109413756493959),(1360,1121523865061089449),(1361,599233709255209286278952878251),(1362,8486331036855090659496),(1363,13208413754460270772294),(1365,604188189753600277585306419329),(1366,1121529913046130869),(1368,1139547611231781084),(1369,1080992019110232231),(1370,623997044361407791257462669479),(1371,14020628999432590827580),(1375,986403780672577675),(1376,221207),(1377,106115221553213),(1379,120410953179271),(1380,1121528812863414441),(1381,1892398),(1382,101167352135815),(1383,1121530462130938039),(1384,103366643826845),(1385,981890284097585215),(1387,1135012671428460607),(1388,12282159242),(1390,131957099831405),(1391,1139540462124204220),(1392,1080992019110371495),(1396,264944558653512676857186967592),(1397,8486484144393913065499),(1398,1139540462862344379),(1400,1040449725516931207),(1403,9187577558973266985127),(1404,136902151184556),(1405,13577348635934797389872),(1408,120960977551547),(1410,9335151511563212128460),(1411,9335174027361318961352),(1412,102266997989527),(1413,1139516821147680944),(1414,68723839295536),(1416,1121523865061171383),(1417,103366642786331),(1418,27717009467),(1419,118761685926041),(1420,139103053611165),(1421,13429788193594314154028),(1422,8929206035155875692742),(1424,118211191816345),(1425,213856823689222),(1427,972895730301067417),(1428,1139544311555596466),(1429,120410953146502),(1431,130305953980587),(1432,74962293209714411527602344),(1435,1139547610761617589),(1436,9335174003719671251113),(1437,1139516821147566234),(1438,73146911988722182323912850),(1439,8929066404872709161106),(1442,15200693613227263066160),(1444,73450729886136926427553966),(1445,73148646126798443791212718),(1446,56826413437437686773571754),(1447,70729097265498520244568235),(1449,1666466566462398514),(1450,85768014356507),(1451,599233709292125307270466224332),(1452,1094477526137757862),(1454,93694038682141518159069203),(1455,1139544862318362829),(1456,8929061901822569136274),(1457,1089998115900416135),(1458,136903762043084),(1459,9298280542513911234761),(1460,103916265373864),(1462,1441220604597854256),(1463,1139547610493149365),(1464,616564265785070719723181252782),(1465,1139539913106481325),(1466,1139547609687875765),(1467,8929070911221921120426),(1468,1094478076094898346),(1471,515043509127709528072547041414),(1472,968376736504135827),(1473,1121529912375042229),(1474,1135041812513849533),(1476,1121523865061040297),(1477,9335174031210750632136),(1478,8892393620597372199057),(1479,11585037196439035723823),(1480,130306826453197),(1481,9335174031209609765079),(1483,986403230916870298),(1484,1094478076094898330),(1485,1121529911972421813),(1486,1139544862318100653),(1488,76473745663681217957617864),(1490,76473413397076021429518480),(1492,9335174029561080512725),(1493,9187564044322335940742),(1494,1139544861915447469),(1495,1121523865060548665),(1496,1121523865061097589),(1497,9187568539678377894089),(1500,1842034374364004401),(1501,7464543302034975121872213387386988),(1502,297140974715045566830726447156),(1503,121510599155912),(1505,1121529913046393045),(1507,851282596369686674),(1508,101167351930931),(1509,1089990971155439762),(1510,118210050842758),(1511,132505379938449),(1512,626472622208523650349258932396),(1513,12618090910408166268950),(1518,9335174027911947329752),(1519,114363102445643),(1520,1139547609419415733),(1521,124258908258418),(1522,1121523865128444088),(1523,1139547610493157557),(1525,9335174031760506552529),(1526,64986847187275520993853591),(1530,1135041812513890484),(1533,1121523863249158325),(1534,8929061902373466046630),(1536,931005870027791523546487750760),(1537,116008611299462),(1538,116009685147786),(1539,14429667463),(1543,1747432393037717551),(1544,1819489987075645487),(1545,120410617757883),(1546,102816485294234),(1547,133605831155925),(1548,981904030141407378),(1549,1094478076094881962),(1550,1094478076094660755),(1551,1121529913046163637),(1552,4908912642396202648349303235002568),(1553,70729097265498520043225243),(1554,103366643761299),(1556,842273747646120104),(1557,977399328853729337),(1558,9187460452737296728210),(1559,13355929156955920621615),(1560,968388282987135111),(1561,1139531116342476954),(1562,1630433364417462314),(1563,1103514961828012178),(1564,972895730300936330),(1566,1121502422369714342),(1567,13356577678601401155658),(1568,13826007087),(1569,128106997809320),(1570,117657945710681),(1571,136349643120727),(1574,4908912641489139218137072927146134),(1575,6899906535768877908119),(1576,134704335896755),(1578,869297544769167533),(1579,98416425255046),(1580,8966135548799832473746),(1581,9187311815255613735056),(1582,114852675792886373519163437),(1583,8486470663288824971398),(1584,1135041812513841332),(1585,73450582456316567458594962),(1586,136353804386393),(1588,8597218685024632193230),(1590,14429642890),(1594,968391031765778567),(1595,128655343083563),(1597,599232499111764944048062873734),(1601,1044952773643403353),(1602,6936818041062713122950),(1605,128657693171867),(1606,73146875099735434166681735),(1607,13208386729564038815782),(1608,74960522106096258035064984),(1609,1974318),(1610,1139516820879220912),(1611,1121502422705234089),(1612,869298094457921712),(1613,108202698242195238399959087),(1614,132504976212014),(1617,9039994569494434865302),(1618,599232499111769452597506064552),(1622,1099011914909573335),(1623,1094477526137757831),(1624,9335169527061367193780),(1625,8154424767462272884882),(1626,5132063722038993922395282962063532),(1627,842269899086995622),(1628,136903225057464),(1629,9298262511619103187123),(1631,111834825837838182355058738),(1632,120410617364555),(1633,8523238036351483216022),(1634,7121285486749288890539),(1636,9187568552321285021865),(1637,9298280542513306992820),(1639,11437499272096421175318),(1640,136901614297260),(1643,100615448576138),(1644,9003105611335123452051),(1645,846779546028318867),(1646,851280946833744022),(1648,8486430115490425069607),(1650,9335174027360647741624),(1651,136901614207129),(1653,124806113878154),(1655,297140974715081595626671513649),(1656,828762947891437703),(1657,6863017558368784269427),(1658,1094498966614499475),(1659,1914089222441812010),(1660,842273747377643670),(1663,13577312602188029632529),(1664,27717009470),(1666,4722929496601989201980),(1667,8966135553199758000274),(1668,96768768688167),(1669,1139547609419489461),(1670,1121529912375124149),(1671,921139219441970303187357696050),(1672,28992077886),(1673,1139547611231649980),(1675,13872496542763753201720),(1676,9187577545777181294761),(1680,1139544311153205436),(1681,1089998668676251814),(1682,15906685155),(1683,132503232192657),(1684,623997044361407791257462661287),(1687,9335174031207529119901),(1688,626472924366146514227314466984),(1689,1139544311555612853),(1690,1010270902270517682980094640178),(1692,7261399777570449922909246547361830),(1693,103916131229862),(1695,9150404801458388541468),(1696,76169411027718040785748122),(1697,19646963250823611354791942),(1698,108202661326189092844003375),(1699,9187451442788792991913),(1700,9298262516566905512115),(1703,9187577548526832779416),(1704,76473745663672971553325268),(1705,9335137985368885264541),(1706,1053939631262097546),(1707,1139543211641364653),(1708,9150404794861318774800),(1709,6490985146439458115534816769703983),(1710,1139543762806513837),(1711,9298239962829606625341),(1712,136904768684089),(1715,132504976441422),(1716,1121528813870317752),(1717,1080992568866095151),(1718,6490995067489639504846908025143343),(1720,9335147005211651268781),(1722,623997043402050974995499638963),(1724,8634098644228005576842),(1725,13208332681419566997542),(1726,1094478076094881946),(1727,9150512902143969075257),(1728,1139540462795194525),(1729,109411734719758510718410799),(1730,8892258482369631731728),(1731,23878203610465966420541450),(1732,9003105606937009922230),(1733,9187573055923462537397),(1734,1121529913448792245),(1737,98967926169768),(1738,108203104088588605979025455),(1741,9335151511563211907253),(1742,8855491099955487432747),(1743,1080963428250927248),(1745,9335101946125633388713),(1746,1139543209829400749),(1747,76473745668169972097417368),(1748,76473745533047689356681368),(1749,8855473044873370263623),(1750,1139547609419407541),(1751,103366643761309),(1752,8929075414271926919334),(1754,9335174031208804188328),(1755,626472924476808980763803721880),(1758,69521167673662056447795350),(1759,9187523499831867146419),(1765,9298212957725321977899),(1766,616566985831122729758635704488),(1767,8633945524040772264110),(1768,16174817327),(1769,1139544861915488429),(1770,9150553451042148909206),(1771,76473745663680668939780263),(1774,69520355917831526730317998),(1776,76471679376112044857458838),(1778,8855504605810728960144),(1779,616568195125877223662843969680),(1780,5111783787408652625982233968566452),(1781,1035937327380496551),(1784,1040432681274458250),(1785,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9e4b2806d0c89 0x21ec40d8093100d 0x16dc564882d0b76 0x18a432e814b1602) (w 0x22041f686a70c12 0x16244b2806d12ba 0x24642ce887d0b4e 0x24e2f084010bba)) (q (w 0x15dc03f803d0c71 0x1da40d582fd0a4e 0x1de43ba8699119a 0x20b440385f10352) (w 0xd0c2dd850d039a 0x182443e814b0632 0x16d44f6866b1102 0x24b45d0887b16be))) (q (q (w 0x15642ad8551160e 0xf648c89650a7a 0x1fe2d485bb0179 0x128c3268b2117d9) (w 0x179c2da83b916ae 0x2574524866b03be 0xe040a2810300da 0x259448c807f160e)) (q (w 0x1e4c3668466817b 0x193440382b1145e 0x172c2db85b50b76 0x2594036895d0c66) (w 0xee648e81ab9232 0x1fc5838381017a 0x24644b2806d12ba 0x13ac1dc407f905a)))) (q (q (q (w 0x2464036895d105a 0x3e40d543b992ca 0x19943358627069e 0x40c416807f0772) (w 0x17840228093007a 0x1fe48c89650802 0x16ec3d58c370f31 0x52c564863b0b6a)) (q (w 0x257433280bd1602 0x11401e810300da 0x246404984010bc2 0x2f603f810912ca) (w 0x2b2415383910011 0x1eac5a5866114b6 0x16d42dd86450c9a 0x2f449684eb12ba))) (q (q (w 0x24c01e807f0212 0x10040368919008a 0x20b201ec9650bc2 0x16ec2da81ab0f32) (w 0x247423480070122 0x2594036895d08f2 0x6ac41640459232 0x189c234808f0f56)) (q (w 0x25742da85bb0cca 0x11448c896500da 0x118a022c03d0802 0x24e313807f9842) (w 0x292448c8ab10cca 0x15442ac803d00da 0x2f64b28401008a 0x1fc03c83df1aa1))))) (q (q (q (q (w 0x15642a880bd08f2 0x1b45248919008a 0x11601e89650802 0x1b448c8aab0d71) (w 0xe34076407f92ca 0x1cac3bf8525074e 0x1d443aa861b0e7e 0x220428685711402)) (q (w 0x9b45ba882d00fe 0x145c236862708f2 0x15441c2814b10f6 0x194429e85590ab6) (w 0x259431984011232 0x280203fc87d07a6 0x22041e9850d1482 0x24644b2806d12ba))) (q (q (w 0x21f403f81c3017b 0x16242d385a50b3a 0x17842008919008a 0x1002022c03d10da) (w 0x23ec4d7407f8b6e 0x18240a5838b03be 0x19ac33289ed10c6 0x14342f089190bbe)) (q (w 0x1fc43d85b510fa 0xf44b280450cc6 0x18242ab41038802 0x6ae2ef866510c6) (w 0x21b448c8103084a 0x1fc2da887d10f6 0xf44b280450cc6 0x6ac48c41038802)))) (q (q (q (w 0x16d443e887b10da 0x2594022866300fe 0x179a0d5c401007a 0x156c0d584251712) (w 0x10044b2806d0206 0x182450b89f28207 0x13942ef84cb10c6 0x21f41e9850d0206)) (q (w 0x21b42f0806d0b6a 0x114331807f10f6 0x40e200803d12ca 0x14941c5868510c5) (w 0x14f430487510e7e 0x143405e8a010ae2 0x16242ce887d07a6 0x198c03f887b0206))) (q (q (w 0x259401e886d008a 0x10040368a491232 0x2f742f3403d8bc2 0x1b655181c4808b) (w 0x2ec0028a1f0da9 0xf601e8a9480ff 0xa9a05ecd011689 0x11341714103820a)) (q (w 0x20b439987ec8357 0xdaa0e2c03d1082 0x3045b042a791e2 0x13fc6a8438d800a) (w 0x2ac45c5807907be 0x2e0c2ac814b0b4e 0x1e821c8cac912ba 0xd0c3f3882901d6)))))) (q (q (q (q (q (w 0x213a1dcc319069a 0xfb6222844d0b9e 0x199c16883b90295 0xfb42fc86090c92) (w 0x24b21dccd110d32 0xfb632286650ab2 0x19042f385471b09 0x52c11d8aa50562)) (q (w 0xfb430486290be6 0x24bc4c583b910a2 0x215c400850d06ba 0x2b2442a85b50b76) (w 0x20a21c8c39110b6 0xcc1b586ed162a 0x2e7418c83431052 0x36b40a586490562))) (q (q (w 0x5441c943b99592 0x15dc1fb8619040e 0x12443a781a9185e 0x9041f6cc9d0066) (w 0x16d442b850d0be6 0x1944019892f1316 0x2a92200c1cd0b96 0x17cc022823b0c82)) (q (w 0x1edc4c5822b179e 0x215c2868547125e 0xd742d3866b0b6a 0x20a41a185bb1002) (w 0x189c30e885b0802 0x52c42a83b90c12 0xe42022cac91b5a 0x36b40a585a715be)))) (q (q (q (w 0xac432685591592 0xf42db883b008a 0xfb441443918b72 0x215c28683910686) (w 0x194402282c10b6a 0x216c0e688550b96 0xf441d83b90c3a 0x16e45648dad0296)) (q (w 0x262c49740458b6e 0x8ec1ae82c18be6 0x14342dd8aa51002 0x1f4416e85b510ae) (w 0x18245648855008a 0x20ec1dc861d10b6 0x1162dc803d0b6e 0x27424584a1109d))) (q (q (w 0xac42928417070e 0x1cfc32286490a7a 0x17dc3048445125e 0x262c42a82470be6) (w 0x20ec40b835b125e 0xf42dc85b7008a 0xffc52b80948723 0x52c26d83d50ab6)) (q (w 0x1be433583190686 0x18a41c888290ace 0xf430485f9088a 0x20ec022881706b6) (w 0x17b21dcc5b910b6 0x2c74400838719c2 0x213c42d88550b76 0x189c1dc8851089a))))) (q (q (q (q (w 0xd6c01e86090bf2 0x205c42d85b71076 0x350a1dcc5b9008a 0x7d42f680110072) (w 0x20040cf8ce10aee 0xee433085bb16ee 0x18a42f98249047e 0x24bc4c588550c12)) (q (w 0x132425b84910e9e 0x20ec40b835b007a 0xe4441485b7008a 0x32721c8c5b910b6) (w 0x191429e852719c2 0x24bc39f88550722 0x11441d881706b6 0xe4601e85b90b6e))) (q (q (w 0x2445ce834304c5 0x17fc3008a3319ce 0x11435c861d0d26 0x216c2868390808b) (w 0x21542b38517008a 0x16e46b385b70b72 0x98e6808760808b 0x35fc41d43918bb6)) (q (w 0xfb62738a188773 0xb8a1ffc4e70e11 0x83405e44018e3a 0x11b62cb849088c7) (w 0x2fea245c69b0991 0x5241184285850a 0xb846c644a1828e 0x1914456864c896f)))) (q (q (q (w 0x136e3b484c88997 0x34122a8cc170ff9 0x18242abc58b0cee 0x1ae425e8d4e8ae3) (w 0x24413345978c3a 0x118e33f84628b3b 0x52a128c07b04a1 0xa0c5e885a9992e)) (q (w 0x26722e7c1b5133a 0x153a2efc1490c52 0x1c4424945e18522 0x18ee15f848e8c73) (w 0x19760658bf51ad1 0x3694179c13705e5 0x122e1e9848a8cc7 0x32ca349cc230621))) (q (q (w 0x1a6e18886070c1e 0x1192353cbcf0bcd 0x1b4623c84d5011e 0xe9a37cc849085d) (w 0x205c40f844d07a6 0x18e438247099032 0x10a421387008e1b 0x117422d8266884f)) (q (w 0x110e221839a8853 0x1d26075831f0e61 0x2523a8c21b0129 0x1d4e1b2831f007a) (w 0x1d561c587c50925 0x1a1a3bac32111c9 0x251a199c333066a 0x33e4156433582d6))))))) (q (q (q (q (q (q (w 0x1e864b1803e8f07 0x209a26dc4db0aed 0x2cf23e2c8370576 0x137a3e6c54b0382) (w 0x8340fa47d1941e 0x52c19c8c988fbb 0xcc543882d02ce 0x66434b8cce8ffb)) (q (w 0x20061e285608d2f 0x1dd432b84750c2d 0x185e68087950642 0x280a32bc1a90725) (w 0x42e003810b0f56 0x297a015c02b01c1 0xd146d74849800a 0x22e61a28ad0915b))) (q (q (w 0xe6a468c1c111d5 0x26ec27148e588fa 0xf146ba48eb89c2 0x97466585610702) (w 0x262c65f48f184a6 0x240e6648dcc91f7 0x215c42a856d109d 0x21ea427c85110b6)) (q (w 0xc643b5491992f6 0x25ee6a48d4e92cb 0x2204431850310d9 0x119c23b86488a07) (w 0x83451149af98c2 0x24e466281fe9377 0x27ce01e826293db 0x71a0d5c38b0355)))) (q (q (q (w 0x179a500c07303b6 0x28d401685a50872 0xb60ce83c701b6 0x36e43a843110e1) (w 0x32ea218c4310fe1 0x4a221ccd49090e 0x14425f897b0902 0x41405880c50682)) (q (w 0x156c0a5855915b2 0x94c150825d1996 0x1cc21b83e88253 0x137c0a0804d1a4e) (w 0x26bc082838308fa 0x240c058802f04b6 0x16d406280030b76 0x156c0a58ad90372))) (q (q (w 0xa84129865d1996 0x2012026c12904ba 0x200c405880902be 0x1d543dc415f901e) (w 0x25bc1cb43e98f7e 0x82c20744378eaa 0x1340278140890f 0x15640588129097e)) (q (w 0x2b6406285bb1206 0x1974665855b0296 0x13612e82a104a6 0x19742dd89030959) (w 0x4a6150825d04a6 0x1461a080510871 0x349c02785e300e5 0x52c00180b1005e))))) (q (q (q (q (w 0x1924028812904a6 0x332c2ad814b009a 0x414150825304ba 0xdb441e404d95b2) (w 0x262c376884f086e 0x37c4978d010e32 0x16d44e1803d02be 0x29742dc84991a46)) (q (w 0x27418988ad0632 0x13e2538055018a 0x213a028c06107d1 0x24bc4c580510b72) (w 0x16dc2ca815f01be 0x8bc02783050382 0x129c01689fb0402 0x156c564803d0c8e))) (q (q (w 0x1340818055028a 0x8ec2dd80c5020a 0xa8404e825b04ba 0xb656c8003054a) (w 0x13644089190a05 0x31412e809d0476 0xf406f8492809f 0x4a66d1810280a3)) (q (w 0x3f418c88a7099d 0x22941bc887f110a 0x4e4588812911e2 0x2b642e382a104ba) (w 0x3f441a4129805a 0x57e01e884110fe 0x109446d87af0bb5 0x15741c283dd0846)))) (q (q (q (w 0x129c0af81031752 0xf406f8d010ec2 0x21fc00183e30a7a 0xa8409484a70c9a) (w 0x129c062802d15b2 0x170c2e38807009e 0x94c25d814a809f 0x4a656c81050542)) (q (w 0xa8412989ed0b91 0x4a44b5802d054a 0x97428d8ad90006 0x98c0af4129818a) (w 0x37c4f9815e8383 0x40c66588070a7a 0x31400185c9074a 0xb402781290a36))) (q (q (w 0x94c15082a515b2 0x22b40a0415f84ba 0x52c0ca82231996 0x7fc162826383be) (w 0x974094815f037a 0xc15282a104a6 0x13c56c81050162 0x17d422680da809f)) (q (w 0x57e3d1885081b7 0x23421f1c76b1075 0x14f464143e992ca 0x21041f48806886f) (w 0x14cc40343e990fe 0x17041f481390873 0x13e56c802d009e 0x222c08283e70251)))))) (q (q (q (q (q (w 0x2b64027825d018a 0x26bc4bd89c28253 0x96c12683a50206 0xc15282a104a6) (w 0xf9c28d80b1005a 0x314445873d020a 0x93656c804f04ba 0x4a412682630219)) (q (w 0x4140278595060a 0x94c12e80c50162 0x13e56c80030542 0x23c2086c47b08d1) (w 0x332c2e281ff032a 0xa94150825304ba 0xb656c81bd005a 0x4a65e5810d0c91))) (q (q (w 0x21fa126c6a91081 0x80405e425b8ad2 0xb6c2ad8cca84c7 0xab46618d28874b) (w 0x9740a582db074a 0xb3a1d2c04f04a6 0x136443e42cf84ae 0x6240668bfc87cf)) (q (w 0xf9e1f3882c87d3 0x181224cc3b311c5 0x22c2d988f312b6 0x29fc5348d071532) (w 0x266c0a544ad84ba 0xb446c544cf8316 0x188407d8b828a07 0x66207dc2d104ae)))) (q (q (q (w 0x290c4034533814e 0x28ac156455d86c6 0x95602582548b2b 0x1ddc272872b021d) (w 0x11340f085f70cd6 0x2204694891910c6 0x6c43683791206 0xc1c12e85c30e0e)) (q (w 0x20b44ed85bf0212 0xaac156823b10a6 0x19bc01f82d70066 0x108a2d2c12b01c6) (w 0xea4025813f1152 0x332c3268a51095a 0x1ff40a58517031e 0xdd419e833b0672))) (q (q (w 0x19bc01f85bf05ae 0xaa442980090622 0x2ec062882d009e 0xfc16b80330182) (w 0x169409685a50cde 0x157440d413f81be 0x214c2e38807027e 0x12b609c88a6827f)) (q (w 0x21fc453865710f9 0x16fc09c8807105a 0x187447e455d829a 0x1e744d98bba8b4b) (w 0x3f4195806b0eda 0x6a409987ed110a 0xb5c416887f10fa 0x16fc2d286bf0402))))) (q (q (q (q (w 0xb5c35f8d9f17fa 0x201c2ae8139007e 0xc642df83e68b67 0xfc61e823b0b66) (w 0x290c42988070aba 0x20c04c43e7827e 0xd1c5f0828d0902 0x89c35f40838c52)) (q (w 0x375c65142278692 0xb4c156816715ee 0x1ac38f8a8a8abb 0x4ac0d4846709be) (w 0x20b443e80bb018a 0x129c42985bf114e 0x2a8418c86610c4e 0x201c1bc8af71bae))) (q (q (w 0x5840c48167031e 0x157404e82d30272 0x261c2a884be831f 0xf142aa85bf0a2e) (w 0x214c35786b901b2 0x51c2ae818f17fa 0xf9a0c7c87f05a6 0xf9c4b1818f1222)) (q (w 0xb4e4b183e6831f 0x15462e18db51949 0x4e442982d7174a 0x366a2aec2d3031e) (w 0x178e0a585b38c52 0x18162e082d700d2 0x63e169818f0aba 0x343425b8ae11879)))) (q (q (q (w 0x63c488425784ae 0x258401f418f87ce 0x214c2dc818e85a7 0x373c2de878a831f) (w 0xb3664a8253059a 0x8ec30489190581 0x2d243c588fd1102 0x1afc42985c30b7e)) (q (w 0x63c19e803f05ae 0x25ca01fc13f1486 0x78425d8aed19ca 0xab46f081891bd6) (w 0x214c2e1878b009e 0x63c19e86bf05ae 0xfe521803f12c6 0x37745a488a511e1))) (q (q (w 0x2bda160c2d70d7e 0xcec1d282a90ae2 0xb5c2e182c10632 0x16fc43e887f05a6) (w 0xfc09f8853110a 0x4ac18642c1831e 0x52c19c8c9903ee 0x27a41d282a902c2)) (q (w 0xb4c16b82c118aa 0xab201fc18f007e 0xb5c61e818f809e 0xfe493803e83ef) (w 0xb0600f801d1499 0xb4e49581d90a99 0xcee52881d9099d 0x29a21d2c54d0011)))))))) (q (q (q (q (q (q (q (w 0x24ac04582d319d6 0xcec5cc42d3800e 0xcee12e82ab055e 0x183c4d1853702e5) (w 0x1416982af0676 0x42442842d384ba 0x1bbc42f87e707fe 0x52c1b48d710682)) (q (w 0x2de44de820d0632 0x16fc2c288591076 0x268c29b88070a2e 0x249c01f803d027e) (w 0xabc155818b0562 0xf9e19d80e304ba 0x128c25dc1091a0d 0xb4c1a186ff0c86))) (q (q (w 0xa1c0a582c10676 0xabc155818b0c02 0x97425d44cf84ba 0x190c4a482f48977) (w 0x26e42e484bb0a76 0x5bc0a584cf16f2 0xabc0c5833b05a6 0x9741558601050e)) (q (w 0xb4c493803f0d42 0x1a821f3c3e70676 0xabc19d83e702d6 0x335a1f3c2d304ba) (w 0xd0c1a08d41020a 0xb4c12e803f0292 0x281c05281748683 0x2960a382891a76)))) (q (q (q (w 0x294412e854b04a9 0x201c1f1885884ab 0xc6401f85c50b86 0x9540044289924e) (w 0x31405282890d42 0xb4c12e803f0182 0xe92052c3e70682 0xf9c052819b0182)) (q (w 0x19c34e8746814b 0x1cb428680390a9e 0x7d442a82070416 0xabc0a6816f0fba) (w 0x67c319800b15b2 0x3444365883b10b6 0xfc01e892f0e7e 0x11c42b8945027e))) (q (q (w 0x19e18781bb0622 0x21e36a80870011 0x236c4f08d6d1081 0xe4c37a87af00e6) (w 0x53400b80f71a22 0xac404380c1055e 0x19c2dc85c3154a 0x11c0dd81d703b6)) (q (w 0xf4188830f033e 0x4fc40380a5007e 0x12f40154047828a 0x424450402b85ba) (w 0x21e0a489c480cf 0xaa20edc1090dcd 0x1a9c3e0418f831e 0x956106820b1122))))) (q (q (q (q (w 0x63a144c0070f19 0xd060b282d385b6 0x1121f1c54d0259 0x19e4489404580aa) (w 0x12ce33f84b287cf 0xe9225dc36311bd 0xdfc05b43a58336 0x133e33f8908816f)) (q (w 0x1cca2a7c0070f11 0xd743ee455d8066 0x195e4c7813e8ae3 0x14ba32ec90b027d) (w 0xcc3a9452f8cee 0x1a7601987748cff 0x1e92353c6770e05 0xd7416a46a98cf6))) (q (q (w 0x18ae082862a85ab 0x1a6a37fc35d1ab5 0x1c3e6469b9196 0xd761ae8d6c8e07) (w 0x952041c2e10105 0x18fc04942558402 0x19f633e87408127 0x29da2e7c1bf0b9d)) (q (w 0xf41b642e585ca 0x19ec3cb471f86ca 0x19e633c869c8cf7 0x267a34ec2d11a61) (w 0x2fc46b47338202 0xae05a802a8e7b 0x24a05cc0b911a5 0x155428b40938c3a)))) (q (q (q (w 0x1d1e2e388068e83 0xd0c3a9c33f0295 0x26e08e809a8eeb 0x317208ec4030cd5) (w 0x4e45d247778652 0x201c4eb803e8f13 0x1e843c6c5bb0f17 0x1e5c16b83e88f2f)) (q (w 0x1a740a543e9828e 0x1e8620a85688f3b 0xb5c2aa86af0595 0xfa61f482cb8f2e) (w 0x1e1c6268b63118d 0xfc20a814903c2 0x1e5c16b80c50556 0x8cc0b6879c8f47))) (q (q (w 0x4e41ba81890f46 0x1e5c16b80c5055a 0x375c03f8c7a8467 0x52c165816502c2) (w 0x8cc35f8c950692 0x1e5c16b80c5055a 0x89c4e3880680ff 0x1e5c16b803f00d2)) (q (w 0x221403f8862844f 0x36dc06a407f8cee 0x1e5c16b82cb0a2e 0x18440385c10bc6) (w 0x89c09b81390f7a 0x12243cb803f110a 0xb3203fc67700fe 0x624614814b00b2)))))) (q (q (q (q (q (w 0x2214585833d044e 0xb5c33b807f031e 0x261c25f40598f2e 0x305c15680d9078a) (w 0x58428b86b90d5e 0x17040a582cb01aa 0x1fe3cb82d700d2 0x1afa02cc05910fd)) (q (w 0x8ce3cb83530792 0x3254585807f0f15 0x1e5a03fc79705ae 0x1e2403f83e90c0a) (w 0xb2c113814a8597 0x40a113c07f07d2 0x1fc16b818f0312 0x5bc00482270f2e))) (q (q (w 0x7ec1668d93184a 0x1e5c16b818f0312 0xb2e113833d00fe 0x161c46884d707d5) (w 0x78457682cb0b92 0x364c0a58b3b16f2 0xcf40c481fb059a 0x105403f8227031e)) (q (w 0x1fe3cb82d7007e 0x191a113c5c10f15 0x35414188c11002 0x171403f82d71bd2) (w 0x1e5c0fb8c3d0f16 0x24e43ff86be81ab 0x35412b81f7044e 0x3563cb878b0b8a)))) (q (q (q (w 0x243cb82d719e9 0x171428b80d502d6 0x29ac00441f78f16 0xb5c03f81f7156a) (w 0x3540b587970b8a 0x3563c585c10f16 0x1e5448b872509a1 0x1fb40198b150922)) (q (w 0x2214416888110da 0x7de099807f00b2 0x317c113cc5115ed 0x105406282ab055a) (w 0xc3cb82d7007e 0xfb43f6425781aa 0x4cc442882d10da 0x7de03f805903ee))) (q (q (w 0x11145678ab709b9 0x2743aa82e3094e 0x1c641db83cd025a 0x3404497870f0f2a) (w 0xcac019838b0992 0x21ec2b487ed10c6 0x1e5c43f8885105a 0xfc20a807f00b2)) (q (w 0x7dc12b80d5020e 0xdd411940598266 0x6f40168161061a 0xb5c0c7807f1296) (w 0xb606a81050f2e 0x379c55a8a850b91 0x63c57b8105005a 0xb5c01f841500b2))))) (q (q (q (q (w 0x4e406a807f0f2e 0xb42e2878a805b 0x82c3de402d8f1a 0xfe46486ed06da) (w 0xfc4168b8f10f9 0x26a406d896e807f 0x984303405988da 0x3f4245407f88be)) (q (w 0x2444436885310fa 0x2ac40f2814a81ab 0x22c460040db9a26 0x7de4b1887f1106) (w 0x226a119c7c51025 0x95e41088470576 0x79668981e51561 0x220a165c2bb07cd))) (q (q (w 0x20e2012c935004a 0xb364b887e30662 0x138a056c38b0159 0xe5a137c4e104de) (w 0x216216bc71d18ca 0x26c015430d9b56 0xd4e47b80948137 0xbf401d81cf0361)) (q (w 0xac433841b185fe 0x5ce6578172839f 0x2a9a1b6c08904d5 0x1e3a1e4c38b0a1a) (w 0x187453143e98b16 0xf439a86f887db 0x122e0d4873088bf 0x95a268c3ed0295)))) (q (q (q (w 0x135e01e836b0966 0x21cc448856d1111 0x17622b4c8691132 0x2c4c23645c9841a) (w 0x14aa2f1c44d06b2 0x2d9a1c7c38f02b6 0x68434346058bd2 0x68615982b7181e)) (q (w 0x149a303c0a916b9 0x2da20bfc18702fe 0x19c668986b907da 0x192233bc4f51a41) (w 0x14241a746bf9b12 0xd3e69981e51a26 0x1be6418850d105d 0x13ea398c959103d))) (q (q (w 0x19a42ff847909aa 0x1e260d484ba8e6b 0x35f2338c1e50ce1 0xce460d478b8672) (w 0x52c0668b388f1b 0xb7467840cd8f1a 0x1e5e34c82fc8f1f 0x2923cec02d1081)) (q (w 0x94c17a47a3882a 0xabc1568027032e 0x1d1a013c02d0042 0xf407e887f0b92) (w 0x246461f47a5805a 0x28023e2c87f10fa 0x2a0c3b547cd9aaa 0x1fba3eec8070f9a))))))) (q (q (q (q (q (q (w 0x16523f1c88f0662 0xe522cac423003a 0xe56001837f0782 0xe542af83410ac1) (w 0x1ec00043958b7e 0xe52139c2730003 0xe560ed85c30b72 0x1ee43f4848710d5)) (q (w 0x21e420787ea890f 0x1ebc05e440f935a 0x1e74016803d027e 0x157e3a382b1082a) (w 0x199a02cc0590921 0x114424389a7186a 0x17dc37380f70c12 0x5fc18c82750be6))) (q (q (w 0x219c2a3876b0a1a 0x2c3dc886510c2 0x1da446688070f3a 0x12444d485690992) (w 0xb401e813f0b8e 0x105405281db0b86 0x322c221859488a3 0x3dc3b583190cd2)) (q (w 0x191c45144438dce 0x10942ec86a90ca6 0x103c3f183cd0b2a 0x1b9c07b80e30ed6) (w 0x114402c86090886 0x23dc403855f072a 0x1d84249872b0f3a 0x12444d485691a02)))) (q (q (q (w 0xb401e813f0b8e 0x105405281db0b86 0xe5620a80a51102 0x157c1ca823b1599) (w 0x2f21cac5b90b7e 0x22dc43f440f91ee 0x4f43ea44439106 0x1f541648442827b)) (q (w 0x21ec632879d1106 0xe5409a85b9100e 0xe7c06080268887 0x171c1ca844302de) (w 0xfbc4b9811c804f 0x15a446d84230fba 0x2bdc4d483430c4e 0x16fc2dc84911a52))) (q (q (w 0xb401e8415027e 0x2a7c1ca80030f3a 0x6c00b8caf03b6 0xd04552823b031e) (w 0x16fc2b44017804e 0x344437a823b11c2 0x105409f84911352 0x201c12e802d007a)) (q (w 0xac40ed879d0b72 0xc64023411d802e 0xb440a5811d054e 0xb401e80170562) (w 0x105409f83410f3a 0x5e2e385c3004e 0xe1428081250055 0x7a418c803e804f))))) (q (q (q (q (w 0xe1411a840b0812 0xb401e8cb911b6 0x16e420a813f100e 0xae00185bf0396) (w 0x8d40f4812f06a1 0x5c00181cb005a 0x16fc2028403026a 0x2ad430f802b0b2a)) (q (w 0x2bdc14185510296 0xaac11d816f0b72 0x5c3c78165016a 0xfe16e85c70f3a) (w 0xfbc04d802709bd 0xac2ca803f070a 0x15440a58ab50c3e 0x2bdc11d8c510506))) (q (q (w 0x5942df85b90556 0x2d416e878f02de 0x5c00180050f3a 0x15440e040278b8e) (w 0x1934324853d0506 0x201c00b802d007a 0x16e42df8415027e 0xae2e185c7154a)) (q (w 0x20b443f89151109 0x12fc6218be4807f 0xa0c2a8803e808f 0xac02383c50c8e) (w 0x201c00b879d154a 0x9c2dc85c30b8e 0x20cc09883ba804f 0x103c15380bd041a)))) (q (q (q (w 0xac4403802d007a 0x171c00b879d004e 0x9e2dc8415027e 0x9c0b282db00ed) (w 0x1c741cb40278006 0x11e0028c8c8057 0x1dc1558ab31b7d 0x1de2dc85c30006)) (q (w 0x190c14f85bf0235 0x1e8c2e1807713e2 0x12d40638a37073a 0x89c15540778a76) (w 0x170c0638a37055a 0x1d342ba409b8b72 0x3f415881a907ce 0x2ac404d882d110a))) (q (q (w 0xf6c2018bcb014a 0x30c443e83cd177e 0x16e400288db0b7e 0x12d40638c75146e) (w 0x171c403853b16ca 0x1dc5e5409b882a 0x31c51b853b000a 0x19a43d240778136)) (q (w 0x17e418c87610c12 0xd4c68084251152 0xf6c44084230a1a 0x16fc43e807708b6) (w 0x21ec2dc802d007a 0x14ec5b2839d0b86 0x111420a813f0b8e 0x9c04d80c7146e)))))) (q (q (q (q (q (w 0x22c19d40278f3a 0x9745348d07011e 0x26e622892480ef 0x179a05acdeb0945) (w 0x2c5a08dc407081a 0x115c54d411d8972 0x1ef2092c3810962 0x1c2a0e0c25b0de6)) (q (w 0x319402641cb8b8a 0x27411d804f0b82 0x2944097812d062e 0x1364cb80f7037a) (w 0x13456c88d912d1 0x253c26181cb12d2 0x7a62dd887e809b 0xc5a113c335055d))) (q (q (w 0x6f408282c5126e 0x1343288ad90182 0xc5c66e8310846b 0x22fc113429f917e) (w 0x23e214fc235053e 0x219c44986ef089a 0x21fc158891b06e2 0x7fc10085bb055a)) (q (w 0x130c07182270616 0x265c09f84150cde 0x2934420833109ce 0x8d414f85c102d6) (w 0xa7e11a812d0ca2 0x17dc01b86110001 0x262c08f82e30be2 0x1ca439387690e32)))) (q (q (q (w 0x11341e9850d074e 0x29342e087f50fe2 0x38c4a3800b02d6 0x1fbc3f4838b025a) (w 0x265c11a894b053e 0x21041ad813f0066 0x25a44a7804d0396 0xb454340018e16)) (q (w 0x170411ac001009b 0x46404080f0853f 0x17c02d8723035e 0x288c32b81d10ec2) (w 0x2b743de83d31362 0x8d40f5803310fa 0x130c0998981053e 0x105409c85cb04b6))) (q (q (w 0x16e0008651027e 0x147c02040f18402 0x1c3c3b4851112fa 0x4e42e5825b046a) (w 0xcd6000813f082a 0x1a040518023019d 0x20407481130666 0x1e6c28281190cb6)) (q (w 0x86419a86a30e52 0x1ef43f6881b00b6 0x19bc43e83d30b16 0x260409c829f027e) (w 0x4328802d0266 0x2040d740238986 0x4642ba8011006e 0x1c8c4c282130a0a))))) (q (q (q (q (w 0x12343b087bd00b6 0xcc1e9858b07d2 0x260411a81eb0cde 0x172c12d84c30266) (w 0x194409f84150272 0x16e14f887d0002 0xcd43cd8ac30cb5 0x8c43e82b10b16)) (q (w 0x260414f866f00b6 0x130c00086510266 0x4dc3ea402381e2 0x8d2000c0230002) (w 0x220a000c00103d2 0x8e40d87d51186 0x17ac02dc7810c2d 0x4842b985311772))) (q (q (w 0x1a6433987690b16 0xcc19085571a22 0xcc5dc805a8147 0x17ac5de85d680b7) (w 0x4842b985310146 0x1a64339876912fe 0xc842ab84751a22 0x162c33c83f90066)) (q (w 0x33c1d98ae8819f 0x1bc42eb82b707f2 0x1bd4339897f0dfa 0xc842ab84751a22) (w 0x33e2c586790066 0x15bc1db85c310b9 0x340cc40e98e22 0x131404084530d16)))) (q (q (q (w 0x223407485f714f2 0x1c041d783b50a82 0x19cc3b484930e3a 0x172c33a84911352) (w 0xcc190855708ea 0x20dc0d6858b0cf2 0x143405040e98e26 0x174c074837b07ea)) (q (w 0x2ee433c86730ed2 0x172c33a858b00b6 0x85c1088143106e 0x15e421389668143) (w 0x201c12389f50142 0x8340518bb900b6 0x19d46888699019e 0xc842ab84750b96))) (q (q (w 0x22542c586790066 0xacc1f3405b906e 0x19d468886f500b6 0x16e41b80330b96) (w 0x28616484a90cb9 0x2e72051c0890259 0x33e2d385e70c82 0x19aa074c3fb0b31)) (q (w 0xb241f340f1965e 0x48625485328227 0x30a45e8816105a5 0x6be4ce830f14f6) (w 0x67c27088c50625 0x162c53c8573079a 0x90c22585f68427 0x1d643ad86810dee))))))))) (q (q (q (q (q (q (q (q (w 0x6142e8859b0c32 0xebc01c801103a6 0x13244668c8f0726 0x136c1fb84911352) (w 0x18e428840398a1a 0x8d6286897c8433 0x171c4d18cad00f1 0xa7e2c489f68487)) (q (w 0xbf2169c5191101 0xcce123820503da 0xe8a19accb51339 0x2bb401085af06fe) (w 0xc2c307869b0012 0x18ea1a8c12d067a 0x220c43f887b0cba 0x2744b1881b0faa))) (q (q (w 0x7fc0de8c6506a2 0x182430e818b032e 0x218c16f899d0296 0xcf42e083790562) (w 0x268c4c685bb0b8e 0x13b216fc02d0b8a 0x28321a8cd130da2 0xbca1bdc6d10bf6)) (q (w 0xb7c0da8a5506a2 0xcf41bc802d1346 0x1e3431289fe85bf 0x894110821d0296) (w 0x267216fc33d05be 0x896112833d0b82 0x894179c1f914f5 0xcd2112c2210296)))) (q (q (q (w 0x21dc32581bf0b76 0xcf4016822506f2 0x6d4043422585be 0x89601682df044a) (w 0x6e449e884914b5 0x21c19e81d706f2 0x27e440342df805a 0x25e1128096866b)) (q (w 0x2464053844d1331 0x206c3ea886d00ae 0x201c08485c3005a 0xb7c04b8415027e) (w 0x6ec11288631102 0xba448086430c82 0xde40a481dd1962 0xcf4016808703ae))) (q (q (w 0x75c30e8c90812f 0x75e19e802d1202 0x206c16fc41f0fa9 0x1e1c4b18a871106) (w 0x218c5858da503c2 0xc3c11d8225005a 0xcf404b813703ae 0x14d429b803083c3)) (q (w 0x41409582770012 0x30940a281390d92 0x374c28b8a550246 0xbc4689861d09da) (w 0x2954187837b03c2 0x51404b813703ae 0xc619e802d0292 0x145428c857f0199))))) (q (q (q (q (w 0xb430e8787133a 0x25e02a8031067a 0x21624280850131 0x193a066c2e10519) (w 0x2ce40c8819508fa 0x214066814b0736 0xcf4099831114ee 0x193c60988e4810b)) (q (w 0x2ce40c881950b02 0xb40a58b770b3a 0xcf44ce872f0266 0x4e46f2419580aa) (w 0x6540a3827f1616 0x21602a872f010a 0x28e61b830b0145 0x16f42df857b0011))) (q (q (w 0x152c080812b04ee 0x28c188869314ee 0x2ddc59c81890326 0x4cc04286290296) (w 0xc4112833d005a 0x15f43494085812e 0x2ddc57682250062 0x25c016808516ea)) (q (w 0xc2c1f140a3867a 0x2dd45bb80a3186e 0xb404b8085141a 0x14fc0114085867a) (w 0x220c02b887b10fe 0x218c403802392c6 0x2a1c1128085005a 0x206a04bc225005a)))) (q (q (q (w 0x28e01688631416 0x1c740cc838b124d 0x1f5415f829b0db2 0x220c02b887b1036) (w 0x319404b804d100e 0x8940168863010a 0x170c40b404d8146 0x1fea04bc02d009a)) (q (w 0x1ec404b8225005a 0x13204bc139005a 0x29c54540a38b6e 0x2a1c16f41898faa) (w 0x16f4349823b1106 0xc4112833d10c6 0x258c04b804d005a 0xc609b80a3010a))) (q (q (w 0x2d9439a844912b9 0x1e1c689840d0246 0x2cec2ef8b770c3a 0x24444b1833d0062) (w 0x67c026c03d005a 0x5e4547408598ee 0x164425a812d0186 0xc4c0a583730ab6)) (q (w 0x4e409b802d14aa 0x25e01e878d0b6e 0x21601e8dd10109 0xf460a8a550295) (w 0xdfc1df85b08147 0x1644323847f097e 0x295405183730ab6 0x28e01e80550626)))))) (q (q (q (q (q (w 0xa72091c42d0079 0x22bc6ca41799396 0xb440d41938976 0x293c0c94195807a) (w 0x22042f284b68333 0x32c43d81950332 0x25840a582e10506 0xf4114822d0402)) (q (w 0x243c4d582968197 0x80433781f50d8e 0xf401680551036 0x6640ab81c28333) (w 0x21f4065881b0476 0x32e01e802d010a 0x666135836d143d 0x35520e1c0cb1221))) (q (q (w 0x177c5bb8c37000e 0x169401e802d11fa 0x75c0f1826483af 0xf401689630b4a) (w 0x32e0e180cb03d6 0x127a0e1cdd10079 0xa64053886316ca 0x142c2b987570db6)) (q (w 0x2c2447f809109da 0x10342c48a09009a 0x8ec3378d130f0e 0x206c43e827f0562) (w 0xba43ea82e7005a 0x127a0ebc03d12c6 0x52c2a689010c86 0x99c2ce8031101a)))) (q (q (q (w 0x258c17381d704ca 0x9fc042802d0386 0x32e065803d06f2 0x24420ebc38717bd) (w 0x1ef403088530b72 0x32e065803d0272 0x786357874109d9 0x78e28b86b70295)) (q (w 0x994048861d09da 0x244419e8349178e 0xa0401e802d12c6 0x21ec0ab8178844b) (w 0xbf4370890f0b6e 0x2f1c40d882d011a 0x8ec016866f067a 0x5e2132c03d0632))) (q (q (w 0x23417e89530cde 0xf40168bc7105a 0x5e60ca83190476 0x4dc3d380970145) (w 0xc141838123045a 0x16dc43d815702f2 0x8941328961032a 0x2140f5803d0196)) (q (w 0x51409d8da4812f 0x28e02a802d0292 0x91c647868305f9 0x48e19e86928197) (w 0xdf209dc1370079 0x17bc5f14179969e 0x1aba116c4450a16 0x99644089550892))))) (q (q (q (q (w 0xf2135c1c312c5 0x4ac383428d8272 0xc449e8a77128e 0x255444081691066) (w 0x21642e185171112 0x5a631987c300c2 0x64c3a785cd0ae5 0x12ec44086c51232)) (q (w 0x170c28b887b12aa 0x229c3de806110a6 0x21f404b808503d6 0x2444146802d1036) (w 0xb7e0e1826b007a 0x25c1bc82b102d1 0xa34016881b10fa 0x9ac01e891105be))) (q (q (w 0x23ec37041698386 0x91c06582fd0a7a 0xc6419e8373105a 0x239c40d808502d2) (w 0x2554440850d005a 0x222443e80970a2e 0x1f0c03088590b86 0x9ac01e8911051a)) (q (w 0x5e2065c2df0386 0x182408b8833067a 0x16241c3842317d6 0x15dc2b9852b079a) (w 0x1b1c29e874f0e7e 0x8040fa81930d8a 0x2554440850d0196 0x170c28b88e71112)))) (q (q (q (w 0xb7c3e1806110b2 0x21f440d8911051a 0xf4016866f04d6 0x70c04b808503d6) (w 0x25e099803c810b 0x32e4aa861d03c5 0x220208bc13b0fa9 0x18946cd413b8196)) (q (w 0xae222802a82d3 0xf20bcc9071101 0x1e4558419395f2 0x3be5b280ee8387) (w 0x21601e860d0109 0x21440385bb12c5 0x201c0da804c83c7 0x3424102404d810a))) (q (q (w 0xb440d87790db6 0x7d60428807007a 0x7d42f9850d0081 0x87403482b10c12) (w 0x206c1238085100e 0x7d2135c03d005a 0x201c10e80690562 0x214a0fac03d010a)) (q (w 0x29c34b828d8716 0x21ec2d58b6510c6 0xb440d85c50cce 0x201c03482b103c6) (w 0x1f54253803d010a 0x21440385c7026e 0xa3429242df807a 0x29c66786d7119a))))))) (q (q (q (q (q (q (w 0x17dc222849d10c6 0x21ec2b0850d077a 0xb7c322853d0b8a 0x2204123826b03ea) (w 0xac4416887d1036 0x171c09b87d500d2 0x78c0168c9700aa 0x7d601e8085100e)) (q (w 0x201c01689a30d7d 0x9ae30e803d010a 0x281c2ff846111fd 0x9ac23e839b1346) (w 0xb40fa861d1a26 0x201c03481e3012e 0xc0a0fac03d010a 0x1b6c34c8ccf1582))) (q (q (w 0x182428685f30ef2 0x91c2e289dd10f6 0x6dc50487871102 0x1a415881f5033e) (w 0x2144038c970292 0x20b443e802d1036 0x2620dbc03d03c6 0x334041848114fa)) (q (w 0x78c314803d012e 0x5a468581370332 0x325c01681b70296 0x78c02a8085100e) (w 0x1340a54083807a 0x201c64b80830b66 0xf40f18055010a 0x20e042806e809b)))) (q (q (q (w 0x2d945f0404d809a 0x66633789b4812f 0x6de01e83750099 0x333c3bf82b50c35) (w 0x12941c4809d0df6 0x14942e3838710a6 0x3bc32383f30a7a 0x1b8c46686330ca2)) (q (w 0x17dc2388445121e 0x262c2f98609022e 0x21ec28682470dc2 0x22044fa887d0b8a) (w 0xc6404182250196 0x52c0c98085100e 0xd1c1a481e300aa 0x214a0fac03d009a))) (q (q (w 0x6b42bb85c707ae 0xad4687877b0d02 0xe3c22780a7199e 0x17dc08b81f510c6) (w 0x23343b4890f1316 0x19444fa86e30dc2 0x143412386330632 0x21440385c510f6)) (q (w 0xd24065888110fa 0xd1c0f18055044a 0x6b601e8083009a 0x343c0d287970ef1) (w 0x56c340877b0d0e 0x5ec31983190ca2 0x171443d850d048e 0x220443e8085100e))))) (q (q (q (q (w 0x8941a4814b0196 0x3940738083068e 0x78c02a87ed035a 0x7d601e804d0696) (w 0x1d14343838f0d01 0xa740cc86db034a 0x91c0bd831903ea 0x201c2e2887b0a1a)) (q (w 0x220443e866f010a 0x39c04182250196 0x6b408b80a701ca 0x1540a5834b0fda) (w 0x1341a3834903c6 0x129c68c40e7807a 0x26a436f80d1125a 0x1b6436987690d4a))) (q (q (w 0x9e413e8ccf0dae 0x21ec286819301ce 0x21f404288070b8a 0x20c11280cb1102) (w 0x29c075886d01c6 0xd2c3f681ad022e 0xd240f180550296 0x34601e804d068e)) (q (w 0xa7417e814d0ca9 0xc643bc86db0d32 0x8940658881048e 0x19bc04288070106) (w 0x78c02a8117014e 0xf402683470692 0x182406840e7836e 0x143412380e70be6)))) (q (q (q (w 0x21440385c510f6 0xd24065888110fa 0xd1c0f18055044a 0x20e01e8083009a) (w 0x138422e83e10011 0x3bc60384ef14ce 0x3ac436808310c6 0x52c2e281ad01c6)) (q (w 0x78c02a81930fda 0xd2c1a48085100e 0x65401e804d068e 0xf4026833d105a) (w 0x21440385bb1222 0x1b6c026cd11007b 0x10a43e84083853a 0x24445e4085995a))) (q (q (w 0xf435840cb9406 0x39e01e839081a3 0x60c12382b30361 0x1aac0308ce081df) (w 0xc42cf8096822f 0x25e17085b3166e 0x22020bdc45b1101 0x1884440419384b2)) (q (w 0x6663128880832b 0x22020d6c6011101 0x23b444041b18c06 0x78e2f4851a836f) (w 0xdba0fac5fd1101 0xf41b84225807a 0x9ae01e836884b3 0x11a2133c5e904cd)))))) (q (q (q (q (q (w 0x187444042798bd2 0xa36311888084fb 0x18da16fc03d0c79 0x116444042e1807a) (w 0xba62f4846685cf 0x2202182c5e908d5 0x17ec440434788c2 0xd4601e85d88697)) (q (w 0x19621b4c03d0bad 0x974440436d807a 0x986130888084bb 0xdaa12fc25f1101) (w 0xf42ed436b807a 0xdc601e890c86df 0x27ea1bdca211101 0x17a44f3437d8bd2))) (q (q (w 0xe3e2f48a3c8713 0x105a1c8ca851101 0x2ac44404395807a 0xe7e5268880873b) (w 0x34021d1c5e91639 0xf424743af807a 0xed601e892e8767 0x124a1dbc03d0921)) (q (w 0xf426443bd807a 0xf1601e875e877f 0x13e21f7c4ff1101 0x2f0c44043f3807a) (w 0xfe65c9888087eb 0x2c521fdc03d0f51 0x305c4404403807a 0x102e2f48bb2880b)))) (q (q (q (w 0x2d8220bcc631101 0x1424440441f8bd2 0x10a660f8880884f 0x1d92216c5e913bd) (w 0x17a45c244438bd2 0x7260e488808893 0x17b2225c5e91239 0x17a455a444f807a)) (q (w 0x114e60e888088a3 0x220222bc03d0bf1 0x260c4404459937e 0x1176503888088b7) (w 0x2202230c6311101 0x17a44fe4467995a 0x11ae657888088d3 0x2202238ca7f1101))) (q (q (w 0x1e1c440448196b2 0x121e2f48ca2890b 0x230a246cb291101 0x17a4317448f807a) (w 0x124e2f48cb08923 0x220224ec5e90dd5 0x2e6c44044a98d5e 0x12fe62c8880896f)) (q (w 0x2202261c03d0c59 0x1a4444044c59372 0x10f621e88808993 0x220227cc98d1101) (w 0x17a42c344ff99b2 0x146632f88808a13 0x25226cc03d09b1 0x344c4404095807a))))) (q (q (q (q (w 0x147e35c88808a37 0x2202299cd2f1101 0x2ab444045359a66 0x150668388808a77) (w 0x11ca28ac5151101 0xf43964473807a 0xe4e01e83928aa3 0x8522afc03d1311)) (q (w 0xf42834215807a 0x158601e87708a0f 0x8da2b4c5e91949 0x17a46d842378bd2) (w 0x15d62f48d5c8adf 0x1cca2bdcdb71101 0xf42a3457d8bd2 0x16062c688808a8f))) (q (q (w 0x1c1a16ac03d05a9 0x17a42a445878bd2 0x16362f4862a8a93 0x22022c8c5e91115) (w 0x1e444045958c1e 0x7f601e81fc80f3 0x22020cdc19b1101 0x19f444045999ae2)) (q (w 0x5c60b888808b37 0xe322d2c6e91101 0xf41ac438d8bd2 0x1b62f4806c86b3) (w 0x2dda2d5c5e91261 0xf405e45af8bd2 0x16c66a88880817b 0x2202276c4ed1101)))) (q (q (q (w 0x261c44045b392ba 0x175e68688808b9b 0x1bfa2aec03d0ab9 0xf43aa45d9807a) (w 0x136e01e84da8bb7 0x1c0a2e7c5e90b9d 0xf438645eb8bd2 0x29605288808bdb)) (q (w 0x332a281c5031101 0x17a409445ef8bd2 0x220401e83fe8253 0xcee19d888087ff) (w 0x2cfa1d2c3a51101 0x17a45e545f98bd2 0x11b601e846c8bf7 0x4321aec03d06b9))) (q (q (w 0xf43bb410d8bd2 0x3ee07d88808bfb 0x21a160c2c11101 0x17a413740878bd2) (w 0x7960f2888084df 0x220222fc5e908bd 0x36c44044d189a2 0xd4e01e835281b7)) (q (w 0x1d422ffc03d0e91 0xf41534601807a 0x180e01e8a70854f 0x2202266c03d0999) (w 0x1fc44043ed87da 0x5ce0b9888080ff 0x98a2f1c03d0bc5 0x19dc4404263807a)))))))) (q (q (q (q (q (q (w 0x165e2cb88808c1b 0x122a307c78b1101 0xf447a448b807a 0x103e01e840e8c23) (w 0x1662f4803d00b1 0x2202023c5e9008d 0xf42e446178ce2 0x16762f4859c8b93)) (q (w 0x22021a7c34f1101 0x1dc4404125824a 0x6be2f481ae80ef 0x86201cc03d0071) (w 0x90c440403d807a 0x6262f481888433 0x22020f0c1e11101 0x70c440416982d2))) (q (q (w 0x21604288808387 0x1ed2121c2cf1101 0xeec41942cf9ab2 0xfe01f88408777) (w 0x20b22f4c8b119fd 0x1430dc0331342 0x2f4420461d8176 0x188630e802d0c3f)) (q (w 0x276c0e284030dd9 0xb409681310202 0xa9a201c0bb000a 0x100c3de4623863e) (w 0xb442086210436 0x54c15881e90c3a 0x2c2c44241538176 0xedc11c894f0002)))) (q (q (q (w 0x21f437283a70e4a 0x7a608480e310da 0x7ec0b585c10b8e 0x7ee6038a27088a) (w 0x100e569800115ad 0x357c288821b0f75 0x2f4153897705f6 0xef4388872b085e)) (q (w 0xa2c07082b1085f 0x128c34a83870032 0x50420184b9016e 0x351a070c25b01c6) (w 0x10a4209814b16ca 0x4a402985ad07ea 0x16ec4d1800518aa 0x170400185c707e2))) (q (q (w 0x14c1bb81e880a7 0x30c3cf84fd01c2 0x301c08485c10b8a 0x11142e385bb087e) (w 0x24e465b814a80a7 0x25e19e8097192e 0x2dc5d484410d29 0x1404b81410972)) (q (w 0x16ec60381090f3e 0x50205bc1fb0b8a 0x14a070c02d0f1e 0x1e7c0fd80e1016e) (w 0x1124179837880a7 0x25c25886430922 0x191a04bc5bb03f6 0x16ec1108377119e))))) (q (q (q (q (w 0x3342d440b78b8a 0x7fc0da830b0612 0x2640618097016e 0x7ec00284b90962) (w 0x1b0a04bc79f180e 0x10a45f181c91272 0x2a5c25c8141012e 0x30c3cf8c0700a6)) (q (w 0xf1c01040539346 0x866ea84c1092a 0x221204bc61110d9 0x25c04cc86d0002) (w 0x11fc13480b79302 0x43a010c02d0042 0x336436887d0956 0x2c2c08681991271))) (q (q (w 0x8e4066898104d2 0xe1c12d8005027e 0x84251849f088a 0x7ec0298137005a) (w 0x38c2dd85c10b8e 0x301c08480c30f3e 0x66449c81e8819b 0x25c4c08269021a)) (q (w 0x8424f8445019a 0x1e7c002802d026e 0x4242e080c301c6 0x171c2dd81fb180e) (w 0x9e422e402180a6 0x19a458283070706 0x7da066c5c10b76 0x16ec00280cd0c12)))) (q (q (q (w 0x13942e283af0f0a 0x9442040e19302 0x26040708a97094e 0x1704071809709ca) (w 0x10ba012c94f0b8e 0x111425180cd070e 0xac406e844b021a 0xab44cb839f136e)) (q (w 0x14c0108141004a 0x38c3cf800504b6 0x17042e385bb0186 0x860fd8c070212) (w 0x294c13f830b0edd 0x26742014025855a 0x80410f8689017a 0xc1c18581ff02c6))) (q (q (w 0x2f43a9840280a7 0xc3c0b18201043e 0x4346ea409783fe 0x52c4ce89e109f2) (w 0x9e427c40cd8806 0xc4f0814b1baa 0xc06680d5000a 0x672066c19f000a)) (q (w 0x6d418480cd0052 0x2104029809703f2 0xa8c01282ef0756 0x171c2e285bb1346) (w 0x7ec60381090b82 0x30c0108139026a 0x18fc049849e804b 0x6743218a9680a7)))))) (q (q (q (q (w 0x26741938053021a 0x100c06a4053800a 0x25e2e385c10b76 0x1294014839900a5) (w 0xc9c2ef810d0296 0x6d41848097133a 0x268c002819f03f2 0x171c2e285c10b76)) (q (w 0x233c142814a8053 0x7fc1878163043e 0x16ec60381090052 0x9409c81fb0b8a) (w 0x191a014c0c30042 0x233c344814b1322 0xc2c0ff8163043e 0x17142dd8c070052))) (q (q (w 0x94061802103f6 0xc2c50981fe8053 0xab4529834105a2 0x7ec01080250052) (w 0x2102010c0c3180e 0x173c0db402586b6 0x2cec19e893d037a 0xc4a014c5bb0042)) (q (w 0xe52029c4531282 0x27404c881b1356 0x8ec0db80851296 0x14c2e2851708c2) (w 0x170401680210c1e 0x1b943e240858052 0x10b422180ca812f 0x32e2e0802d143a)))) (q (q (q (w 0xb4096844318d9 0x17143e24085810a 0xefc3b4887d0dca 0xa406585c10132) (w 0xa404c40cb8b76 0x28141f08742819b 0x19c21e837b02f6 0x17140928239019a)) (q (w 0x270a033c0cb010a 0x5ec00483e10a02 0x1e52066c02106f6 0x18241b680e1875e) (w 0xdd44a081ff15ee 0x84029831906e6 0x1fc0668981110a 0x19c09981250a2e))) (q (w 0x16ec04280cb0b8a 0xa62e380290b82 0x42738a930779 0x40401086a080cf) (w 0x22014c02900ff 0xae415340858042 0x3360bd8a028197 0x21603f89c90109)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(9,10847144907794660253719),(11,963884132261617799),(13,6899911046515666509959),(16,118210050777223),(17,614090803521047506707745849391),(18,12885418039),(19,136903090692231),(20,118210453528751),(21,1932160244524965910),(22,1581239),(23,128103306305670),(24,139102583791803),(25,516155),(28,20605366681673887102344423472401563686),(30,3948013103325702045758),(31,1135039060379123759),(32,1433702),(34,1139547611097399374),(35,6863013050369096867955),(38,3539006),(39,1121499123834839191),(40,28724166703),(41,6936818041062712983666),(42,139104932995265),(43,126456051392551),(44,579425459663488706752232800306),(45,614088988508747883508341940279),(51,4612167953620597448730),(52,1139516820946280621),(53,1072111691360620170398830813226),(54,70730241085226080816947315),(55,1925166),(58,1824001281002446854),(59,8338910223695779127410),(60,995415378846400626),(63,118210050777243),(65,279253416822489110),(66,118210050777226),(67,9334894774494520754291),(73,5132066197918740406717715165331656),(74,35738289143856),(75,7342856270845887814179475564683371),(76,16913219647),(77,529884280459922632698239615001),(80,299615645461887267889878343702),(81,1139543209829310621),(82,102816619053134),(86,12618036865563303231567),(90,69521204589650608743833750),(91,9298212975323011842074),(92,9187559539076192723097),(94,35738289111088),(101,292768064666525721),(102,70730241089747271422132338),(103,626472924402940925382088851629),(104,96718234826099057001693231),(105,15436898479),(106,76171182126839191988322346),(109,9335174018562608398450),(111,12885418031),(112,3121214),(115,508963937866727472),(116,37480722275687667310362664),(118,1824007880823758854),(119,52174531574125303540517569615538561070),(120,9335043406478376927403),(121,10537320595),(125,9187496482082192269426),(126,138554573144173),(127,1139531114798727325),(129,1139513522344231051),(133,8634062628076712738963),(134,1103501769634365555),(137,11806479223652350386201),(139,8486430115494854254631),(140,1558296054712647754),(141,1085495068377850032),(142,136903627784345),(143,13355924648408021327914),(144,12618117929805699014681),(145,76473192036149335736828076),(157,626472924144618949957228265586),(158,45943645766385134998134831),(159,639039),(161,222104838832168),(169,12282355859),(174,50180425800181940729301195231133532202),(175,6937153602761000305435512970862614),(180,9335133493863415980146),(184,9187537010630480781426),(185,69520134538887693346193522),(187,5111642646223766930734879345967238),(188,1139547609016713330),(189,120410953375858),(191,1612345298024603689),(196,846816881224260179239895752759),(198,109962371203209),(199,1121499123901980838),(201,102816485367922),(202,136905640812658),(205,846779546564911218),(208,7870322661647908724924154431004710),(211,118207567044679),(213,103367400792108542871592982),(214,134155586650226),(215,42041703724415605680471040363668521075),(216,134154512908402),(224,594273483849917990665437323323),(225,76473745632143375913828466),(226,11806781000567619043384),(228,75263971167721363864731762),(229,15503720511),(231,118209782366265),(235,114363101438023),(237,120409074098311),(240,76473745623131776531898482),(241,15705333875),(242,1139547609687761010),(243,136901546647657),(249,9298140883638609731611),(250,124808731189362),(254,96723215973969593341820976),(258,11437499272096421175334),(260,4237642543515028428393852329292736487647207468),(265,7708211984171665776226566818062434),(266,1441187618577784849),(268,1098999819543109746),(274,1441187619047669808),(275,6899906540167461298326),(278,97863179329587),(281,9150449853955188408377),(282,896306371617738378730550288463),(283,9150688560678224183411),(284,14429921343),(289,824258247879999602),(294,105563586273341),(295,6368958884011645846577117779017768),(296,34456525915544702910005271),(298,584378429263391017159820189743),(299,9150666030035837517881),(300,1441187618913452080),(301,131955220938833),(302,102816619585650),(303,100617327632498),(304,102816350888050),(305,97311141642296),(306,9335174026259458310258),(307,819754100241612915),(309,11806208975238779568176),(311,8080637785666051260531),(313,35363220289262872636243974),(315,121510666248348),(316,981901281160478835),(318,139104933027954),(324,76473192153242926384005267),(326,139104664330354),(335,109416530913750071848165423),(339,35738289143864),(352,896319142465953906),(354,6936818045462168944774),(357,11806479223652350386231),(358,1135009371148263485),(359,9150449851753615007760),(361,9335174026812032729202),(362,2398346971951317467174),(363,129666444702583427904978966),(367,1693419987324829752),(368,1693419988130267224),(369,1540278906820018198),(370,579422134970320681087211552942),(371,120410819158130),(372,963886882650996851),(373,1121530463137374361),(381,9298086840439994327101),(382,1414163272303001642),(383,1414163272303001626),(384,1414163272302936090),(385,1414162721943142426),(386,981902380672106611),(390,8855473096552094556231),(401,12349530259),(403,1139547610090455154),(409,6369444173129812637842476311650351),(410,13825851536),(411,37478951172067865624117276),(413,842273745968218226),(416,1121499123834757255),(419,120410684416114),(421,134704335839346),(423,626472923849592648565219623026),(424,1657386792527724592),(425,8855220860884947025980),(428,4243165518152533000218),(430,96723363809133160428929071),(431,569508639874179046496250413171),(432,75264635363083714307678358),(436,1657386792527921200),(437,1441187619047702584),(438,1711436585662906428),(439,1657386792259289136),(440,1441187618913476656),(445,986406529451376754),(446,1103499570611110003),(452,1117027412326383731),(454,837770147146031219),(455,9298280537014675341427),(456,8670811988389457387634),(457,279249568330498086),(458,279253966913945622),(459,1540279456911474710),(461,9335151499467107565724),(462,1139547610761887858),(463,842273746773524594),(465,8043753311868605218931),(466,6936818045460558168178),(467,1558295504352788506),(468,1035947225669755014),(469,1116998272919207993),(471,3383358),(473,544999332492329016),(474,3440702),(475,3407934),(476,9150512907648506642489),(477,8855301948774091194429),(478,3506238),(479,3473470),(481,8634058074443668545626),(482,3948017612972844769342),(484,886401642377635721902182555727),(487,27506161805062804009533446),(490,8634067138824709456076),(495,1974499),(497,103366643630227),(499,1441220604597854264),(500,13577366650333239771216),(501,995415378242396298),(502,1139547609419292786),(503,124259646742642),(505,4612172457219889520669),(506,1121520566459342962),(508,9335174018015335997554),(509,34760417753075723381891134),(510,828762948495360138),(511,1032495794575179479080858001434),(512,1932092074401251350),(513,1135026965751185471),(514,124259378307186),(517,9187460451637516640371),(519,8855220860884947025976),(523,68312389450507019835555954),(525,1139531116342124698),(526,14698569875),(527,6863013045421294633075),(531,9335174021861613166706),(532,1121520564580032626),(533,37783101309046415067316241),(536,916146356987535491015058538524),(537,8633913996085943459883),(539,963871485528449113),(540,15772008592),(542,986406526230118514),(545,6899902034917157068915),(551,4243233078742872473638),(552,623997044287575753677314777203),(555,522480785270915134),(556,1098981675721973874),(557,9298276030114432434290),(558,134152365400178),(559,4746623651378383082843009983168538),(561,508942496181977135),(563,1099002568590942322),(564,9335169526508390031475),(565,842274297670066290),(566,522480784197009458),(568,1099002566443196530),(569,931043344219167655751412285492),(576,842274297670320242),(578,1139547610761625714),(579,9039742366815723110515),(581,481918149437284378),(582,1139534962686836850),(583,36573843357957120254591001),(585,9335169523759611019379),(588,36271648864106050285371436),(590,76473708626048742719709299),(592,1080969475833340078),(596,1139547610493157490),(598,106114549948465),(601,1441214007528095791),(603,1121511768487010418),(605,11142297321521979711530),(606,136903761952921),(607,8338874179505261527154),(609,32989308665882),(610,8670816494190054449266),(612,986406529921523826),(613,75264192533143952200892568),(614,481917599077490714),(615,11806479219254303776797),(616,9335174016363585175666),(619,6490985163970653630572395797905455),(620,481918149437308975),(621,481939041164967978),(628,131953073455153),(630,1139547610090717298),(639,9003065053099081228402),(641,9187564043223428407410),(642,12765628834750780792858),(643,34760565381070958293868591),(644,1062978718233084019),(647,61479310120983581885907971940762877992),(650,9335174026812368273522),(652,1049459124130619506),(653,1139547609687883890),(655,1139547609419415666),(656,113813011087441),(663,37783101309053562094321711),(664,562985691509047338),(665,9335174000970690699378),(666,1139534962821079154),(669,1121520564311597170),(672,8338910223695174844530),(675,35737886384145),(676,569518312461471699435135221875),(677,129205167079563),(678,103366643605651),(679,76473192009125538680750227),(680,4243233078743140909098),(683,4612208498113751007292),(686,1441187618846343197),(687,1441187618644942865),(688,517946946456313882),(690,139102919409821),(692,569508639911113083534869594227),(693,1080977169931173935),(694,111829881547431942942285874),(695,6973707030560253460595),(696,11142342363015744405542),(698,1139543209829310579),(700,4612194984016132833342),(701,626472923849565622568469332082),(702,7932942225441947869299),(704,8486520188039171563634),(707,8043748803866770071667),(710,66195625441946407068024947),(712,8080637788417044865139),(714,124255217016946),(715,76473745564587181741637746),(716,9335110950026084720754),(717,1042382087290659613793833115686),(718,950359589014364275),(721,76473192009122789901680778),(722,70729060313450380912541810),(725,579422134970316159343226077299),(727,6936818044912748806259),(728,76473745587107379573063794),(729,1139547610493419634),(740,13577312604387119996975),(742,76473745587105728291856498),(746,12618554848791562485782),(747,1121515067424546930),(748,96723215973965195295293487),(749,3800425643785434152982),(751,9335174029561348718773),(752,59822521210098784730594229708680224808),(753,465521976333532556917394300990),(756,111230326025496486014885905),(757,8670811987839701573747),(758,32342566113845914806902846),(759,9298280537012527595635),(764,6899902032168378056819),(765,981904029939548275),(766,14020088509751536082989),(767,409863304178384925),(768,508942496182009873),(769,34156139261156903927382064),(770,9298280541962477576307),(771,93694961032858202682998803),(774,1139527816330846322),(775,869297544567668850),(776,8634004018602950770714),(777,109412029908202684592807978),(778,824256598410469415),(779,1139547609688113266),(780,37480832969660159670714408),(781,10067427391),(783,105557277474864),(785,292768064599425053),(810,96768768655403),(817,9335169526508725649581),(822,75264635318065312367788238),(828,563009333223759931),(829,4464621029226359275576),(831,35738087718941),(832,213856219643910),(834,75264635367604908268863694),(835,213308745809960),(837,222652312666118),(838,224851335921670),(839,224853617901608),(841,8633923006042299809964),(842,9187577558973267247304),(844,3547451),(846,76473745650164369345388712),(847,4612194984015730008106),(851,4612208498113751253054),(852,4464621029225822404656),(853,8486322008206566809616),(854,10536738863),(857,220455571390504),(858,76473561092630749182853276),(861,162181455118376),(862,32038674276311596202786826),(864,164378196393990),(868,120409141239978),(869,3547439),(870,14429905050),(871,13355924648406880313355),(872,121510397894811),(874,8486326530506415587462),(877,3547447),(878,8634112159971199967296),(882,119860592730187),(883,12282183815),(888,4612194984014522073136),(890,3547457),(892,8634112156672665083962),(893,222656742391880),(894,11806479192865622130736),(898,100949254004974105169363023),(900,7018293144695921571928420030791706),(901,12886327359),(903,3481935),(906,14698070155),(908,3449175),(910,3514711),(911,1441187619047702576),(914,3416411),(917,3514715),(920,8634112154473641828406),(923,842270998598467723),(925,3023207),(926,8486470661088258408595),(927,3449191),(928,1121524965713928361),(931,1695790),(935,3416427),(945,11806425149669825175577),(947,544997681681326127),(948,3481963),(949,62126769537071),(953,50179614501320403205255507223513284614),(954,139100906021032),(961,842274297670394006),(964,91277847448039477437923375),(968,1139543211641249949),(969,1035943925054292115),(972,8633918497494601515146),(974,1499200),(976,79172421165135),(981,1053958323832209555),(983,1080969473349263407),(994,109417084915129658790273098),(998,70729835076710823032340616),(1009,9298194926832661831741),(1041,927847086018789423),(1103,93696215596106098189680687),(1108,14832836817),(1109,93696215650149293718151206),(1110,139100771664029),(1112,136354877808745),(1113,963870386017198219),(1114,3449209),(1116,139100771729565),(1117,3383599),(1118,120409074057386),(1119,842273747645841542),(1126,3481959),(1127,8855486620552029077654),(1128,129205234262155),(1130,856730678146176996341057290266),(1133,116562259992721),(1134,120408805294214),(1136,1441214007528063023),(1139,8855473083357954695207),(1140,950361788171845811),(1141,9298145413631751454874),(1143,11437526296992653131814),(1152,139104596893867),(1154,1121523864993988761),(1159,3449143),(1162,563012080190840879),(1163,3416379),(1164,128658296430691),(1167,12416393279),(1168,14698111110),(1169,12282183818),(1172,7932942225992777425031),(1174,139103053766856),(1177,136352327213111),(1178,136352328237113),(1181,869297544769192109),(1182,1139516821147631770),(1183,14698373270),(1185,842267148361449518),(1187,12550627462),(1189,12550586507),(1190,12214345791),(1191,12886392895),(1192,1085473625686343855),(1195,9298276032309361516649),(1199,66524816007216),(1202,103911432658991),(1204,1523775),(1206,8486484121853924925523),(1209,995409880751325339),(1210,8486340029205837258813),(1211,9298212941231439749181),(1212,13208413754460270542886),(1215,3481969),(1216,138553096110173),(1221,3449203),(1225,1695856),(1226,8486484158686758821927),(1233,1859759),(1234,1918659564040838266886),(1235,32340684347767820887670790),(1237,16643465271),(1238,12765664862997775466522),(1243,118211594363033),(1245,111225787599529898595065903),(1248,9150639005139001606187),(1249,120960977617083),(1252,14429667475),(1253,1261591),(1254,12282183827),(1255,13208332681418425950255),(1256,31131758528153741401669642),(1257,995415378779332754),(1258,1017933926738837618),(1260,11806461178466844139537),(1265,139104597278893),(1266,101716571013289),(1269,102265117949968),(1271,118210050842763),(1274,11585073225236054728730),(1276,13825605679),(1281,8634062630277010899082),(1285,83568722632727),(1287,136355885326525),(1288,1080943079768596527),(1289,810745251451175057),(1290,14020088508102268911676),(1293,132504036687936),(1297,13577366650333239574576),(1298,7084252354570109820987),(1299,118211594215559),(1300,995413729243398294),(1302,118207835881606),(1304,14429667466),(1308,119311374590104),(1309,8080520683831147503784),(1311,121510733439126),(1313,1433678),(1314,136903694680169),(1315,17833685210871661313736710),(1321,968374537145409671),(1324,139104060383445),(1326,9039899997201130422428),(1327,98416626581638),(1331,120410617782426),(1334,1661884893925785638),(1335,8855274888140710928435),(1337,11806479192865823457309),(1339,120409141239986),(1340,13356005721448725102666),(1347,12215238719),(1348,52176945458194211648724393209652174875),(1350,1139513522210095274),(1352,10336018567),(1357,8486475169637500305608),(1362,8486331036855090659496),(1363,13208413754460270772294),(1375,986403780672577675),(1379,120410953179271),(1380,1121528812863414441),(1381,1892398),(1388,12282159242),(1391,1139540462124204220),(1397,8486484144393913065499),(1400,1040449725516931207),(1403,9187577558973266985127),(1404,136902151184556),(1405,13577348635934797389872),(1408,120960977551547),(1410,9335151511563212128460),(1411,9335174027361318961352),(1414,68723839295536),(1420,139103053611165),(1421,13429788193594314154028),(1425,213856823689222),(1427,972895730301067417),(1429,120410953146502),(1432,74962293209714411527602344),(1446,56826413437437686773571754),(1449,1666466566462398514),(1450,85768014356507),(1455,1139544862318362829),(1458,136903762043084),(1462,1441220604597854256),(1463,1139547610493149365),(1464,616564265785070719723181252782),(1465,1139539913106481325),(1471,515043509127709528072547041414),(1472,968376736504135827),(1478,8892393620597372199057),(1479,11585037196439035723823),(1480,130306826453197),(1483,986403230916870298),(1492,9335174029561080512725),(1493,9187564044322335940742),(1494,1139544861915447469),(1495,1121523865060548665),(1496,1121523865061097589),(1500,1842034374364004401),(1508,101167351930931),(1510,118210050842758),(1511,132505379938449),(1513,12618090910408166268950),(1521,124258908258418),(1523,1139547610493157557),(1525,9335174031760506552529),(1537,116008611299462),(1538,116009685147786),(1539,14429667463),(1543,1747432393037717551),(1544,1819489987075645487),(1546,102816485294234),(1548,981904030141407378),(1556,842273747646120104),(1557,977399328853729337),(1558,9187460452737296728210),(1559,13355929156955920621615),(1561,1139531116342476954),(1564,972895730300936330),(1568,13826007087),(1571,136349643120727),(1575,6899906535768877908119),(1578,869297544769167533),(1579,98416425255046),(1581,9187311815255613735056),(1583,8486470663288824971398),(1586,136353804386393),(1588,8597218685024632193230),(1590,14429642890),(1602,6936818041062713122950),(1607,13208386729564038815782),(1609,1974318),(1611,1121502422705234089),(1613,108202698242195238399959087),(1632,120410617364555),(1639,11437499272096421175318),(1640,136901614297260),(1645,846779546028318867),(1655,297140974715081595626671513649),(1657,6863017558368784269427),(1659,1914089222441812010),(1663,13577312602188029632529),(1671,921139219441970303187357696050),(1675,13872496542763753201720),(1682,15906685155),(1690,1010270902270517682980094640178),(1692,7261399777570449922909246547361830),(1693,103916131229862),(1695,9150404801458388541468),(1696,76169411027718040785748122),(1698,108202661326189092844003375),(1703,9187577548526832779416),(1705,9335137985368885264541),(1707,1139543211641364653),(1711,9298239962829606625341),(1712,136904768684089),(1717,1080992568866095151),(1724,8634098644228005576842),(1725,13208332681419566997542),(1728,1139540462795194525),(1729,109411734719758510718410799),(1731,23878203610465966420541450),(1737,98967926169768),(1738,108203104088588605979025455),(1741,9335151511563211907253),(1742,8855491099955487432747),(1746,1139543209829400749),(1747,76473745668169972097417368),(1748,76473745533047689356681368),(1758,69521167673662056447795350),(1765,9298212957725321977899),(1768,16174817327),(1770,9150553451042148909206),(1784,1040432681274458250),(1785,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c0bb86610431 0xa4010817b1386 0xc4c18b86cd0886 0x43e03f8085037a) (w 0x100c10080951081 0x1ec43008820824b 0xed4487829d102a 0x16ec09281ff029a)) (q (w 0xa420181770262 0x8ec087894b013a 0x6f41898319062e 0x8403f80850d9a) (w 0x1db437a82588043 0x21044a682a6821f 0x52c4f285cd0756 0x110c05980291346))) (q (q (w 0x1b344a58319182a 0x6f418980210686 0x284a010c07f010a 0x143467b407f8446) (w 0x145c07d4085877e 0x113c3f740fb8a06 0x113c41741258fe2 0x9ec23641299062)) (q (w 0x13434c8241171e 0xd4424c836882c7 0x6665dc8d3482ef 0x204a0dbc1470d39) (w 0x7a6418882f1b2a 0x343a0fbcd951029 0x7dc42241fb8efa 0x91c26641f79086)))) (q (q (q (w 0x88e38c83b48433 0x8ec0d8425997a6 0x9a64af88408363 0x212c33f86c9106d) (w 0x364c0ef82690fee 0x5140a482010452 0x23341df422989e6 0x179c29e8c9b04d3)) (q (w 0xd8c42e8df30876 0x16e44318811111a 0xa162d385b70b76 0xa2e6d2813705e1) (w 0x179a151c28f0cc5 0x18429e87bd0876 0x15c43d83b50b36 0x94147884110a6))) (q (q (w 0xa14151880705df 0x8a42dc85bb0b6e 0x12fa114c92d0b4e 0x2242f38a0f1476) (w 0x1464264846713aa 0xf7c114817b1452 0x5140a4828f125a 0x137a114c4ef0b4e)) (q (w 0x361a142c4bf0b2a 0x181c031823d040e 0x214c02b84d904d6 0x20b4420893510fa) (w 0x1b6c37a828f10c6 0x201c0e68025009a 0xf7c142817b0b76 0xd2418c85b90b6a))))) (q (q (q (q (w 0x8a4335828f1aae 0x179a114c5b70b4e 0x77c583855917d6 0x79413e848509de) (w 0x98a114c5a70452 0x15642d385e71ac2 0x201c158855e847b 0x2f3c3de85bb0c9a)) (q (w 0x15642758841047a 0x9402686f5125a 0x98a135c2290aea 0x179c3ea88410572) (w 0x13bc13588a9097a 0x942d3892d0ab2 0x2e32135c2290aea 0x111461942858876))) (q (q (w 0x91c2b085f501c6 0x15642dd880703d2 0x1cfc304828f0a7a 0x15d401283b51316) (w 0xc644f185b70b6a 0x9ac6ab85a70cd6 0x136412a42a38452 0xbc6123884106e2)) (q (w 0x209c3d9820b0129 0x2f3c2dd880705e2 0x13437a82a30bce 0xc640ef86270b6a) (w 0x9ac3358d5713c6 0x8a42ba80250b4e 0x9ae11982a683bf 0x227c44342a3904e)))) (q (q (q (w 0xbf426c89c1108a 0x1b6c34c82a3048e 0x16ec2da8807009a 0xc642ba8025051e) (w 0x8a40ef84690686 0xd0c24941df8b6e 0x16dc17742298292 0x199c14683850b72)) (q (w 0x2a22146c8070b4e 0x156414242a389b2 0x15411e884085df 0x1e4402a80251632) (w 0xe1c1d18862847b 0x21f443d803d0e0a 0x16d41df870f10da 0x13d41a685a7090a))) (q (q (w 0x8f421285b7008a 0x1e4402a802503be 0xed438c8188808b 0x129c5b284bd10c6) (w 0x943c884f7008a 0x77c2d38055090a 0xd342344045869a 0x98c1464189808a)) (q (w 0x19ac27b88410576 0x942d3834d0312 0x326c431423d8b76 0xa1442e80790a7a) (w 0x1e2419b42858b72 0x157c10582150566 0x1cfc14285d90f8e 0x1341da86f50d96)))))) (q (q (q (q (q (w 0x212c44a888d1aa6 0x19442dd8807047a 0x4440ef81cd051e 0x624335860d008a) (w 0x16dc012834d0b4e 0x6261348526808b 0x11605185b50089 0x52414780550515)) (q (w 0x9430f4055828a 0x1f9c31188288147 0xc7c2b042159076 0x1d2c2f08d0e847b) (w 0xadc359868f0efa 0x7bc08f42698566 0x16e42dd8829100e 0x20c44158269017a))) (q (q (w 0x1cfc0e686510b96 0xefc3b483b51316 0xa160ef8055004a 0x55c145c2071a71) (w 0x172c05e85bb100e 0x941da873f039a 0x18242f9823f04d2 0x172c14283430cce)) (q (w 0x1cfc2d381cd0ca2 0x15401283b51316 0xa362dc8856850b 0x24e31f809318d1) (w 0x218c1c982550ab2 0x105404385e3033e 0x189c4038157051a 0x199c2dd84e50c12)))) (q (q (q (w 0x1be443883430cd6 0x169c14782850a1a 0x16d43198055004a 0x67c2d7408783be) (w 0x143450d8845023e 0x20fc41388450686 0x52414785b5010e 0x15401283bf0ed2)) (q (w 0xa9c413408783be 0x11a411482330632 0x24c43142298b4e 0xbbc5e785e30bce) (w 0x98c2a387bf0b72 0x182433584e510de 0xd0c2d386670c4e 0x25b408e88628127))) (q (q (w 0x47643783c5088a 0x1f5c08e85b910a9 0x139440380930572 0x210c1a1866b0b76) (w 0x16d4043882f110e 0x942d3828f0452 0x210a043c1df00aa 0x24e57587ef047a)) (q (w 0x3ac2da83c304d1 0xc7c2ae89f50576 0x1bd40e686510b96 0x262c39f804d0d32) (w 0x21c0498025076a 0x21040ef804500aa 0x14343f8411d80aa 0x18242da84308453))))) (q (q (q (q (w 0x9a2119c5a70cce 0xa9c2da82bb0452 0x4743f282330632 0xed439f898b0126) (w 0x19442e58087048e 0x1540128045039a 0x24d40e2408783be 0x4765aa886c8127)) (q (w 0x472043c5b7010d 0x201a0e6c04503be 0x16d42dd887d0916 0x80404a41cd839a) (w 0xfbc2b184fb0236 0x9aa08dc02504ee 0xf7c420811b1aae 0x77c0a2828f0b6e))) (q (q (w 0x21c02a8025008a 0xd0c416411b839a 0x169c0e6811b090a 0x154499411b810e) (w 0x169c08d8319090a 0x2cc410080a3010e 0x120c13b84fb080e 0xc643358667090a)) (q (w 0x11402a80870236 0x1160a285a703be 0xa5a02ac0290061 0x10f2009c2990026) (w 0x105c4ea85950112 0x22630481b0810f 0x28e223847508ad 0x35208dc6430711)))) (q (q (q (w 0x41422140d58132 0x73618e850e8363 0x206c3de82b90a8d 0xdaa0efc8410faa) (w 0x10041de42298576 0x8f609b88b28467 0x10742d542559296 0xb34512884c84c7)) (q (w 0x3860708a1484d7 0x11a13bc58b0109 0x31c2c34047818e 0x2942c88304818f) (w 0x88c1cb4285882a 0xa3646d84228447 0xa664198463104d 0xbbe20a813f0465))) (q (q (w 0x1e640e3814904cd 0xb3441342f18bf2 0x314431426b84d6 0x5042b2803e859b) (w 0xbce0838b97086a 0xe0c23d8b05007d 0x1084179846513a6 0xb404582850b7e)) (q (w 0x171c40380c50162 0xf3426d42f395b2 0xe4c1c385230846 0x6a42e1887b0466) (w 0x21fc43e882d041a 0x2742df82851082 0x314016808b088a 0x4fc2e38807059a))))))) (q (q (q (q (q (q (w 0x22c00482f3082a 0x27417742858182 0x16e414242cd888a 0xbbe26989d2850b) (w 0x105409f84630e8d 0x206c42082b91326 0x1192179c7d5050a 0x88a182c38307b6)) (q (w 0x1a5416b422398ca 0x11ec2dc85c3077a 0x105409f838108ee 0xb5e4318445013a) (w 0x27420a813f0445 0xda2111c863088a 0xf2c107853d01fa 0x129c43f87bd0c2e))) (q (q (w 0xebc38e8761072e 0x171c2108807077a 0xba42dc83850446 0x542df813905ae) (w 0x3241778305003a 0x27420a813f10c6 0xbcc142808b088a 0xb5e1f280088447)) (q (w 0xe9a177c0c30116 0x21b43f6882d01d6 0x3ae1de872b062e 0x3ac11d80570539) (w 0x201c40d83b5121e 0x170c20a813f0b8e 0x31b4024804b0266 0xf341428445013a)))) (q (q (q (w 0x126179822305de 0x25408c8115074d 0x1fb4028820b0e56 0x201c420886d0f7a) (w 0xf3420a813f0b8e 0x111409b8135025e 0x22c05782d70092 0x83c3c440498092)) (q (w 0x1ef443d882d10fe 0x134365881b10fa 0x3ae21188db00a3 0x11e41428c03003a) (w 0x201c2dc85c309c2 0x1242e38415027e 0x191401141158b7e 0x108c5cb88a90782))) (q (q (w 0xd2c431801d015e 0xbc43cc817b0b4a 0x16fc270808b022a 0x4fc2e388070b72) (w 0xa1402485c3082a 0x24d42a38840803b 0x35c1a586490f7a 0xb9409b813501b2)) (q (w 0x16fc04580c904de 0xa1402485c7100e 0x15ca011c01d0006 0x21fc109852b0072) (w 0x21f448c887b00ae 0x67c39f87950e9e 0x17e41da83af076e 0x16fc045802302f6))))) (q (q (q (q (w 0x4fc2e388070b72 0x8e14285c3082a 0x105409f849b01d5 0x35e14284790092) (w 0x4d420a813f00a1 0xc01180d70192 0x170c2dc8807003a 0xa1404585bf0b8e)) (q (w 0x300a00ec04909c2 0x2212011c01d020e 0x1ef430b820f1446 0x129c632887f10fa) (w 0xebc38e8761072e 0x4fc17388db077a 0x1462128445082a 0xba41be83810d29))) (q (q (w 0xe5c2538c6500a2 0x2bc43183bd0e3a 0x170c40380230186 0x171c2df85b90846) (w 0x111404e8415027e 0x7426a80490116 0x126c1198862803b 0x105409f801d070e)) (q (w 0xb3200ec445013a 0x8e24d8863070e 0x17241a884ad1081 0xebc3b0887f01fa) (w 0x14620a813f100e 0x220c49a84ad0d51 0xa74158823b04ca 0x21ec02b887f0536)))) (q (q (q (w 0xed448788071036 0x10940288415027e 0x170c2dc85bf0846 0xa1402480230b8e) (w 0x171c02840c9813a 0x4342dc85bf160a 0x32413c84790706 0x8c290808b003a)) (q (w 0x156c482401d8092 0x12608b83928047 0x1462dd8dd1100d 0xc9c442832b0aad) (w 0x11743048d171106 0x268c019823b048e 0xc0a064c5c510f6 0x5344e580e30caa))) (q (q (w 0x22d40648297072a 0x13434c83b5121e 0x4cc3f680331036 0x14443f802d105a) (w 0x1b2404c40c990fa 0x80421540d78de2 0x21f441680c90066 0x171c42981390f7a)) (q (w 0xdd40fc80d681d7 0x16ec43f88850402 0x22c457c819c81af 0x25fc0a583e90a7a) (w 0x1c6c3078015036a 0xb8c2d5800903fe 0x4b4222808b180a 0x95443e81091406)))))) (q (q (q (q (q (w 0xb401488630716 0x17b200ac87b10a6 0x35c00a886d0132 0x3ac0148863014e) (w 0x171443f825b10f6 0xb440d887d0b76 0x214c09b87d50272 0x50a045c8850b8e)) (q (w 0x27c2c7818100ea 0x17c6678351040a 0x243c3b0826d02d2 0xed41d780e70296) (w 0x96c1008221043a 0x144064803310fe 0x214c0458055105a 0x4e43ea87bd0b8e))) (q (q (w 0xb440d887d026e 0x52c29e8be680eb 0x1a4100822101ce 0x26ac41680330562) (w 0x1e8403a802d1036 0x154028887f0272 0x50c02f868a8117 0xbf401d80e5034a)) (q (w 0x22c1bc83190ac2 0x1f543de82bd056a 0x4cc3f681370272 0x13434c80750562) (w 0x206c123803310fa 0x17e02a882d005a 0x52c09d88e903c1 0x290a045c02d02d2)))) (q (q (q (w 0x1444d5808b00be 0xb440d805500d2 0x15e202fc0750562 0x21fc12d855703ce) (w 0x20b402880330656 0x42460c406990fa 0x175c0ca84b708b2 0x31540a583390c1e)) (q (w 0x221415880690052 0x4cc3f6813900be 0x1d4016881b1356 0x29b2045ca43082a) (w 0x80437883510526 0xde443f80fd04b6 0x246419c838b12a2 0x1714431814b10f6))) (q (q (w 0x2214158802918aa 0xb440d813900be 0x21f4521841500ea 0x290c20a80690116) (w 0x26ac02f88850562 0x206c09c81330fda 0x15e2034c075005a 0x262045c5db086e)) (q (w 0x96c43d808b002a 0x214c2dd85c510fe 0xa443180a70b8e 0x5141108c9706aa) (w 0x26ac3ea8069028e 0x21f409981370272 0x1d4158802d1036 0x33ba00ac05f110a))))) (q (q (q (q (w 0x384153809508ea 0x6c0c740298aae 0x30b200dc14905a2 0xea202fc3e507ba) (w 0xc841144069892a 0xf9c0778b6c80eb 0x74435e408b8642 0x185c5af8b648133)) (q (w 0xd040a540c984fa 0x14041ea401b8036 0x32603c80c881af 0x3752072c45f1079) (w 0x12a2075c49f08fa 0x1862077c57b0e82 0x4360e9820d040e 0x20ca079c0bb01e5))) (q (q (w 0x211c410889b00ea 0x1bb426b4075913a 0x118a08ac0df075e 0x118a08bc8590772) (w 0x1a0208cc365126a 0x303c09dc06500c6 0x257c0a2c07b04e2 0x226c12b829b052e)) (q (w 0x45c08c882111ce 0xd9408a83b5121e 0x14941d682e08233 0x98c50141698a8a) (w 0x2a1c2e080148303 0x6760e58195805a 0xab40b9857d0d99 0x6744b480c50042)))) (q (q (q (w 0x7860ca870a8397 0x2b640f3c9690f06 0x7844b4873703f3 0x25a44a381e7054a) (w 0x251a107c1e70182 0x25a40f382138182 0x33fc39d83c8843b 0x14fc05087ad0fb2)) (q (w 0x21ec0ca8841027e 0xb240878cfe8143 0x21943e987b90a7e 0x21fc64283190142) (w 0x16ec441820100fe 0x7e40de85c103fe 0x12041548253043a 0x210409f820f031e))) (q (q (w 0x7840e5819d12d2 0x79c05880c1013a 0x84c4b4407f832a 0x43e4a389688143) (w 0x15b42f8803704e5 0x94019850d023e 0x262c226813f032a 0x26b439487270ed2)) (q (w 0x38c43e813f07a6 0x2e2e0810f0016 0x1c941d383d310f9 0x113400581ab0e2e) (w 0x21b409f85c101c6 0x89a005c9690212 0x25a4050800b04ba 0x1040f0400b83c2)))))))) (q (q (q (q (q (q (q (w 0x87c62d400b8016 0x27940ff81af05ea 0x89c129830b060e 0x17041cf886b0b76) (w 0x2b64430816b0002 0x3dc00588030012 0x37c08281090202 0x247c0ca823912d2)) (q (w 0x186c373800180fe 0x25a40de89228017 0x25a2012c1e10002 0xa840054033862e) (w 0x1fc00080250066 0x40ca894e8003 0xf403882248003 0x2e000804d0dea))) (q (q (w 0x12bc1d38b230e41 0x40c44025879e 0x10600083bc8067 0xeba026c0010099) (w 0x30a454640718002 0xeec153407f8296 0x1b52050c001108e 0x60c12740df83d6)) (q (w 0x1bd434c837106d6 0x41ca410f8002 0x408c806e823f 0x113c14a82e2827f) (w 0x4065416b8002 0x60e28688908197 0xbd20c4c00106b1 0x8920cac327091a)))) (q (q (q (w 0x438f419d8002 0x72e000829a835f 0xa5a0f0c00106d5 0x414e41e78002) (w 0x7fe0008a7283f3 0xed2107c0010765 0x41db42138002 0x87e00083be843b)) (q (w 0xfea110c0010789 0x42bc42238002 0x89e000844e844b 0x123a11cc00108ad) (w 0x43b9424f8002 0x256000809484ab 0xe4a131c0010aa1 0x433d42658002))) (q (q (w 0x9c600086a684db 0x7f2139c0010d51 0x40ae41fd8002 0x2f600080bc82bb) (w 0x176a0e2c0010389 0x42ab42858002 0xa5600084da8527 0x117a14bc00108d9)) (q (w 0x41a9429b8002 0xa9e00082a6853b 0x181a154c0010c05 0x40d042b58002) (w 0xaf600086108343 0x103a166c00108c5 0x402c42d78002 0x39e00080e680b3))))) (q (q (q (q (w 0xe204dc0010135 0x401e40398002 0x34600080d0807b 0x122092c0010249) (w 0x410a40498002 0x8a60008228842b 0x8ca13bc00104ed 0x412c42338002)) (q (w 0x38600080e084b3 0x4a2042c0010109 0x404141298002 0x58e00081628107) (w 0x28a009c0010025 0x414c40a38002 0xa600080288533 0x24a072c00101c9))) (q (q (w 0x403a40938002 0x45e000811680eb 0x72a000c0010231 0x47a08cc04d0db6) (w 0x46a044c20f0112 0xb41a7411b850e 0x66e2c6819a823f 0x138a107c24b0999)) (q (w 0x92e1f28715003a 0x211441882cb1129 0x92a143c897103e 0x5ec26f4107820e) (w 0x9b40d389788497 0x145c0fa8af0834f 0x17fc09887f883eb 0x233410f426d90f2)))) (q (q (q (w 0xac415342cb991e 0x11ac1d282aa85c3 0xf5c36742e384ba 0xbf401d82fe85cb) (w 0x23344c582688077 0x84c05e850d063a 0x257c5868095043e 0xfb446742e99122)) (q (w 0x2740fc42ef8b66 0xbce01c808485e3 0x20a17eca6f1041 0x2740e5408380ae) (w 0x9920d3c157034e 0x17ec25242ff80ae 0x9ac2b043058946 0x16e02d88a28613))) (q (q (w 0x185a047c08f04f1 0xae408c42798972 0xc2e15c81ca8233 0xcae1588c2b0c99) (w 0x132a19cc59f0739 0xd06017864d032e 0x3e0078011044d 0x24b2008c1b5100d)) (q (w 0x6d630b85b30aa6 0x8b21a4c2b10389 0x55c6a281f90476 0x57618e815c845b) (w 0x2221a5c4f30fd9 0x57a015c0410056 0x1bb4045408984b2 0x22e10e891700e2)))))) (q (q (q (q (q (w 0x21f40afc3210051 0x4a12cc87f110a 0x80c08740138d76 0x2c340d4804d069b) (w 0x1a3439c434f8642 0xb242ae43518a26 0xc6c10b801286a7 0x6b2009c229063a)) (q (w 0x164c30485730a16 0xd321aac1a50bfa 0x22746ce8b0d0642 0x16a1acc04d1066) (w 0x21b21adc2570576 0x1b944d642bd857a 0x4a1b1c87d10da 0x91c4af82bb0ece))) (q (q (w 0x1c43768889103a 0xa52009c213121e 0x343c17c85731636 0xc74347875d0f02) (w 0xd96109898b0636 0x6960d281d30ae5 0xd940c2817d0595 0x5f628682a7017a)) (q (w 0xdbc074c1d501d1 0xb0c163836715f6 0x6163b582cd0a7e 0x74e347878108e5) (w 0x9e20eac2170339 0xadc0ea427980f2 0xf9c29e8bae83ab 0x89619082250526)))) (q (q (q (w 0xa4e19c8b650c2d 0xb6c0b084970559 0xb1e30b80db09da 0x6d2165c4b516e1) (w 0x12c454d433987f2 0x34c276436b88aa 0x9f41fc868481a7 0xfe4336436f82f6)) (q (w 0x9a21b8c17b04fa 0x696286817d034a 0x223a045c08b112d 0x69417442698a62) (w 0x2c145c88664834b 0x17cc2fb8609088a 0xdce00a880685d3 0x20921bac609052d))) (q (q (w 0x207c41084330d3e 0xc9426c43778e62 0xe44e743258482 0x58c26383028073) (w 0x58e02686990482 0x50c4e880ed041d 0x15dc2c783d902c6 0x8743a78731010a)) (q (w 0x54640e815902a2 0x8ca01cc039185d 0xad41a880ab045a 0x55c1c58d4500c6) (w 0x1cfc02686db0ace 0x170421c41598426 0x23a4276420f8272 0x170c19a422d864e))))) (q (q (q (q (w 0x20b443e81a905fe 0x54403813909d2 0xa5200ac02d041e 0x262c2fb84451982) (w 0x14400a42418426 0x1b6c39f81a6802b 0x93a028c04d0426 0xc344e7424f8a7e)) (q (w 0xba612382e88607 0x201a186c44509b9 0x6fc403416182c2 0x71e0f581c6837f) (w 0x201a0dec1bd100d 0x7ac118416d82da 0x5d60f581748463 0x1eaa19ac9a3100d))) (q (q (w 0x7ac3c9435183d6 0xd7e0f5835e86f3 0x168a1bec443100d 0x1174403438183d6) (w 0xe4e52988068713 0x2eaa1cac3fd100d 0xd8440343a383d6 0xe9e0f58aa486c3)) (q (w 0x13fa1d4ccdb100d 0x7ac2b443ad83d6 0xece5a68806875f 0x201a1dac1eb0b01) (w 0x7ac3cc42c5858a 0xee60f585a4876f 0x1cf2036c1eb00d9 0x7ac2a743bb83d6)))) (q (q (q (w 0xefe0f58692877b 0x1282085c1eb0215 0x7ac14443c183d6 0xa760f5829c8513) (w 0xb5a0b9c1eb02e5 0x7ac05a42d783d6 0xf0e0f587cc816b 0x201a091c1eb0245)) (q (w 0x54c403405380a6 0x86010880682a7 0x201a0d8c1b1100d 0x7ac274405580aa) (w 0x7ae0f582ca878b 0x201a163c2c7100d 0x11c40340d381a6 0xd5411d84d8808f))) (q (q (w 0x5442042cb8652 0xca4147813e8653 0x74a09fc5b50b7e 0x1e1410b82110636) (w 0xaec038895f054e 0xb5c09880a083a7 0x85e098826a8143 0x19343248b5318d1)) (q (w 0xa4c1b8807886ab 0xad405582548527 0xbe412ac15703f2 0x2d945d4838486e3) (w 0xdc04c43c78816 0x143a04cc82f0976 0x264123831d04aa 0x1dac0ea82cd04ea))))))) (q (q (q (q (q (q (w 0x1b2c03886ed041a 0x84c4c5804d0db6 0xac4299839a8133 0x9f43b582cd0632) (w 0xac42cb851a84ab 0xf263b582cd0632 0x14f407380e906d1 0x1d84328828f0656)) (q (w 0x39e13a820d00e2 0xb34073809910c5 0x1944319876b03aa 0x39e19480710dda) (w 0x1a02074c4b906a9 0x3a443182b50156 0x18c15882b90fb6 0xbf410281f90342))) (q (q (w 0x39c41988e710b2 0x1b6c365828f0652 0x39e109898b009a 0x209c42181591075) (w 0x167c24240e9802a 0x5663b583c90632 0x3a40ac83031111 0xb4c285829310c6)) (q (w 0x159c14785bf01ce 0x4fc03782130e7e 0x6cc03d86c081cf 0x72c01b800d03a2) (w 0x55c25d820503ce 0xc6c0a7850e801b 0x20bc123831d040a 0x3610680d1001a)))) (q (q (q (w 0x2ec2019c1570065 0x111429482970a7a 0x274251849f070e 0x1cfc02686db03f2) (w 0x218c01bc4b90426 0x2643ef815700f7 0x24543b182b1111e 0x1c43768633059a)) (q (w 0xfc03740d1848e 0xdc2073c0e7002a 0x2f425d8275056e 0x13436d86cb012a) (w 0x18141b5838481d3 0x16d4073413f96ca 0xccc37e40e78b7a 0xc8437a86db0d32))) (q (q (w 0x4b409a88b2829f 0x6ce15a813a82b3 0x73214bc1310f85 0xb343b581d50566) (w 0x84c4c582e8839b 0xbf6009888c85d3 0x143417484f30125 0x1bb4147887d05fa)) (q (w 0x39c416884100e2 0xacc0cc4093802a 0x13cc1a581c50cfe 0x18cc43f891905d2) (w 0x1bb400a88410126 0x84c4c5824700e2 0x24e416865101ce 0x1f4108831b1349))))) (q (q (q (q (w 0x333c05e82a702b6 0x75402686db040a 0xb9403ec0710dda 0x17dc49a887f10a6) (w 0xa3c43e82fd0a1a 0x8743a782131316 0x694444415b848e 0x262c10e874f0e7e)) (q (w 0x30ac33641998426 0x218c222860900fa 0x15b42fb85f305ca 0x21ec429886d1232) (w 0x56c319887d0332 0x19443a380931082 0x84c4c5828f002a 0x91c073821d0e9e))) (q (q (w 0x3e4184407d905a 0xc32049c01501c6 0x19e42fb83cd09ca 0x3f444289190f8a) (w 0x262c00a80931082 0x39c10e874f0426 0x24e03e882d048e 0x1d1c42080970115)) (q (w 0x54416807d0126 0x1f6073821d0e9e 0x1f5a045c1831111 0x8d442240938572) (w 0x2134423883b107e 0x9240fd40979086 0x3c0adc9a70d66 0x12cc159857103a2)))) (q (q (q (w 0xa640ab853f0a86 0x7a441888271066 0xa3c00a882f0df2 0x13436580710dda) (w 0x39c109898b0e7e 0x1744617418380fa 0x211436e81f70f12 0x6661478843108e)) (q (w 0x2640ab82b100f5 0x2244443800d0fb2 0x91c36d80710dda 0x1f40c181991316) (w 0x84c39f821d0e9e 0x54073804d0d96 0x1d9c3b188950c66 0x66403886ed1122))) (q (q (w 0x8743a7807d0306 0x13436582130e7e 0x812006c01501ce 0x13640ab878906ce) (w 0x36044ca407b848e 0x50c0aa858901da 0xb340ea857102ee 0x22240098975041a)) (q (w 0xc6418d831d00f6 0x340d4821909b2 0x540c182470332 0x1c43b086ed051e) (w 0x1cfc02686db0d96 0x39c10e874f0426 0x209a006c65100fa 0x13436580150332)))))) (q (q (q (q (q (w 0x8743a782130e7e 0x20a2009c07d01ce 0xf3420c84250846 0x273c53c89bb070e) (w 0x1be441888331072 0x1cfc0388761105e 0x39c10e874f0426 0x266006801300fa)) (q (w 0x5444880d1050d 0x39c03886ed051e 0x264006801300fa 0x6a403d826881a3) (w 0x26406880ed848e 0x1b6c03e8013001a 0x2b2c006c04d0d96 0x1f5409a87bc8027))) (q (q (w 0x162c197817680fb 0x7f40978d3e8133 0x1c4376820d11c2 0x3461478115063e) (w 0x226c4af81311421 0x45418f80d10fe6 0x73444840d1851e 0x262c12380710dda)) (q (w 0xdd433341158426 0xd42c486810102 0x15c4343817702aa 0x1bb410681d511c2) (w 0x13436580710ec2 0xc6c18c82190352 0xd612384d9063a 0x170c42c8061052d)))) (q (q (q (w 0x136418f80350fe6 0x14740688633022a 0x541948651048e 0x20b40738013001a) (w 0xd600a803e801b 0x177a006c013001a 0x4e193822d0502 0xcd400680e7051e)) (q (w 0x1efc29f81d2807f 0x1fb2040c95f0436 0x157404080d18262 0x220c03886ed0576) (w 0x3441686510652 0x456565808190fe 0x45419487671105 0x95c0508aca822b))) (q (q (w 0x541478115108e 0xfe01f80818102 0xc6418f85330fd9 0x21fc166876b0562) (w 0x204006882d0652 0x255c0e9403f807e 0x341ad805b07ce 0xa3c03886ed00ea)) (q (w 0x210400a882d01ce 0x2b2c02dc015007e 0x212c16582088103 0xd6c16640a1909a) (w 0xa1c02d851d0142 0x1d843ca874f00ea 0x204038821d0dda 0xfc416800d051e))))) (q (q (q (q (w 0x96202dc01501ce 0x39c01f882d001a 0x36194805b0c66 0x16e4006403f9926) (w 0xcdc0ab88aa80b7 0x4c43554075905e 0x19441478075040a 0x1b6c15d82a70a8e)) (q (w 0x257c1038203009a 0x16dc0888329007e 0x5415d81c5001a 0x1d619480710dda) (w 0x1edc3dd829f0cd5 0x4c404380790f82 0x20601f80e7051e 0x15c42981b3181d))) (q (q (w 0x145c02d808110c6 0x1b6c4af80e7051e 0xc6410e874f009a 0x151c03a89eb0636) (w 0xca415d82a7007e 0x23ba03ac00d0b6e 0x55c10a81cb028a 0x1b6c153897500b6)) (q (w 0x1d401f895f009a 0x16dc19482bb002a 0x4ea02dc883001a 0x25426c8c0f048a) (w 0x80c25d40758566 0xdbc06440818346 0x6a40ab80388143 0x1cfc42288430dba)))) (q (q (q (w 0xe6109821d0e9e 0x1b6c10281f10179 0x20b401f8039009a 0x32600a80e70ca2) (w 0x3a434083670075 0xdc43180ab056a 0x1ec0fc87d90342 0x1a6436d86cb02ae)) (q (w 0xae41588247009a 0x13640978974806f 0xae401b88870fae 0x5412380390192) (w 0x16c416865101ce 0x17742544039807e 0x8b4140827f090a 0xa3c28b8039064e))) (q (q (w 0x16dc02d800d01ce 0xcb41454039801a 0x1c437681e1017a 0x34e201dc2130e7e) (w 0x20401d82b3056e 0x1be4417883902ae 0x172c00a8831104e 0x1cfc02686cb001a)) (q (w 0xee07380390426 0xde4438037029d 0x276411482170f65 0x1bb400a88270076) (w 0xee01f803900e2 0x3b444b8037050d 0xa3c00a803b1082 0x1b6c36580710dda))))))))) (q (q (q (q (q (q (q (q (w 0xfc0738039009a 0xcb41038250806f 0x78405e81e70396 0x13436d80710dda) (w 0x291c0d081e68077 0x217c03180650276 0x21c43185b9056a 0x1b6c01b8517051e)) (q (w 0x81c0408157001a 0x1b2c41688970f12 0xe44478329009a 0x1f24136803f01ce) (w 0x372c44787890416 0xe402686cb112e 0xca401f882d01ce 0x21f403a8852806f))) (q (q (w 0xfc190800d0b72 0x1c4376803707ce 0x16dc194882d01ce 0x74177400d801a) (w 0xe648a8184806f 0x1b3406f808d06bd 0x3440d403f818a 0x98c21281d680b7)) (q (w 0x8341398aa70352 0x220c43d891910fa 0x54420882d10fe 0x1d1c109873f0b7e) (w 0x224401c888680c7 0xe603887611062 0x19616686150ae1 0x37c071823b0999)))) (q (q (q (w 0x1ee06286cd00eb 0x225203ac0750259 0x319409e40398072 0x1ec040c87f10f6) (w 0xe441680750162 0x16c3a385bf0652 0x14d417a40759106 0x1fcc1ac8165025e)) (q (w 0xc7c03282af0556 0x6a4266848b0476 0x5402686cb105a 0x30401c8517001a) (w 0x1d4060812d01c6 0x16fc3a380630652 0x57201cc5b900b6 0x1dac16686cb0636))) (q (q (w 0xe2031c20d009a 0x6a403140398b86 0x5443e884110fe 0x10145d44063801a) (w 0x1a402f828c80eb 0x13b403a801d05de 0x9d404c405f804e 0x30644e9861680d3)) (q (w 0x97c1a3817880f7 0x21e01381070012 0x1d604380750b61 0x5441e685651031) (w 0x19fc13282950fc2 0xddc219881f041a 0x5440a88210e62 0x2372043c747001a))))) (q (q (q (q (w 0xe40438027020e 0x16401f88628133 0x2bdc2b8860905f2 0x1dac1588cf3029a) (w 0x21c0db8027059a 0xe43a3804d0d96 0x434035403f8132 0xfdc0b182b106ca)) (q (w 0x21414a817d02fe 0x21cc6ce88910116 0xca404c803f1112 0x84c10e873f0e9e) (w 0x21c3a38633009a 0x194401c882d0b7e 0xd601a8746807f 0x4c412403f807e))) (q (q (w 0x20544098821122a 0xe43a3800d002a 0x4e2df8517007e 0x17c25c80f50281) (w 0x31400482ef025a 0x1d1c00a8075076a 0x4c01a8039004e 0x170c01f85bf0a2e)) (q (w 0xd6031882c8027 0x1ef201cc08d1399 0x16e4009403f81a2 0x17e2a981ea8027) (w 0x107c0b68b2b0a91 0x54c0098047018a 0xb7a023c00d1036 0x4d462387d50592)))) (q (q (q (w 0x220c2f488b10f7a 0x544208acb00c7 0x1c43c2876110a6 0x4c43f804710c6) (w 0x106c1a4864c80d7 0x174c1124075802a 0x248403a8885161a 0x8cc43684a7088a)) (q (w 0xe3404e81ab050a 0x14940a6853d083e 0x21ec1c58919044e 0x214c00a8841105a) (w 0x1c7403886ed0026 0x206c109873f0082 0x1bc565887d001a 0x11c431806b02a6))) (q (q (w 0x11e006881b10fe 0x1dac18f8061007d 0x4c3568852807f 0x1dac18f87ed00d7) (w 0x11c416884110fe 0x145c1634047802a 0xe4a03ac06f036e 0x317c0e4806f03ea)) (q (w 0x36a043c17b1b7a 0x9f41b082db147e 0x3bc6a780da8117 0x22c05882a1011b) (w 0x145c0d6809100f6 0x1bc13e81b701a6 0x1fb41a987d48117 0x17a43de8131026a)))))) (q (q (q (q (q (w 0x87c026897f0dea 0x54420882d1106 0x21f2048c01310a6 0x22c442815f00de) (w 0x18cc00a8841105a 0x3440d80470122 0x4c40e0408b90fe 0x3f437283f30fda)) (q (w 0x1d4442806f10fa 0x1d643f807910da 0x22c03a80c5010d 0x54420882d0122) (w 0x3440d801310fe 0xfc4164047808e 0x21fc023801310a6 0x2b2c01fc0151082))) (q (q (w 0xfc28e8034808f 0xd601f85bd008e 0x107a01fc09d0465 0xeec1828549003e) (w 0xab2023c013018a 0xb7425c8023016a 0x1d664980348047 0x1f52043c60b0135)) (q (w 0x432045c8850226 0x16d401a40918586 0x714048867e8133 0x20b432885650fda) (w 0x1bea048c0151082 0x17c40b48c1108de 0x182c586832106da 0xf440488885064a)))) (q (q (q (w 0x30bc0d48577079a 0x220c43d891910fa 0x54416884110a6 0x1c43ca87850dda) (w 0x262c10f8769119a 0x1d404c80130426 0x24646c1887c8123 0x20b4429886d0b6a)) (q (w 0x4c10f8769006a 0xd42db80750122 0x10438e80888123 0x1ae03580748113) (w 0x214a04dc17d0fe1 0xa0c1d740b58026 0xd45648649074e 0x138c1bc826e8193))) (q (q (w 0x34e08d848681a3 0x8ec26186f90bed 0x9ac15382b10556 0x13545b280d316be) (w 0x289c07184a3088a 0xd7c20f86cd003e 0xd400a80c50776 0x84c4c5805b00d6)) (q (w 0x34e00980750122 0xf3405e81ed04c5 0x248467980d10562 0x53429e838d16de) (w 0x20c41c581290a4a 0x87c466882f0df2 0x2c46d440d190c6 0x37e1568cf30ade))))) (q (q (q (q (w 0x1bb42ae809b0fdd 0x26e10f876900e2 0x53443d89191af5 0x26c15880df01cf) (w 0x172c32880b501a2 0xca410f88cd0c66 0x34643180350132 0xab404e828510f5)) (q (w 0xe2c09240df8562 0x39c06f40e98fde 0xac406484a710a6 0x218c068826b054e) (w 0x87c466801501a6 0x16c04c83290026 0x346048806b00ea 0xab4253809d0111))) (q (q (w 0x20b2069c0130192 0xd42e582b10136 0xa8c261409b8c66 0x27418f82ab0476) (w 0x534416808901d2 0x1a6406480d3094e 0x9aa064c013009a 0xac404d82a70ca2)) (q (w 0x11c43180b50192 0x5404c832901a2 0x16c048807500d6 0xe5a023c0350b6e) (w 0x218c020871d1396 0x106c125844518ca 0x3e4097804709e6 0x220c045882c8123)))) (q (q (q (w 0x4bc03886ed0652 0xd3433f408b8122 0x1fb443e831f0352 0x324c2da8329105a) (w 0x1340458035001a 0x4d43ea408b808e 0x130c5e487d48123 0x47418f83530562)) (q (w 0x20b403587ed038a 0x1c437683291106 0x22e045805b002a 0x9ac0f98dcb0601) (w 0x7246de4099802a 0x15ea04dc0c502f6 0x14ec27980db05b6 0x3261a7887c816b))) (q (q (w 0x4bc41680b5110a 0x324c19485b5001a 0xd42db83df0136 0x4c023808b00b6) (w 0x13bc1a48596816b 0xf7c04d8015023e 0x1c437680130b6e 0x22c01a804700b6)) (q (w 0x372c087409b816a 0xd402385b5001a 0x25410180c90652 0x2d4416809b04d6) (w 0x16d40068015009a 0xd40238c930652 0x1ee03d84ec812b 0x1ad41ef83ef0b61))))))) (q (q (q (q (q (q (w 0x4c00a80a104fa 0x22c02385b501f6 0x262009c05b006a 0x1a6441680130192) (w 0x340358075009a 0xca401a80470b6a 0x4e17b800d812a 0x5643d80fd0109)) (q (w 0xc5c1be859d1405 0x21f201ac00d182a 0x94c0064015802a 0x16e0c9800c808f) (w 0x32035c33f0019 0x6fc00640758376 0x22e084800c810b 0x3204ac1050019))) (q (q (w 0x3dc0064099860e 0x2d6080800c8137 0x32064c30f0019 0xc5400640d18626) (w 0x37e188800c81a7 0x32073c3450019 0x97400640e9862e 0x46008800c81db)) (q (w 0x32077c1bd0019 0x98400640f5867a 0x3e60dc800c81ef 0x3207dc3430019) (w 0x24ec0064101928e 0x4261c8800c820b 0x32086c39f0019 0x2dcc006410f86a2)))) (q (q (q (w 0x44e213800c8223 0x3208acabf0019 0xe04006411b8852 0x47e364800c823b) (w 0x3207fc0ff0019 0x2f3400641259852 0x4ee238800c8253 0x3209ec4810019)) (q (w 0x13140064143896e 0x53e1d4800c828b 0x320a8c3ad0019 0xb1400641538766) (w 0x5764a5800c82ab 0x320afcd410019 0xee40064163876e 0x5b65c0800c82d3))) (q (q (w 0x320bbc5af0019 0x2c0400641798a96 0x5fe494800c82fb 0x320c1c3bd0019) (w 0x22b400641038206 0x64e1df800c830b 0x32085c10b0019 0x17ac00641998a9a)) (q (w 0x696468800c8343 0x32052c0a50019 0x76c00641a98eea 0x63e0c7800c8357) (w 0x32027c04f0019 0xcec00641ad87c6 0x6e61d2800c8367 0x320ddc5f90019))))) (q (q (q (q (w 0x29dc00641bd9172 0x706144800c837f 0x320e2c2c10019 0x24f4006417382e6) (w 0x1de03b800c8393 0x3200bc0170019 0x27bc00640318062 0x7462cc800c839b)) (q (w 0x320e9c8bd0019 0x24fc006419b8336 0x48e091800c83ab 0x320ebc9430019) (w 0x84006405380a6 0x6c60d8800c8043 0x3202ac0550019 0x6c00641db917e))) (q (q (w 0x786627800c8037 0x320f4cac70019 0xb8c006407f80fe 0x4e009803a801b) (w 0x39c2b284f301e1 0x39e07d807e8077 0x3c616d8161031d 0x24d40b0c2a71081)) (q (w 0x93444241eb86e6 0x207413b882483db 0x67c04280d483e3 0x20643098816810b) (w 0x2ea404741f3903a 0x6c0eb408f893e 0x3ec0a741d78022 0x1d1c0c0414f8296)))) (q (q (q (w 0x8403781b10116 0x15b4226816a8303 0x21b443e88530716 0x1c644c5881b10f6) (w 0x1bc43187470426 0x1f520c0c0210302 0xc6409080531522 0x218c10981eb0e32)) (q (w 0x206c0c0806f0042 0x214c1c581819106 0x84431874710f6 0x48404841f58116) (w 0x104005871d0f7a 0x214c42089350716 0x21ec436888310fa 0x8443180551036))) (q (q (w 0x2e037874703ea 0xe2c126809b0301 0xdcc42981eb110a 0x1bc3a3800b10f6) (w 0x18a005c02110c6 0x8443187610f0a 0x214c038802d1082 0x2c3a38c9310fe)) (q (w 0x149431a82388017 0x1434466844d0446 0x145c43e821f00ee 0x218c43d838b10da) (w 0xee01d80fe80ab 0x904501844502d5 0xd448c81b1033e 0xe2c43e881b0116)))))) (q (q (q (q (q (w 0x1c7443d886310a6 0x2b201ac0210082 0x3ec22284d1094e 0x2212031c11b09da) (w 0x21fc18c80630052 0x1c7401a8c9300a6 0x218c00586330082 0x145c429887b0116)) (q (w 0x1bc1b9884110fa 0xfa01ac0210e8e 0xc50181d5088a 0x1bc429838b006a) (w 0x218c045887b0e8e 0x145c03d40358042 0x28c012403f80de 0x2ac05380a90762))) (q (q (w 0x8cc01e82210e56 0x88c43e80411232 0x21b440d806f089a 0x9643d88530716) (w 0x9f401f80f70711 0x218c01a8747004a 0xf600586330042 0x21f418c80291081)) (q (w 0x21fc03780d106e6 0x218c0128c93010a 0x1d1c00586330042 0x9601a803d110a) (w 0x26c4c0806f0579 0x1d1c01e802501c6 0x2b640ea4025806a 0x76a01ac0ef0053)))) (q (q (q (w 0xd40e9804f02ba 0x39c06840358356 0x324c0db814f03ae 0xf6005802501e2) (w 0x63c0eb81e10259 0xfe15382b10646 0x3440aa80110035 0x324c04b803f0632)) (q (w 0x1d1c10f8769005a 0x1bc010851700ee 0xf4012800b006a 0xf619183948023) (w 0x2f418c820102a5 0x1bc3a380e5054e 0xac4071802d0042 0xfc19a8076807f))) (q (q (w 0x25405a803d03ae 0x9401a80210022 0x7c4410400b8016 0x7cc40f4011903e) (w 0xc640cf80d08043 0x1f94033884c804b 0xd6422883b107e 0x79a005cacb0015)) (q (w 0x366a01ec23f0566 0xfe0a481230506 0x89a029c15704c9 0x61c0ad406385e6) (w 0x3c0f7895f017a 0x84c39f8d951316 0x55c01e80630346 0x63a007c04d0db6))))) (q (q (q (q (w 0x142201ec2db02ce 0x1d408885a107d6 0x20444140678036 0x5b429c84a480df) (w 0x1a203ac0bf021e 0x1c4166876b0ec2 0x1ae03585de80d3 0x280c271804b01d1)) (q (w 0x5d40a384508103 0x2c16682b1031e 0x5d40a385ee810b 0x58a048c18f0746) (w 0x25e005810703b6 0x67c004819900c9 0x2c3b583190192 0x12c0be406583b6))) (q (q (w 0x7a449681bb0012 0x28e005808b0216 0x2c054ca5f0239 0xc643b588408157) (w 0x2ac003826701be 0x301c2de806b0016 0xe8408040ab90fe 0x2ac09580b5060a)) (q (w 0x2c431805f0146 0x2202fc5bd03c6 0x22c0e085ab03d2 0xe8418240a38016) (w 0x28c43180750012 0x2c01e810315b2 0x28c202fc05f0b7a 0x1d8c42040758342)))) (q (q (q (w 0x21fc02686f50faa 0x4d4056c81b0157 0x3ec5d640bf8016 0x5fc047801b0c86) (w 0x314366812903aa 0x17c05f8d6b10c6 0x99c08e40bf8016 0x6ea064c003000a)) (q (w 0x12e404740e59392 0x22c08080ad0186 0x218c024819f01ca 0x26c0a0408f8f5e) (w 0x23c43180b90d9a 0x17e00580bf00be 0x2a2047c1590011 0x324005808f000e))) (q (q (w 0x4d405540a98016 0x2a4071808b0e12 0x10439584890016 0xc6414e88228153) (w 0x27e2055c26701be 0x4b2054c00b0152 0x2c08e80ad809e 0xac4470887e8173)) (q (w 0x38c05a829b1be2 0x16f400580a30172 0x1bd4054803d0206 0x17c2de806b009a) (w 0x2a602b85708147 0x6ec0cf887f1082 0x2e602686cb0016 0x12cc05fc3190359)))))))) (q (q (q (q (q (q (w 0x1bd405c887f1082 0x2a205cc00b009a 0x5da054c04d0d96 0xac4054819f1b52) (w 0x210425982cd0632 0x13437a813510fe 0x28c02f84890016 0x5e202fc00b13f2)) (q (w 0x19443f40a9815a 0x1b9c02686cb1082 0x28c02f8d6b0152 0x19c08040658016) (w 0x2102033c0950116 0x19c03240a9853a 0x2c051805f1ad6 0x1960d08a2c80bf))) (q (q (w 0x1554017823100e5 0x125c22a8407071e 0x35408a84e111d6 0x67c02580f90086) (w 0x4b409a80070376 0x4c402f800b145a 0xbe4318075180e 0x2c033ca5f02c5)) (q (w 0x12240ac85bd00eb 0x5240e340a3805e 0x58c0dd8267015b 0x28c072c0050193) (w 0xbc24485bd02b2 0x2cc0ef402f8016 0x28e017800b025a 0x67c025826f01a9)))) (q (q (q (w 0x17c03a80070376 0x2aa051c5bd0146 0xc00281bb015a 0x2c01785bd0146) (w 0x210405f876a805f 0xbe01780b88147 0x1daa055c50710f9 0x26c420887f03da)) (q (w 0x17c005802f015b 0x21042b8887e805f 0x57c0cf8d3b029a 0x4b402780e901be) (w 0x3e409240b98262 0x6bc18c80d101be 0x1bd405c87af1082 0xf4004804d0d96))) (q (q (w 0xf6005802f00be 0xaac158835d1081 0xe601c80bb01e6 0x1bd401c86e70079) (w 0xbc02f800b009a 0x2104042856a8073 0xe402686cb0172 0x1b9c005805f005e)) (q (w 0x2c02f80ad005e 0x2214034887c805f 0xf62e1802e8073 0x210c40a86dd139d) (w 0x21fc146876b070e 0xf1c05983830282 0xbc083812d0016 0x17e01e82130e7e))))) (q (q (q (q (w 0xc6402f808f0151 0x12c13381bd01be 0x16fc00481bb00d6 0x1f2a02fc02f0016) (w 0xae43ef87db099e 0x1ebc17f406986ba 0x2cc00880690262 0x6ec09681a1033e)) (q (w 0x13437a800b0012 0x21602f803d1082 0x143440d8a450065 0x36409787e312ee) (w 0x2409681a11166 0x23c14e82d70562 0x2c02f80851082 0x28c0054033807a))) (q (q (w 0x99a019c03310fe 0x17e2df816300d6 0x24a008c5bf0021 0x4c43d782d700a6) (w 0x67c420801100d2 0x17c02686f50376 0xc002812d015e 0xbc005803d0066)) (q (w 0xce06185868023 0x19ac1e1801912e5 0x5dc31381dd11b6 0xc641588da70326) (w 0x4d443f876b059a 0x22c01980950016 0x2d42df806b04ce 0x164148881a8033)))) (q (q (q (w 0x24040cf860904ca 0xb5c18c819302ee 0x210400c87af053a 0x16fc03585c304ce) (w 0x4040198863016a 0xbc008808b0016 0x21e419887ea8033 0x21fc42081890ed6)) (q (w 0xcc43180191302 0x22c04d80e3005e 0x4600580110202 0x34a00cc5bf012d) (w 0x5341528571033e 0xc64158818f025a 0x1b2c005876b059a 0x44420887f009a))) (q (q (w 0xbc00880270202 0x21043b3881a8023 0x2c013c87f1106 0xf63ce802f8022) (w 0x220c164806100f9 0x4400582cd10a6 0x175201ec87f007a 0x16604e80b118ca)) (q (w 0x10438e86cd025a 0xbc01e80190022 0x5a008c02f0dce 0x2d4004803d018e) (w 0xbc00880950116 0x8bc2f284ca8023 0x13c409f401780e6 0x5a00cc5b70076)))))) (q (q (q (q (q (w 0xd0400c8141179e 0x4b424b84550166 0x10c13784e302fa 0x440dd80090096) (w 0x660cf81ba802f 0x206c3ea80570615 0xbe420804d0db6 0x16dc2a4809d0166)) (q (w 0xee00b80110016 0x1edc3df85070f81 0x6401080490416 0x6840ac85b71046) (w 0x218c10e874f0012 0x4400580170076 0x206c055887a802f 0x218c2da85b710a6))) (q (q (w 0x4400580171392 0x660d08008802f 0x932010c5b70021 0x8a400787bd0262) (w 0x21ec48c887d13b2 0x8444188411036 0x5c02686f50016 0x16d400840178032)) (q (w 0x5c00380750033 0x2c00c80c8800f 0x1600380050006 0xb2444140078d9a) (w 0x13c3ce87d5054e 0x1b409681d30162 0x66c18c80fb0d9a 0x1b9c005810b0012)))) (q (q (q (w 0x1f5200bc019000a 0x21044418885010e 0xc640e980b1009e 0x9bc0cd804b025a) (w 0x1b9c08586cd0b56 0x64002800b002e 0xee0628548802f 0x67c433806310c9)) (q (w 0x53404e81e10112 0xb6c253818f025a 0x16dc08186511592 0x214c02a8882807b) (w 0x60c004803b007a 0xee37385b70016 0x2b640a580f901d1 0xb4416d812d009e))) (q (q (w 0xec00585b70122 0x440028019002e 0x10438e80588077 0x5c003803b025a) (w 0x1600286e7000a 0x1600285b90021 0x2c0838c5702c5 0x21ec286800e800f)) (q (w 0x206c420865110fa 0x38c045809b016e 0x5e1b18862801f 0x2c00c8021001d) (w 0x2b7c067400f800a 0x3aa01dc01b0b4e 0x8dc24e8669136e 0xabc023809902fe))))) (w 0x240458305003e 0xf606280b5012a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962256289203565623779375),(2,12886163571),(3,8634062628624253771910),(5,46),(6,103366442541170),(7,113262584053875),(8,16107700339),(9,309519466605533047057358880806),(10,9298240005718479364138),(11,104580717454794300018548762),(12,15772156019),(13,136901479989383),(14,14161666199),(16,15503720563),(17,616566985831221806749401137199),(18,10335264811),(19,1117024661869609007),(20,14698340490),(21,36574212297355938035589142),(22,1581239),(23,8486367065100607938582),(24,16980295873),(25,981902930159394931),(26,623992510003987377580067520538),(27,5132066196407472388682942389018738),(28,623992506388006654883519660079),(29,5132066196708596912824892989505671),(30,9335169512214403178611),(31,9335133493863415980079),(32,428),(34,139104395567159),(38,432),(40,64984227425315542352191535),(41,463901001410535466),(43,126456051392551),(45,12148170866),(50,8670938088629267906675),(51,1053926984462155823),(53,1139547611030438069),(55,74962256289207961657024559),(56,413),(59,1017933376915955826),(60,995415378846400626),(61,76473745587107379572523122),(63,1139511322582794408),(64,8634062630277011095706),(65,8486321959278500765718),(69,1794203),(70,5132066197616545773225917474340978),(74,1269899),(76,12685041819),(77,1286299),(80,9335174030109829611634),(82,12281856078),(86,1135039060378869807),(90,1269907),(94,4362534960),(101,35738154885145),(102,70730241089747271422132338),(105,103366039781530),(107,623992510040907897224212086940),(109,9335174018562608398450),(112,563012083009683516),(114,70728875755928854975111215),(118,12282388594),(122,16980123837),(123,12013690994),(125,16980091053),(126,138554573144173),(128,1269894),(129,139100503212171),(130,106115221569709),(131,14698537099),(132,1058446528081911922),(134,100616455241842),(137,1139547610090496114),(139,614090802635648843658031538223),(140,292764214899187734),(143,14698381482),(157,134155586691186),(158,101167352037490),(161,136903292002418),(162,1058449278807416946),(168,1099006961804787759),(175,9298023803246062305434),(176,12885393464),(177,1053940179675463727),(180,8633769856713981050927),(184,9187537010630480781426),(185,8486331036853211119663),(188,15772041355),(189,120410953375858),(190,14765744330),(191,968375087236604039),(194,16979935389),(196,517964540790104090),(198,109962371203209),(201,1053945678844493871),(202,626465971271593633750669525106),(206,175926222979120),(210,15772123275),(211,7261870225915882372859095769604143),(212,16980091048),(214,12617728147),(217,100615649935474),(218,9335174024612539990130),(220,846777345394131058),(223,14698381490),(225,76473745632143375913828466),(226,109413688991858),(228,139101174382746),(229,1396146674501730326),(230,14429905035),(231,118209782366265),(232,1139539910623338610),(233,14698299562),(234,1794198),(242,1139547609687761010),(243,1396146674501828646),(252,1396146124410372118),(255,1441220604597829661),(263,1925313),(265,420),(272,481935743771099215),(286,963876435344416907),(289,824258247879999602),(293,990912328974418034),(294,105563586273341),(295,36574175471421784959795225),(298,626472923554408671703195983919),(301,131955220938833),(307,819754100241612915),(312,563013732679901276),(316,76473745551076932749303922),(318,139104933027954),(329,76473745627646373356224626),(334,1080943079768686639),(339,4362567736),(340,4169450593402942357552),(350,1053962173397303322),(358,62126769504303),(359,9150449851753615007760),(361,9335174026812032729202),(362,2398346971951317467174),(368,12415672380),(371,120410819158130),(373,1121530463137374361),(376,1396198901304148006),(381,9298086840439994327101),(386,8043748798918967836787),(403,1139547610090455154),(412,9335174024612539981938),(430,96723363809133160428929071),(436,1657386792527921200),(445,986406529451376754),(461,9335151499467107565724),(462,1139547610761887858),(469,1116998272919207993),(477,8486470661088258187311),(480,1080969475833339951),(482,131951059410991),(495,1974499),(502,1139547609419292786),(506,1121520566459342962),(511,1032495794575179479080858001434),(557,9298276030114432434290),(563,1099002568590942322),(578,1139547610761625714),(596,1139547610493157490),(606,136903761952921),(630,1139547610090717298),(642,12765628834750780792858),(650,9335174026812368273522),(655,1139547609419415666),(663,37783101309053562094321711),(672,8338910223695174844530),(696,11142342363015744405542),(729,1139547610493419634),(779,1139547609688113266),(872,121510397894811),(877,3547447),(890,3547457),(917,3514715),(927,3449191),(949,62126769537071),(983,1080969473349263407),(1117,3383599),(1130,856730678146176996341057290266),(1136,1441214007528063023),(1159,3449143),(1202,103911432658991),(1211,9298212941231439749181),(1216,138553096110173),(1235,32340684347767820887670790),(1253,1261591),(1276,13825605679),(1285,83568722632727),(1287,136355885326525),(1290,14020088508102268911676),(1308,119311374590104),(1324,139104060383445),(1326,9039899997201130422428),(1331,120410617782426),(1352,10336018567),(1388,12282159242),(1410,9335151511563212128460),(1427,972895730301067417),(1471,515043509127709528072547041414),(1521,124258908258418),(1539,14429667463),(1564,972895730300936330),(1568,13826007087),(1586,136353804386393),(1590,14429642890),(1640,136901614297260),(1682,15906685155),(1693,103916131229862),(1711,9298239962829606625341),(1717,1080992568866095151),(1724,8634098644228005576842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568235 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8c01d822b0281 0x44005803d0036 0x2641cc817f0136 0x22c182801f055e) (w 0x31405a80950012 0x14140ff87ea8037 0x1bd417d897711aa 0x10402682a70e56)) (q (w 0xac400d8981006a 0x254071800902fe 0x1404580b50136 0x3e0108019001e) (w 0x3c020872b002d 0x1404580e30032 0x192002c0110b72 0x3104002400f805a))) (q (q (w 0x99c0e440118016 0x2a00bc02d007e 0x27e400540199882 0x26040c4886c8037) (w 0x301c0078004803f 0x1e00381d4801f 0x3d40d685b9002d 0x5e002800b0022)) (q (w 0x2852003cc07000d 0x221400a887f004a 0x21f44c080710f2a 0x3c2e18017000e) (w 0x3e00280110266 0x3e00785b90021 0x40200ac5bf0021 0x44007808b0066)))) (q (q (q (w 0xb411e812c801f 0x5400580670023 0x440728005001e 0x14016800b002a) (w 0x26c00f4015801e 0x218c00a80e30116 0x16002800f0062 0x45c05e8061059d)) (q (w 0x1b44069400f8f5e 0x199c02d81430afe 0xfb430b81a905da 0x56169827d0a3e) (w 0xce200bc27d0119 0xcbc009401f800a 0x8ec17840138196 0x334456c81728043))) (q (q (w 0x5e400581d10b7a 0x692011c00501da 0x4b2012cc6d12ca 0x21040058025015a) (w 0x142de829310fe 0x138c0b881d2804b 0xe740c284fb0116 0x34942c28a3914b2)) (q (w 0x145416980150b06 0x272c017800a802b 0x9400a85bd015a 0x200ac00b000a) (w 0x5400588410b7a 0x65c0c880728003 0xaa42aa825b0952 0xc640a584110812))))) (q (q (q (q (w 0x162433481e5160a 0x1ac00f81c300f2 0x1443f820d04fa 0x22c12540158016) (w 0x93429784e51302 0x221403087bd0262 0x1443f800b10fa 0x214c4208001002a)) (q (w 0x35c093811e802b 0x92c0668a670096 0x7e045817b06f6 0x400580151ad5) (w 0x96166887e802b 0x2c03580170562 0x400a80051082 0x5e1068038802b))) (q (q (w 0x21fc00b851d1ad5 0x2c4208633002a 0xb3400540018002 0x21fc00083ab1082) (w 0x221415c80128003 0x2c3ea881b00ae 0x16dc0508013800a 0x29c08c4015800a)) (q (w 0x218c3ea881b00ae 0x210400585b7002a 0x16d400040158002 0x8ec02b81e6805f) (w 0xa9c36d83190326 0x2c2db8045009a 0xc42db80128063 0x541d5802f1036)))) (q (q (q (w 0x2a000c8410002 0xb8409e4015804a 0x140818167005f 0x51c1e08b7e8063) (w 0x14041ab837f080e 0x297409d85170062 0x5f417381270282 0x12c02183190102)) (q (w 0x6fc001810903b2 0x2c045802903a6 0x1400080ed1082 0x22ec0cf85708007) (w 0x5340b286ed00fe 0x21fc004810d11c2 0x2c06281cf0776 0x140e880ed02f2))) (q (q (w 0x8c2de806f0b7a 0x8e00088410016 0x2d46bc818b0329 0x3140b1810d0556) (w 0x4076800b039a 0x59c0d44031800a 0x94158813d001a 0x8c01880770a2e)) (q (w 0x1400088410016 0x9341ff400d8006 0x8e37787ed10da 0x38c04d82b1033a) (w 0x21fc0d982ab041a 0x2214076800b018a 0x8c1ae4025800a 0xaac071809b0562)))))) (q (q (q (q (q (w 0x2214076800b0366 0x4001800d000a 0x14dc01740239082 0x2b6418c81790a2e) (w 0x1dc01180c10372 0x3b4420800d004a 0xe00180050002 0x6fc0258a0f09c1)) (q (w 0x44c045802903a6 0xc428b813b00ee 0x407685b50b6e 0x190c61c400d800a) (w 0x35e40e2813b08b6 0x43415580b50012 0x2c0e680c502c6 0xb52011c00501da))) (q (q (w 0x634039814d0402 0x57c1bf84071a76 0x5f409385010282 0x12c021831905ce) (w 0x74c0df8081033e 0x14076808b0052 0xc00685b50016 0x1da012c8410002)) (q (w 0x16d4011802507be 0x140008003001a 0x212c0ab824e8003 0x1f3c40a88471086) (w 0x362e180008007 0x952011c5bf0001 0x75403d887f07ea 0x9f42768151003a)))) (q (q (q (w 0x142dc85170016 0x10540528012803b 0x34420801d000a 0x218a009c0230002) (w 0xeac001884700a2 0x420a80a5102a 0x210c009884b000a 0x42dc800b001a)) (q (w 0x4c1d580148007 0x140008415014a 0x600085b90006 0x8ec15881050325) (w 0xe00581f90396 0x69a006c20f0001 0x4e3ea8883057e 0x5600085c30031))) (q (q (w 0x3d413e84670735 0x1c00f401d87ea 0x20a003c0050116 0x2f8c00fc09d0476) (w 0x8840718445025a 0xb4429886d057a 0x1c4c0800b10fa 0x5428b801d07ea)) (q (w 0x140008133001a 0x150c04f89a68047 0x14c1b4800300ba 0x1d8418c827b121e) (w 0x9c410983c50f7a 0x3f409c807101c2 0x1f54442805710f6 0x260401185b910fe))))) (q (q (q (q (w 0xb41fa801d000e 0x14005887d0266 0x3400a85170002 0x1e00c80008007) (w 0x41c0b1801f0259 0x3400a802d0116 0x6600080070016 0x58c02b80210259)) (q (w 0x46016800b0022 0x8ec02b8a0b03f1 0x6400880b50a82 0xc4318213121e) (w 0xb400280150a2e 0xe0058001001a 0x16e443f801310f5 0x1cfc4878015000e))) (q (q (w 0x1e00580030426 0x1f5405382bf0055 0x319443180051106 0xb440d8003000e) (w 0x13bc06d40018002 0x6d413e84bd05d6 0xe000800500d6 0x1ec25c803704f1)) (q (w 0x1419384ed01ee 0xcc444240078002 0x12f42d9400d8ed6 0x1ec242852d081a) (w 0x52c13c81e501f6 0x1ac17581510b86 0x4005800304fa 0x5c0054003800a)))) (q (q (q (w 0x4bc6af829c8023 0x4e0058001026a 0x560838a9102d1 0x147442080110025) (w 0xe2de80030c66 0x40058135001d 0x4609a8000801f 0xc42085c3001d)) (q (w 0x2c04580148007 0xa007c001000a 0x4d44fc40038b6e 0x4e000800b0b7e) (w 0x145c6b5800f000d 0xe001800b0026 0x2003c0110035 0xc013400f825e))) (q (q (w 0x343f640038016 0xa740078d5f0016 0x2c00880031082 0xc2dc80068007) (w 0x51418c81608007 0x37459380770a2e 0x240a581c502de 0x22c05a82b105b2)) (w 0x6cc1558243012a 0xc07680b1021a 0x2001c001000a 0x3026e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h7 h48 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4022,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1182,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),(R (R Z4138 u48 48) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R u98 Z2158 98),Z3317⟩,⟨(R u79 Z656 79),(R Z1471 u61 61),(R Z2381 u112 112),Z3641⟩,⟨(R u18 Z974 18),(R u98 Z1736 98),Z2736,Z3849⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4046,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1213,(R u119 Z1987 119),Z2995⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,Z1370,(R Z2220 u123 123),Z3434⟩,⟨(R u80 Z700 80),Z1504,Z2598,Z3725⟩,⟨Z1025,Z1792,Z2788,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4070 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1242,(R Z2062 u112 112),Z3112⟩,⟨(R u79 Z555 79),Z1406,(R Z2275 u112 112),Z3524⟩,⟨(R (R u80 Z829 80) u112 112),Z1534,Z2653,Z3789⟩,⟨Z1069,(R u98 Z1837 98),(R u127 (R u119 Z2847 119) 127),Z3913⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4114,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1280,Z2109,Z3222⟩,⟨Z615,Z1433,(R (R Z2326 u111 111) u125 125),Z3593⟩,⟨Z948,(R u63 Z1568 63),(R Z2696 u114 114),Z3826⟩,⟨(R u82 Z1115 82),Z1887,(R u119 Z2889 119),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4028,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1189,(R u98 Z1943 98),Z2965⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2170,Z3324⟩,⟨(R u79 Z660 79),Z1481,(R (R Z2404 u15 15) u48 48),Z3680⟩,⟨(R u82 Z997 82),Z1752,Z2753,Z3860⟩⟩,⟨⟨⟨Z173,Z4053,Z173,Z173⟩,Z1223,Z2017,Z3004⟩,⟨Z528,(R (R Z1389 u95 95) u123 123),Z2233,Z3446⟩,⟨Z722,Z1509,(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨Z1038,(R Z1796 u97 97),Z2795,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4076,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,Z2070,(R (R Z3120 u123 123) u128 128)⟩,⟨Z562,Z1413,(R Z2297 u61 61),Z3540⟩,⟨(R u82 Z910 82),Z1541,Z2664,Z3799⟩,⟨(R Z1074 u81 81),(R u98 Z1841 98),(R u119 Z2855 119),Z3917⟩⟩,⟨⟨⟨Z353,Z4120,Z353,Z353⟩,(R Z1286 u81 81),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨Z627,Z1439,Z2348,Z3602⟩,⟨Z953,Z1628,Z2706,Z3830⟩,⟨Z1126,(R Z1899 u97 97),Z2912,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1197,(R u98 Z1950 98),Z2972⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1343,(R Z2195 u59 59),Z3331⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u82 Z1007 82),(R Z1768 u33 33),Z2761,Z3866⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4060,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1230,Z2041,(R Z3017 u114 114)⟩,⟨(R u79 Z544 79),Z1394,Z2252,Z3488⟩,⟨(R u80 (R u79 Z805 79) 80),Z1516,(R u119 Z2626 119),Z3757⟩,⟨(R Z1046 u17 17),(R u34 Z1810 34),(R Z2804 u114 114),Z3901⟩⟩,⟨⟨⟨Z281,Z4104,Z281,Z281⟩,(R Z1260 u17 17),Z2083,Z3177⟩,⟨(R Z588 u16 16),Z1424,(R Z2302 u61 61),Z3572⟩,⟨Z924,Z1549,Z2678,Z3805⟩,⟨(R u18 Z1081 18),Z1855,Z2872,Z3928⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4128,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u18 Z1293 18),(R u34 Z2125 34),(R u63 Z3246 63)⟩,⟨(R Z640 u15 15),Z1444,Z2364,Z3616⟩,⟨(R Z964 u81 81),(R Z1632 u16 16),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R u7 Z1135 7),(R Z1904 u97 97),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,(R u7 Z1971 7),(R Z2990 u50 50)⟩,⟨⟨(R Z507 u66 66),Z4162,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1364 u59 59),Z2205,Z3339⟩,⟨(R Z694 u16 16),Z1500,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u82 Z1011 82),Z1781,(R Z2778 u50 50),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4064,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1234,Z2053,(R Z3093 u59 59)⟩,⟨Z548,Z1400,Z2259,Z3496⟩,⟨(R u80 (R u79 Z811 79) 80),Z1527,(R u119 Z2639 119),Z3774⟩,⟨Z1057,(R u98 Z1826 98),(R u127 (R u119 Z2840 119) 127),Z3907⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4110,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1268,Z2096,(R Z3200 u61 61)⟩,⟨(R u80 Z598 80),Z1428,Z2320,Z3578⟩,⟨Z936,(R u63 Z1557 63),Z2690,Z3810⟩,⟨(R u82 Z1107 82),Z1872,(R Z2883 u55 55),Z3935⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1303 18),(R u98 Z2148 98),(R u63 Z3268 63)⟩,⟨(R u79 Z648 79),Z1452,(R Z2376 u112 112),Z3632⟩,⟨(R Z969 u81 81),(R (R Z1654 u95 95) u128 128),(R u119 Z2727 119),Z3841⟩,⟨(R u119 Z1159 119),(R u34 Z1916 34),Z2947,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4023,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1184,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),(R (R Z4139 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R u98 Z2160 98),Z3318⟩,⟨(R u79 Z657 79),(R Z1473 u61 61),(R u63 Z2394 63),Z3644⟩,⟨(R u18 Z981 18),(R u98 Z1739 98),(R u119 Z2738 119),Z3854⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,Z1214,(R (R Z2006 u71 71) u111 111),Z2997⟩,⟨⟨Z520,Z4167,Z520,Z520⟩,Z1375,(R (R Z2221 u111 111) u123 123),Z3436⟩,⟨(R u80 Z701 80),Z1506,Z2610,Z3733⟩,⟨Z1027,(R Z1793 u97 97),Z2789,Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4073,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1245,(R Z2063 u112 112),Z3113⟩,⟨(R u79 Z556 79),Z1407,Z2276,Z3536⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1535,Z2654,Z3791⟩,⟨(R Z1070 u81 81),(R u98 Z1838 98),(R u127 (R u119 Z2849 119) 127),Z3914⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4115 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1282 u81 81),(R Z2111 u97 97),Z3223⟩,⟨Z618,Z1436,(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨Z949,(R u63 Z1571 63),(R Z2697 u114 114),Z3827⟩,⟨(R u82 Z1119 82),Z1892,(R u119 Z2891 119),Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z4029,Z88,Z88⟩,Z1190,(R u98 Z1944 98),Z2966⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),Z2185,Z3325⟩,⟨Z663,Z1490,Z2488,Z3682⟩,⟨(R u82 Z998 82),Z1763,Z2755,Z3861⟩⟩,⟨⟨⟨Z176,Z4055,Z176,Z176⟩,Z1224,Z2021,(R Z3013 u114 114)⟩,⟨Z532,(R (R Z1390 u95 95) u123 123),Z2239,Z3451⟩,⟨(R u80 (R u79 Z751 79) 80),Z1510,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨Z1039,Z1799,Z2799,Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4077,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,Z2074,(R Z3121 u123 123)⟩,⟨Z573,Z1414,(R Z2299 u61 61),Z3543⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1542,Z2665,Z3800⟩,⟨(R Z1075 u81 81),Z1850,Z2859,Z3918⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4123,(R u7 Z354 7),(R u7 Z354 7)⟩,(R Z1287 u81 81),(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨Z628,Z1440,Z2361,Z3613⟩,⟨Z960,(R Z1629 u16 16),Z2707,Z3831⟩,⟨Z1129,(R Z1900 u97 97),Z2921,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,Z1955,Z2977⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,Z1346,(R Z2196 u59 59),Z3333⟩,⟨Z677,(R (R Z1497 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3706⟩,⟨(R u82 Z1008 82),Z1777,Z2762,Z3868⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,Z1231,Z2043,Z3071⟩,⟨(R u79 Z545 79),Z1395,Z2253,Z3491⟩,⟨(R u80 (R u79 Z806 79) 80),Z1519,(R u119 Z2627 119),Z3763⟩,⟨(R Z1048 u17 17),(R u34 Z1811 34),(R Z2805 u114 114),Z3902⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4105 u48 48) u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1262,(R Z2086 u33 33),Z3195⟩,⟨(R Z590 u16 16),Z1425,Z2307,Z3574⟩,⟨Z926,Z1550,Z2681,Z3806⟩,⟨(R u18 Z1089 18),Z1866,Z2878,Z3929⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4129,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z645 79),Z1445,Z2365,Z3617⟩,⟨(R Z965 u81 81),(R u80 Z1644 80),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨Z1140,Z1905,(R (R Z2934 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z4041 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,(R u7 Z1973 7),(R Z2991 u50 50)⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1366 u59 59),Z2211,Z3341⟩,⟨(R Z697 u16 16),Z1501,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3721⟩,⟨(R u82 Z1012 82),Z1789,(R Z2779 u50 50),Z3877⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4067,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,Z2056,(R Z3094 u59 59)⟩,⟨(R u79 Z550 79),Z1401,Z2265,Z3498⟩,⟨(R u80 Z815 80),Z1528,(R Z2644 u123 123),Z3784⟩,⟨Z1058,(R u98 Z1827 98),(R u127 (R u119 Z2841 119) 127),Z3908⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4111,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1273,Z2102,(R Z3201 u61 61)⟩,⟨Z600,Z1429,(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨Z937,(R u63 Z1560 63),Z2691,Z3813⟩,⟨(R u82 Z1108 82),Z1880,(R Z2884 u55 55),Z3936⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z4135 u48 48) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨Z650,Z1455,(R Z2377 u112 112),Z3633⟩,⟨Z970,(R u34 Z1719 34),(R u119 Z2729 119),Z3842⟩,⟨(R u119 Z1162 119),(R u34 Z1917 34),Z2948,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1185,(R u98 Z1938 98),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z437 65),(R (R Z4140 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R u98 Z2161 98),Z3319⟩,⟨(R u79 Z658 79),Z1478,(R u63 Z2396 63),Z3652⟩,⟨(R u18 Z983 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2739 119),Z3858⟩⟩,⟨⟨⟨Z159,Z4049,Z159,Z159⟩,Z1217,Z2011,Z2998⟩,⟨Z521,Z1381,(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨(R u80 Z710 80),Z1507,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨Z1032,(R Z1794 u97 97),Z2793,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1247,Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z557 79),Z1410,Z2281,Z3538⟩,⟨(R u82 Z906 82),Z1536,Z2655,Z3792⟩,⟨(R Z1071 u81 81),(R u98 Z1839 98),(R u127 (R u119 Z2850 119) 127),Z3915⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4118,(R u7 Z319 7),(R u7 Z319 7)⟩,(R Z1283 u81 81),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨Z624,Z1437,Z2329,Z3595⟩,⟨Z951,Z1606,(R Z2699 u114 114),Z3828⟩,⟨(R u82 Z1120 82),Z1893,(R u119 Z2892 119),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R u98 Z1948 98),Z2968⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R Z2191 u59 59),Z3327⟩,⟨Z664,(R Z1494 u95 95),Z2499,Z3683⟩,⟨(R u82 Z999 82),Z1765,Z2756,Z3862⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4056 u48 48) u112 112),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1226,Z2027,(R Z3015 u114 114)⟩,⟨Z541,(R (R Z1392 u95 95) u123 123),Z2243,Z3452⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1513,(R u119 Z2621 119),Z3741⟩,⟨Z1043,(R u34 Z1801 34),(R Z2801 u114 114),Z3895⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4078,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1256 u17 17),Z2076,(R (R Z3122 u123 123) u128 128)⟩,⟨Z579,Z1421,(R Z2300 u61 61),Z3553⟩,⟨Z917,Z1546,(R Z2671 u50 50),Z3801⟩,⟨Z1076,Z1852,Z2870,Z3923⟩⟩,⟨⟨⟨(R u7 Z356 7),(R (R Z4124 u48 48) u112 112),(R u7 Z356 7),(R u7 Z356 7)⟩,Z1288,Z2117,(R u63 Z3235 63)⟩,⟨Z637,Z1441,Z2362,Z3614⟩,⟨Z961,(R Z1630 u16 16),Z2710,Z3832⟩,⟨Z1130,(R Z1901 u97 97),Z2922,(R (R Z3952 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1199,Z1958,Z2978⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,Z1355,Z2198,Z3335⟩,⟨Z681,(R Z1498 u125 125),Z2525,Z3716⟩,⟨(R u82 Z1009 82),Z1779,Z2767,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1232,Z2044,Z3085⟩,⟨Z546,Z1397,Z2257,Z3493⟩,⟨(R u80 (R u79 Z808 79) 80),Z1520,(R u119 Z2632 119),Z3765⟩,⟨Z1051,(R u34 Z1813 34),(R u127 (R u119 Z2834 119) 127),Z3903⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4108,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1264,Z2091,(R Z3198 u61 61)⟩,⟨(R Z591 u16 16),Z1426,Z2309,Z3575⟩,⟨Z934,Z1551,Z2682,Z3808⟩,⟨(R u18 Z1094 18),Z1867,(R Z2880 u55 55),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨⟨Z406,Z4130,Z406,Z406⟩,(R u18 Z1299 18),(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨(R u79 Z646 79),Z1446,Z2374,Z3619⟩,⟨(R Z966 u81 81),(R u80 Z1646 80),(R (R Z2724 u55 55) u61 61),Z3839⟩,⟨(R Z1151 u55 55),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,(R u7 Z1976 7),Z2992⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R Z1367 u59 59),(R (R Z2217 u111 111) u123 123),Z3382⟩,⟨(R u80 Z698 80),Z1502,Z2594,Z3722⟩,⟨Z1021,Z1790,Z2781,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,(R Z2059 u112 112),(R Z3096 u59 59)⟩,⟨(R u79 Z551 79),Z1402,Z2269,Z3517⟩,⟨(R u80 Z817 80),Z1530,Z2647,Z3786⟩,⟨Z1063,(R u98 Z1828 98),(R u127 (R u119 Z2843 119) 127),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4112,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1274,Z2103,Z3220⟩,⟨(R u80 Z610 80),Z1430,(R Z2324 u111 111),Z3589⟩,⟨(R Z940 u17 17),(R u63 Z1562 63),Z2693,Z3817⟩,⟨(R u82 Z1109 82),Z1882,(R u119 Z2886 119),Z3938⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z4136 u48 48) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1308 18),(R u98 Z2154 98),(R u63 Z3271 63)⟩,⟨Z652,(R Z1469 u61 61),(R Z2378 u112 112),Z3635⟩,⟨(R u18 Z971 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2730 119),Z3847⟩,⟨(R u119 Z1168 119),(R u34 Z1922 34),Z2958,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4025 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1187,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R u98 Z2163 98),Z3323⟩,⟨(R u79 Z659 79),Z1479,(R u63 Z2399 63),Z3658⟩,⟨(R u18 Z985 18),Z1746,(R Z2751 u125 125),Z3859⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,Z1222,Z2014,Z3003⟩,⟨Z522,(R Z1388 u95 95),Z2223,Z3439⟩,⟨(R u80 Z713 80),Z1508,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨Z1037,(R Z1795 u97 97),Z2794,Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4075,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,Z2067,(R (R Z3119 u123 123) u128 128)⟩,⟨Z558,Z1412,Z2294,Z3539⟩,⟨(R u82 Z907 82),Z1539,Z2656,Z3793⟩,⟨(R Z1072 u81 81),(R u98 Z1840 98),(R u127 (R u119 Z2852 119) 127),Z3916⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4119,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R Z1285 u81 81),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨Z626,Z1438,Z2339,Z3596⟩,⟨Z952,Z1617,Z2700,Z3829⟩,⟨(R u82 Z1121 82),Z1898,(R Z2911 u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4031,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1192,(R u98 Z1949 98),Z2971⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R Z2193 u59 59),Z3328⟩,⟨Z669,(R (R Z1495 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨(R u82 Z1000 82),Z1766,Z2757,Z3864⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4059,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1227,Z2030,(R Z3016 u114 114)⟩,⟨(R u79 Z543 79),(R (R Z1393 u95 95) u123 123),(R Z2249 u48 48),Z3456⟩,⟨(R u80 (R u79 Z804 79) 80),Z1515,Z2623,Z3756⟩,⟨(R Z1044 u17 17),(R u34 Z1802 34),(R Z2802 u114 114),Z3900⟩⟩,⟨⟨⟨Z276,Z4103,Z276,Z276⟩,(R Z1259 u17 17),Z2080,(R Z3123 u128 128)⟩,⟨(R Z586 u16 16),Z1423,(R Z2301 u61 61),Z3559⟩,⟨Z922,Z1547,(R Z2673 u50 50),Z3803⟩,⟨(R u18 Z1077 18),Z1854,Z2871,Z3925⟩⟩,⟨⟨⟨(R u7 Z360 7),Z4127,(R u7 Z360 7),(R u7 Z360 7)⟩,(R u18 Z1290 18),(R u34 Z2122 34),(R u63 Z3236 63)⟩,⟨Z638,Z1443,Z2363,Z3615⟩,⟨Z963,(R Z1631 u16 16),Z2719,Z3833⟩,⟨(R u7 Z1132 7),(R Z1903 u97 97),Z2932,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,Z1960,(R Z2989 u50 50)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,(R Z1363 u59 59),Z2200,Z3337⟩,⟨(R Z692 u16 16),(R (R Z1499 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u82 Z1010 82),Z1780,Z2768,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4063,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1233,Z2047,(R Z3092 u59 59)⟩,⟨Z547,Z1399,Z2258,Z3495⟩,⟨(R u80 (R u79 Z809 79) 80),Z1525,(R u119 Z2633 119),Z3773⟩,⟨Z1052,Z1824,(R u127 (R u119 Z2837 119) 127),Z3906⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4109,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1265,Z2093,(R Z3199 u61 61)⟩,⟨(R u80 Z597 80),Z1427,Z2311,Z3577⟩,⟨Z935,Z1552,Z2683,Z3809⟩,⟨(R u82 Z1103 82),Z1868,(R Z2881 u55 55),Z3934⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1302 18),(R u98 Z2145 98),(R u63 Z3266 63)⟩,⟨(R u79 Z647 79),Z1447,Z2375,Z3620⟩,⟨(R Z967 u81 81),(R u80 Z1649 80),(R (R Z2726 u55 55) u61 61),Z3840⟩,⟨Z1156,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,(R Z1979 u55 55),Z2994⟩,⟨⟨Z515,Z4165,Z515,Z515⟩,Z1369,(R (R Z2219 u111 111) u123 123),Z3384⟩,⟨(R u80 Z699 80),Z1503,Z2597,Z3724⟩,⟨Z1023,Z1791,Z2787,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,(R Z2061 u112 112),Z3111⟩,⟨Z554,Z1404,(R Z2271 u112 112),Z3521⟩,⟨(R u80 Z820 80),Z1533,Z2652,Z3787⟩,⟨Z1064,(R u98 Z1836 98),(R u127 (R u119 Z2846 119) 127),Z3912⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4113,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1277,Z2106,Z3221⟩,⟨Z611,Z1432,(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨(R Z941 u17 17),(R u63 Z1566 63),(R Z2694 u114 114),Z3823⟩,⟨(R u82 Z1113 82),Z1886,(R u119 Z2888 119),Z3939⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z4137 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R u98 Z2157 98),(R u63 Z3273 63)⟩,⟨Z654,(R Z1470 u61 61),(R Z2379 u112 112),Z3639⟩,⟨(R u18 Z972 18),(R u98 Z1735 98),Z2733,Z3848⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
