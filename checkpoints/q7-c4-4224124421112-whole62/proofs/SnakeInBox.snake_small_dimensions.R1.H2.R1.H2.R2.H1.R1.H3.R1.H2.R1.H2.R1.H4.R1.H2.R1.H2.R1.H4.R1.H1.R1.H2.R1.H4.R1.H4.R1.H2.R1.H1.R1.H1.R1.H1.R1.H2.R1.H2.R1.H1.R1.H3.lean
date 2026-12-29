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
private def s1872382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469269532) (lf 90119) (lf 90119)) (lf 15906349229) (lf 7315529805) (lf 16175177961)) (node (node (lf 26939175837705) (lf 102266795671606) (lf 26939175837705) (lf 26939175837705)) (lf 12685058227) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 50029725442059) (lf 126457662455886) (lf 50029725442059) (lf 50029725442059)) (lf 846779546229620890) (lf 8389369885) (lf 3211591)) (node (lf 1876149) (lf 1876173) (lf 136905372803241) (lf 3359091))) (node (node (node (lf 581639) (lf 136349911810076) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 62127843434573) (lf 134156727894194)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 119311441649815) (lf 3326211)) (node (node (lf 120409073868947) (lf 15369715802) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 1859683) (lf 3391829)) (node (lf 8486322024707295297670) (lf 118211393151111) (lf 15906726059) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 14362632278) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855234388183685070992) (lf 50033618231379) (lf 136905641320661)) (node (node (lf 10268893331) (lf 117660629778496) (lf 10268893331) (lf 10268893331)) (lf 94298575369917379513745432) (lf 5973286937) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 16912449637) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 483383) (lf 1941733) (lf 3408225)) (node (lf 12416524425) (lf 14564335817) (lf 68726792233005) (lf 105562780467216))) (node (node (node (lf 24740957888523) (lf 100067235512366) (lf 24740957888523) (lf 24740957888523)) (lf 133602945163411) (lf 133605361377491) (lf 1693419988130136120)) (node (node (lf 7896026202252887867526) (lf 1876163) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614182553) (lf 1558295504352788506) (lf 3506485)) (node (node (lf 417827) (lf 138555109113976) (lf 417827) (lf 417827)) (lf 811075) (lf 1908841) (lf 3342697)) (node (lf 8633859947400709554314) (lf 129207314784459) (lf 1974447) (lf 95667712540696)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 401455) (lf 14832738507) (lf 1085497268139327664)) (node (node (lf 1204243) (lf 113261912113206) (lf 1204243) (lf 1204243)) (lf 16443187381) (lf 16443449557) (lf 139104127525053)) (node (node (lf 10537361555) (lf 136353267253326) (lf 10537361555) (lf 10537361555)) (lf 102816283967642) (lf 139103053717661) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 47834058006599) (lf 8855486620552901755048) (lf 3506547))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 62127843434513) (lf 2007157)) (node (node (lf 15944596496403) (lf 119859250413626) (lf 15944596496403) (lf 15944596496403)) (lf 101167352135830) (lf 118211594469526) (lf 3514795)) (node (node (lf 33537051025429) (lf 133055537627226) (lf 33537051025429) (lf 33537051025429)) (lf 139100906021021) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 7046766631) (lf 8486430125394151096454) (lf 15772442795) (lf 3416479))) (node (node (node (lf 352267) (lf 1876131) (lf 352267) (lf 352267)) (lf 63225878454323) (lf 50033483997203) (lf 139104933028053)) (node (node (lf 12282175639) (lf 126456722931776) (lf 12282175639) (lf 12282175639)) (lf 106115288719529) (lf 136903762043081) (lf 3326245)) (node (node (lf 1286289) (lf 133056342933606) (lf 1286289) (lf 1286289)) (lf 1581121) (lf 1612345848116297798) (lf 3514795)) (node (lf 1400875) (lf 15638012041) (lf 132507057873069) (lf 117657408552976))) (node (node (node (lf 95118293049483) (lf 13087653934) (lf 95118293049483) (lf 95118293049483)) (lf 8929061900174174208146) (lf 8929206034056162730178) (lf 136905641107641)) (node (node (lf 10330573028832560988180) (lf 15705071722) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 9150418326558640242840) (lf 120960977617098) (lf 3522875)) (node (lf 1466531) (lf 1859779) (lf 66527500755017) (lf 3457387)) (node (lf 4094009387) (lf 120410416439435) (lf 1892559) (lf 10201096216)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 11879702695) (lf 15906611405) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 15369420854) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 16443416725) (lf 139104060407996)) (node (node (lf 102814874558611) (lf 15369683030) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 1135028616763703452) (lf 3440973)) (node (lf 127005875314855) (lf 47834057990151) (lf 59930565173323) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 12885426211) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 5436416017) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 128655343566906) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772813337) (lf 5973401673) (lf 3522833)) (node (node (lf 10478164998020038606860) (lf 15436914790) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472861) (lf 8929278099347788546210) (lf 3359067)) (node (lf 7046766601) (lf 7047028807) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 10403029131) (lf 15704809578) (lf 10403029131) (lf 10403029131)) (lf 92484965266054652776169490) (lf 63227757748243) (lf 9150688575524852891828)) (node (node (lf 118209782161559) (lf 136352327729216) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 1117012018962530456) (lf 3162411)) (node (node (lf 1581201) (lf 133056611369066) (lf 1581201) (lf 1581201)) (lf 12953559225) (lf 15638257891) (lf 3342691)) (node (lf 96218878664843) (lf 58829174317131) (lf 139104396091565) (lf 126453501706256))) (node (node (node (lf 5301739531) (lf 11677769774) (lf 5301739531) (lf 5301739531)) (lf 7852171315) (lf 8929206034056095482002) (lf 136905573990584)) (node (node (lf 14563877015) (lf 16643981379) (lf 14563877015) (lf 14563877015)) (lf 4094124075) (lf 1810525) (lf 3408193)) (node (lf 1384611) (lf 11953940565911115726914) (lf 66528037642281) (lf 3285391)) (node (lf 90673421238059478307651596) (lf 8634004080183119200394) (lf 1974385) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 1504246261309063238) (lf 134706483716275)) (node (node (lf 10403094675) (lf 133053121708086) (lf 10403094675) (lf 10403094675)) (lf 3691307031) (lf 1540279456911376406) (lf 3195139)) (node (node (lf 14698111123) (lf 133055269191766) (lf 14698111123) (lf 14698111123)) (lf 68723570745373) (lf 23623073880) (lf 3440975)) (node (lf 127005875298439) (lf 118211393167559) (lf 1630362445917274154) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 1597603) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 941365585509941392) (lf 68727329169461)) (node (node (lf 30238247673863) (lf 138550948364346) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136281) (lf 66526426882073) (lf 3244315)) (node (node (lf 14832345243) (lf 16108003440) (lf 14832345243) (lf 14832345243)) (lf 9298023808193998979228) (lf 893029) (lf 3490139)) (node (lf 15637749927) (lf 14027399367) (lf 68726792478765) (lf 10939924496))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 102816485367955) (lf 102158438020455122562727954) (lf 66528306077785)) (node (node (lf 12282159239) (lf 14362894422) (lf 12282159239) (lf 12282159239)) (lf 136901614280857) (lf 51133398212635) (lf 3211569)) (node (node (lf 105563586494608) (lf 136355548954736) (lf 105563586494608) (lf 105563586494608)) (lf 1597507) (lf 15504007367) (lf 3457383)) (node (lf 102816082649227) (lf 50033081278475) (lf 9298226494919463764140) (lf 136349106503696))) (node (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 5704933397) (lf 2072701)) (node (node (lf 1269787) (lf 117661569302606) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 68725718605853) (lf 3195205)) (node (lf 1482921) (lf 1679561) (lf 136904835915977) (lf 3457393)) (node (lf 12685025453) (lf 5436448843) (lf 1657386792527921232) (lf 131951596797976))))) (node (node (node (node (node (lf 286727) (lf 10940022812) (lf 286727) (lf 286727)) (lf 8707709976289488486540) (lf 7315496973) (lf 16175177905)) (node (node (lf 10035389090457605734408) (lf 105565330604086) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12148170901) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 128656685744206) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826858) (lf 139103053766869) (lf 3342663)) (node (lf 1026919682631073954) (lf 1876181) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 91880723694654925561987088) (lf 5436465225) (lf 134156727763122)) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 118761685926086) (lf 3350935)) (node (node (lf 120409073868939) (lf 126458467762266) (lf 120409073868939) (lf 120409073868939)) (lf 139100906021045) (lf 63229100089443) (lf 3424597)) (node (lf 1384489) (lf 127008023044231) (lf 130307900334251) (lf 3219847))) (node (node (node (lf 900812294652559497) (lf 14630469667) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855301943827363070096) (lf 63227757764691) (lf 136905641320629)) (node (node (lf 100615582834835) (lf 119859653066816) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719541) (lf 8120901657) (lf 3227941)) (node (node (lf 1269911) (lf 16913309820) (lf 1269911) (lf 1269911)) (lf 483375) (lf 2007269) (lf 3440993)) (node (lf 15637881001) (lf 15638077641) (lf 110016824868412175078228012) (lf 9664225296))) (node (node (node (lf 24740957921293) (lf 102266258800686) (lf 24740957921293) (lf 24740957921293)) (lf 133603213598867) (lf 120410953375891) (lf 1693419987324829752)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 7084382990303170461848) (lf 121510733439179) (lf 3522871)) (node (lf 811043) (lf 1630403) (lf 66528037642343) (lf 3359083)) (node (lf 8633913990596238000266) (lf 120410282221707) (lf 1925351) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 385063) (lf 15906480331) (lf 1990771)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 14564368533) (lf 139104597410012)) (node (node (lf 10537361547) (lf 138552290541646) (lf 10537361547) (lf 10537361547)) (lf 1548349) (lf 139103053652125) (lf 3293515)) (node (lf 100617059377319) (lf 56630151028807) (lf 9150634525732254580904) (lf 3539315))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 7583965261) (lf 68727597867123)) (node (node (lf 29139004497941) (lf 12483076154) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 1777753) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 136354072559706) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 139101174472885) (lf 133606435250403) (lf 3473751)) (node (lf 3825606697) (lf 8486466157489704943750) (lf 129207851638955) (lf 3441021))) (node (node (node (lf 614411) (lf 15435874339) (lf 614411) (lf 614411)) (lf 63225475784723) (lf 63227623530515) (lf 139104933028021)) (node (node (lf 14429659287) (lf 128655746220096) (lf 14429659287) (lf 14429659287)) (lf 106115288719513) (lf 119311441666201) (lf 3162407)) (node (node (lf 1581213) (lf 136354877866086) (lf 1581213) (lf 1581213)) (lf 4362575929) (lf 1612345848116297766) (lf 3539297)) (node (lf 58826892337163) (lf 8560262142083443769480) (lf 139104127639757) (lf 119856431841296))) (node (node (node (lf 774704907479523466) (lf 113261375242286) (lf 774704907479523466) (lf 774704907479523466)) (lf 1482805) (lf 8043744303020015894674) (lf 136904835801273)) (node (node (lf 10330573028832560988168) (lf 16107044931) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9150449853405433495704) (lf 120960977617050) (lf 3162431)) (node (lf 1859747) (lf 630857) (lf 66527500754985) (lf 3506539)) (node (lf 4094042157) (lf 129207314768011) (lf 1892527) (lf 13087473688)))) (node (node (node (node (lf 1335435) (lf 117658213859356) (lf 1335435) (lf 1335435)) (lf 11745452199) (lf 14832738445) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 3825655859) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 102814874558603) (lf 126458199326806) (lf 102814874558603) (lf 102814874558603)) (lf 68723570860061) (lf 1135028616763637916) (lf 3457357)) (node (lf 100617059360903) (lf 56630151012359) (lf 59930565173291) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 12886237248) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607917) (lf 7583965201) (lf 68727329415221)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 8120901719) (lf 3522835)) (node (node (lf 10478164998020038557708) (lf 15704342629) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 9298023808194401697948) (lf 1876069) (lf 3391835)) (node (lf 11879653543) (lf 4899528713) (lf 62129722712141) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 16107044899) (lf 11476770955) (lf 11476770955)) (lf 102816619602099) (lf 63228026183699) (lf 9298262528114529304756)) (node (node (lf 12282159251) (lf 138551351017536) (lf 12282159251) (lf 12282159251)) (lf 136901614297241) (lf 1117012018962432152) (lf 3244331)) (node (node (lf 12953297049) (lf 136355146301546) (lf 12953297049) (lf 12953297049)) (lf 12953559217) (lf 128108608643271) (lf 3359079)) (node (lf 129204361732267) (lf 58829979623499) (lf 139104127393965) (lf 128652524994576))) (node (node (node (lf 5301739527) (lf 15369355310) (lf 5301739527) (lf 5301739527)) (lf 4094107701) (lf 1744981) (lf 1121530463204868280)) (node (node (lf 14564139161) (lf 16644595832) (lf 14564139161) (lf 14564139161)) (lf 4094124059) (lf 8389369947) (lf 3522881)) (node (lf 1417379) (lf 1646787) (lf 62129453998121) (lf 3375473)) (node (lf 11879686315) (lf 8634058123378647646346) (lf 62129722695761) (lf 15369175064)))) (node (node (node (node (lf 873787397950750854) (lf 128653330300956) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688721) (lf 13893198023) (lf 134706483585203)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 11437233557518980268054) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 12550627467) (lf 136353804124246) (lf 12550627467) (lf 12550627467)) (lf 106115557187765) (lf 23623073872) (lf 3457359)) (node (lf 8486322024707362447522) (lf 127008023060679) (lf 1630361895557480490) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 13825064995) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030800529) (lf 1080978823360118928) (lf 112434528969722038816768052)) (node (node (lf 47830433718279) (lf 12885450816) (lf 47830433718279) (lf 47830433718279)) (lf 66524279119897) (lf 8120901717) (lf 3277083)) (node (node (lf 12684861581) (lf 16242221170) (lf 12684861581) (lf 12684861581)) (lf 532539) (lf 958565) (lf 3539291)) (node (lf 12416589993) (lf 14564270279) (lf 59930564993069) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 133603213615283) (lf 120410953392339) (lf 66528306077753)) (node (node (lf 14429642887) (lf 14630469699) (lf 14429642887) (lf 14429642887)) (lf 106115288604825) (lf 1558296054712647754) (lf 3162419)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 581699) (lf 15504007335) (lf 3506535)) (node (lf 129205167055019) (lf 58829174300683) (lf 1974507) (lf 138548129792016))) (node (node (node (lf 1140957193) (lf 133052584837166) (lf 1140957193) (lf 1140957193)) (lf 7852171285) (lf 7852433429) (lf 68727329366077)) (node (node (lf 32437539397651) (lf 119860592590926) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648923) (lf 8389369941) (lf 3260741)) (node (lf 1876137) (lf 1745097) (lf 136904835915945) (lf 3482023)) (node (lf 11879686285) (lf 6241755211) (lf 1657386792527921200) (lf 133051108442136))))) (node (node (node (node (node (lf 548871) (lf 95667980976156) (lf 548871) (lf 548871)) (lf 1433647) (lf 100344827939109294114947084) (lf 16175145169)) (node (node (lf 11879456909) (lf 12214362166) (lf 11879456909) (lf 11879456909)) (lf 16443154611) (lf 14295916693) (lf 139104664527037)) (node (node (lf 10404224881745549475850) (lf 131955220676686) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 103366643826842) (lf 139103053766861) (lf 3424585)) (node (lf 1368103) (lf 1026937276964864194) (lf 9150666052579048063176) (lf 3424627))) (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 7583965263) (lf 1099011914909499570)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 118761685926038) (lf 3449251)) (node (node (lf 8043618171440365453450) (lf 128657491050586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 3288670247) (lf 8486466157489772093634) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 1138699) (lf 14631067738) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 47834460741651) (lf 139104664576213)) (node (node (lf 118207768879251) (lf 12885729344) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974297) (lf 136903762043093) (lf 3260709)) (node (node (lf 1261718) (lf 128658296356966) (lf 1261718) (lf 1261718)) (lf 450607) (lf 1892455) (lf 3473761)) (node (lf 15637749897) (lf 15638143177) (lf 139104396091627) (lf 13087408144))) (node (node (node (lf 42333143965709) (lf 105564793733166) (lf 42333143965709) (lf 42333143965709)) (lf 6863008549520194945170) (lf 133605092909203) (lf 136905641238745)) (node (node (lf 48929945346069) (lf 15436636262) (lf 48929945346069) (lf 48929945346069)) (lf 9150449853405433594024) (lf 121510733439131) (lf 3211577)) (node (lf 1368227) (lf 1663171) (lf 62129454243913) (lf 3391851)) (node (lf 1417261) (lf 129206375243915) (lf 1925327) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 14832771277) (lf 64329148555347)) (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (lf 16443154581) (lf 16443482325) (lf 139104597409980)) (node (node (lf 12550643867) (lf 119861129461846) (lf 12550643867) (lf 12550643867)) (lf 35738222026781) (lf 1135028616763703500) (lf 3342667)) (node (lf 96218610196615) (lf 56630687899719) (lf 9150666052578913616040) (lf 3277173))) (node (node (node (lf 891803995751907463) (lf 12482723875) (lf 891803995751907463) (lf 891803995751907463)) (lf 106114751783057) (lf 5436448785) (lf 66528306159701)) (node (node (lf 46731190542357) (lf 15369453626) (lf 46731190542357) (lf 46731190542357)) (lf 100617260679318) (lf 5973401685) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 138553095848026) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557073053) (lf 8634112179769926238370) (lf 3490135)) (node (lf 7046832169) (lf 1646665) (lf 1062978719843958954) (lf 3506557))) (node (node (node (lf 5033385995) (lf 15436374118) (lf 5033385995) (lf 5033385995)) (lf 63225610002451) (lf 63228026216531) (lf 136905641074869)) (node (node (lf 100615582834823) (lf 131954281152576) (lf 100615582834823) (lf 100615582834823)) (lf 136902151184567) (lf 136903762043033) (lf 3211559)) (node (node (lf 1253521) (lf 138553901154406) (lf 1253521) (lf 1253521)) (lf 1441187618913452080) (lf 1612345848116068390) (lf 3162467)) (node (lf 90067113590792198824411146) (lf 1663051) (lf 139104127639725) (lf 9664503824))) (node (node (node (lf 918820095555379338) (lf 117659421818926) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825639475) (lf 8929188018558074372242) (lf 136905574121688)) (node (node (lf 10330573028832560971784) (lf 16107724912) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 9150449853405299277976) (lf 120960977551514) (lf 3277119)) (node (lf 335907) (lf 696393) (lf 57731273269289) (lf 3178861)) (node (lf 7315267629) (lf 8634058124478226456770) (lf 1695919) (lf 113259898847256)))) (node (node (node (node (lf 1597579) (lf 119857237147676) (lf 1597579) (lf 1597579)) (lf 96768768688294) (lf 8707854109071898132620) (lf 1666395641519685682)) (node (node (lf 5570453523) (lf 128655075131446) (lf 5570453523) (lf 5570453523)) (lf 3825655847) (lf 1540279456911474758) (lf 3162371)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 1135028616360984732) (lf 3359055)) (node (lf 127005875364007) (lf 56630687883271) (lf 1630362445917470794) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 1597475) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 132505178595473) (lf 68727597867093)) (node (node (lf 30238247673875) (lf 133053390143546) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 5973401625) (lf 3277079)) (node (node (lf 10537361549) (lf 15705350250) (lf 10537361549) (lf 10537361549)) (lf 9298023808194401632412) (lf 827491) (lf 3440987)) (node (lf 12416524455) (lf 7047028745) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 16107462768) (lf 13624254603) (lf 13624254603)) (lf 100617462112403) (lf 102157552558725185994768402) (lf 9298276040562678857908)) (node (node (lf 14429642899) (lf 13826023502) (lf 14429642899) (lf 14429642899)) (lf 106115288703129) (lf 1117012018828214424) (lf 3309867)) (node (node (lf 12953297041) (lf 138554169589866) (lf 12953297041) (lf 12953297041)) (lf 12953526449) (lf 15638257863) (lf 3408231)) (node (lf 102815948431499) (lf 58829040082955) (lf 9298240007368016167084) (lf 131951059927056))) (node (node (node (lf 5301985297) (lf 126455514972206) (lf 5301985297) (lf 5301985297)) (lf 3825639445) (lf 6241820755) (lf 136904768684216)) (node (node (lf 119309428007049) (lf 16912449603) (lf 119309428007049) (lf 119309428007049)) (lf 3959840795) (lf 6241869853) (lf 3547567)) (node (lf 1482915) (lf 1679555) (lf 108807751456828358694338600) (lf 3408241)) (node (lf 12684992683) (lf 8634058124478159274122) (lf 62129722695729) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 62125695672337) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 119311441748167) (lf 3260675)) (node (node (lf 14698111115) (lf 138552827412566) (lf 14698111115) (lf 14698111115)) (lf 106115557187757) (lf 23623041104) (lf 3277139)) (node (lf 8486285992611741450374) (lf 118210990497927) (lf 15906726115) (lf 3473785))) (node (node (node (lf 900803498022609030) (lf 13825761358) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607889) (lf 1080978823360086160) (lf 112434676543674628493180980)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 5973385241) (lf 3522845)) (node (node (lf 14832345229) (lf 16643981413) (lf 14832345229) (lf 14832345229)) (lf 532535) (lf 1876195) (lf 3318163)) (node (lf 11879653513) (lf 15638012103) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 909820593553113227) (lf 16912449571) (lf 909820593553113227) (lf 909820593553113227)) (lf 102816619585683) (lf 133605092925651) (lf 1693419988130267224)) (node (node (lf 14429905047) (lf 14631329882) (lf 14429905047) (lf 14429905047)) (lf 136902151184553) (lf 1558296054712647706) (lf 3277107)) (node (node (lf 319523) (lf 136355683172466) (lf 319523) (lf 319523)) (lf 614467) (lf 15503777959) (lf 3211625)) (node (lf 129205167022219) (lf 58829979607051) (lf 1974503) (lf 85772107743256))) (node (node (node (lf 3288473613) (lf 136351119769646) (lf 3288473613) (lf 3288473613)) (lf 93091568025198314593337364) (lf 102762974726248130400632852) (lf 1711436585663037532)) (node (node (lf 50029725442067) (lf 13825253454) (lf 50029725442067) (lf 50029725442067)) (lf 103916399583387) (lf 6241820701) (lf 3293509)) (node (lf 1482925) (lf 1876169) (lf 128108608430249) (lf 3506545)) (node (lf 15906250925) (lf 7315497035) (lf 1657386792527724592) (lf 136349643374616))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719403) (lf 14027432139) (lf 16175145137)) (node (node (lf 936845489248239752) (lf 13087719478) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685090997) (lf 14832836821) (lf 139104664395965)) (node (node (lf 10404369013426299748362) (lf 133054732320846) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 103366643761306) (lf 139103053766813) (lf 3457353)) (node (lf 56628540137479) (lf 1630279) (lf 9150666052579048063144) (lf 3473779))) (node (node (node (lf 11208417415) (lf 11678277678) (lf 11208417415) (lf 11208417415)) (lf 97318524526737) (lf 5436465169) (lf 133605831098546)) (node (node (lf 14161436819) (lf 117660227125306) (lf 14161436819) (lf 14161436819)) (lf 101167352135846) (lf 118761685827734) (lf 3482023)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 3825541159) (lf 7896134315035445444742) (lf 15772442827) (lf 3391869))) (node (node (node (lf 221195) (lf 1876003) (lf 221195) (lf 221195)) (lf 63225610018867) (lf 63228026200147) (lf 139104664576181)) (node (node (lf 10268893319) (lf 15369502784) (lf 10268893319) (lf 10268893319)) (lf 136901614297269) (lf 119311441764505) (lf 3309861)) (node (node (lf 1286297) (lf 131956831289446) (lf 1286297) (lf 1286297)) (lf 1432179869768663086) (lf 57731273252903) (lf 3490145)) (node (lf 8560118009301034123400) (lf 14564270217) (lf 132507057873101) (lf 113259361976336))) (node (node (node (lf 95117487743115) (lf 11677491246) (lf 95117487743115) (lf 95117487743115)) (lf 8929043885775664726162) (lf 133605361344659) (lf 136905641238713)) (node (node (lf 10330573011789929414664) (lf 15704342595) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9150449853405433594008) (lf 121510733373595) (lf 3359035)) (node (lf 1400995) (lf 1728707) (lf 62129454243881) (lf 3441003)) (node (lf 3288703019) (lf 129207314800843) (lf 1925295) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 14027432077) (lf 64329148424243)) (node (node (lf 5570224147) (lf 12214640694) (lf 5570224147) (lf 5570224147)) (lf 9002857885867424759956) (lf 14832803989) (lf 139104597278908)) (node (node (lf 14698127515) (lf 14362124374) (lf 14698127515) (lf 14698127515)) (lf 68723839311931) (lf 995415378645057692) (lf 3391821)) (node (lf 100616656707719) (lf 56630687948871) (lf 1925227) (lf 3309941))) (node (node (node (lf 1122313) (lf 12483584058) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 7583965257) (lf 66528306159669)) (node (node (lf 954848893111279762) (lf 126456320278586) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515577) (lf 48934106603545) (lf 3244303)) (node (node (lf 10478164998020038606868) (lf 15435874405) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139101174472877) (lf 8929260084949279064226) (lf 3539287)) (node (lf 7046897705) (lf 5436416071) (lf 1941613) (lf 3539325))) (node (node (node (lf 5033517067) (lf 15704342563) (lf 5033517067) (lf 5033517067)) (lf 63225878437907) (lf 50033618214931) (lf 9298276040563618513076)) (node (node (lf 118207768879239) (lf 133053792796736) (lf 118207768879239) (lf 118207768879239)) (lf 101717107875993) (lf 977398781112287384) (lf 3309863)) (node (node (lf 1581209) (lf 131957099724906) (lf 1581209) (lf 1581209)) (lf 106115557171377) (lf 1612345298024710182) (lf 3309923)) (node (lf 102816082665643) (lf 50033081294923) (lf 130307900154029) (lf 15369109520))) (node (node (node (lf 918828892453732493) (lf 119858445107246) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094074931) (lf 8929206032956583854226) (lf 136905574121656)) (node (node (lf 12416393367) (lf 16241942642) (lf 12416393367) (lf 12416393367)) (lf 1531963) (lf 120410617757850) (lf 3350935)) (node (lf 10773348927599370633250) (lf 696397) (lf 66528037642313) (lf 3244397)) (node (lf 7315365933) (lf 8043708269824413548682) (lf 1080992568866095278) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 82814444134824463330082835) (lf 131953610063926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405335) (lf 1540279456911474710) (lf 3187075)) (node (node (lf 12550627475) (lf 131955757547606) (lf 12550627475) (lf 12550627475)) (lf 68723570810909) (lf 193520221225040) (lf 3408207)) (node (lf 127005338427527) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 1335363) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 132505178579089) (lf 68727597867061)) (node (node (lf 47830433718291) (lf 136351925076026) (lf 47830433718291) (lf 47830433718291)) (lf 31339772715033) (lf 48934106505241) (lf 3522841)) (node (node (lf 12684861595) (lf 16107044965) (lf 12684861595) (lf 12684861595)) (lf 9298010295745849426076) (lf 860261) (lf 3473755)) (node (lf 11342766217) (lf 99135754527527676485877768) (lf 68726792478797) (lf 9663963152))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 102158438002440724053245970) (lf 2039929)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184565) (lf 1794139) (lf 3506477)) (node (node (lf 12953264273) (lf 133057014022256) (lf 12953264273) (lf 12953264273)) (lf 106115490054320) (lf 15638257831) (lf 3424615)) (node (lf 129205167038635) (lf 58829979639883) (lf 8855504637150434525356) (lf 133050571571216))) (node (node (node (lf 1215997189231296518) (lf 128654538260526) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 7852204085) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 7969822186296669536392) (lf 16913031292) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 51133398294557) (lf 3178821)) (node (lf 1417385) (lf 1745091) (lf 136905372803303) (lf 3441009)) (node (lf 15906218155) (lf 1679437) (lf 62129454063665) (lf 128653061865496)))) (node (node (node (node (lf 188423) (lf 133051376877596) (lf 188423) (lf 188423)) (lf 62125695639569) (lf 1712209) (lf 134156727894226)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 101717107957911) (lf 119311441748119) (lf 3293443)) (node (node (lf 14698373275) (lf 14630559834) (lf 14698373275) (lf 14698373275)) (lf 106115557187741) (lf 193520221225040) (lf 3342675)) (node (lf 8486322021408760414342) (lf 127008023109831) (lf 15906726091) (lf 3506553))) (node (node (node (lf 900812294115631238) (lf 14362001443) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855301943827497320616) (lf 1728595) (lf 139104933028083)) (node (node (lf 10256632912558071889926) (lf 113262583201856) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 66524279021593) (lf 8120901705) (lf 3178789)) (node (node (lf 14832607389) (lf 16644874360) (lf 14832607389) (lf 14832607389)) (lf 532527) (lf 1908965) (lf 3375457)) (node (lf 15637815465) (lf 13490512009) (lf 68727060930605) (lf 102264245534736))) (node (node (node (lf 15944059559947) (lf 16912769148) (lf 15944059559947) (lf 15944059559947)) (lf 133603213631667) (lf 133605361361107) (lf 1693419988130267192)) (node (node (lf 118209782145159) (lf 1876035) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184537) (lf 1558296054712582170) (lf 3309875)) (node (node (lf 352291) (lf 138554706460786) (lf 352291) (lf 352291)) (lf 680003) (lf 1044962122311188646) (lf 3309929)) (node (lf 8633913991695816810658) (lf 99740291233316286277107722) (lf 1974479) (lf 10939990040))) (node (node (node (lf 3288473609) (lf 138550143057966) (lf 3288473609) (lf 3288473609)) (lf 12416622771) (lf 14564368595) (lf 1711436585663037500)) (node (node (lf 32437539397643) (lf 15369617486) (lf 32437539397643) (lf 32437539397643)) (lf 102816351084699) (lf 6241755165) (lf 3342661)) (node (lf 1876141) (lf 1745101) (lf 136905372803273) (lf 3539313)) (node (lf 12684992653) (lf 6241787981) (lf 1657386792259289136) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a4b1c4610945 0x88443249658a72 0x8643e049678436 0x10624b3c9670f76) (w 0xd842a44969884a 0x58c2a5496b86b6 0x1ec43a9496d82ba 0x25c626187f492df)) (q (w 0x25ce4ac84c30ff1 0x252a379c6ab0de5 0x1e6c3cc497192e2 0x1e643cd877692eb) (w 0x25e61e084d492ef 0x21824bdc4cb0709 0x1d0a4bec33f067a 0x26063cc897f8f36))) (q (q (w 0x261633089838a3a 0x1e524c3c5630cb9 0x25bc3ca49898f62 0x158c4c385491317) (w 0x1b9e3d886e6931b 0x263e4a384330fa1 0x5bc37e873d0d8d 0x1a9c3ac499186e2)) (q (w 0x1dca4c9c54f0eb3 0x10541c249958f62 0x2666219851c932f 0x129a4cdc34310c9) (w 0xcf444040cf819e 0xcec431499d8676 0x98c00d499f867e 0x1e8436d49a182d2)))) (q (q (q (w 0x268e06e81448db7 0x129a4d2c2890ca9 0x1d4a4d3c3b90782 0x17ea4d4c5f9132a) (w 0x158c4d5c66312ee 0x157425349ad8b62 0x26c613f8264935f 0x26ce0fa81f70d19)) (q (w 0x26d6469831f1171 0x227a4dbc2d50305 0x26d64da83310652 0x26e63d387a90e81) (w 0x26ee46c88410035 0x1d1a4dec6ad0f49 0x1dec38d49bf8e92 0x27063d887308e37))) (q (q (w 0x211400d49c38e7e 0x27043d2484591ba 0x217c47b801a938b 0x22f4419801a938f) (w 0x228c417801a9393 0x26de16d89b6905f 0x25ea4e5c3e9117d 0x17b443244c7898e)) (q (w 0x212400d497b917e 0x46408e801a9093 0xd941b384e8939b 0x15042a1868a939f) (w 0x274e3cd872893a3 0x6a4eac7b10e49 0x1c62415c8871056 0xad448d49d793a6))))) (q (q (q (q (w 0xe124ecc8c11116 0x12cc44d49db8a0a 0x275439f49dd9116 0x27863d487a693bf) (w 0x146a4f1c1b90305 0x60a354c6a90e8e 0x2104436831b0452 0x27960fc88a71222)) (q (w 0xc844a1885f136d 0x8940c149e7863a 0x250c42f887f13d3 0x27ac114887e93d7) (w 0x2444420818293d7 0x27b637b83709083 0x27be0b381690605 0x27c62a085430d19))) (q (q (w 0x60a4dbc9ef136e 0x26dc42fc94310be 0x268216ac2d505b6 0x26de43482db8236) (w 0x26dc1a2888705b5 0x5bc35186c885b7 0x1b2639284988d47 0x27a24dbc63f0ce1)) (q (w 0x7cc18149e98452 0x278a4f7c31d06ae 0x19c433a85430c86 0x150c31049e382ca) (w 0x27d6190830493e7 0xab24fbc11f0289 0x21124fcc16502d2 0x27ee08f811b022e)))) (q (q (q (w 0x5124fec0ef0289 0xd9c25449ff8236 0xd144324a0186c6 0x272419e882a9407) (w 0x281e4dc851e940b 0x6a504c63f0c41 0x1ec438a4a0b8232 0x1cca507c73f141b)) (q (w 0x284639387338f52 0x1d5c2a64a1389ba 0x285631f866c8eaf 0x1caa352c6a50ead) (w 0x5a415347578eb2 0xa041534a1782ca 0x27a650b89e90422 0x248a50bc3e909d1))) (q (q (w 0x208a50cc949089a 0x21fa186c30f061a 0x153250dc805062a 0x21a400d4a1d8ac6) (w 0x27e400d4a1f904e 0x6a510ca0113f3 0x2c241ec8d5107a 0x150c30f42838506)) (q (w 0x5940ce4a238a7a 0xc6c1298302944b 0x14fc2a1866e944f 0x28ae12e82a89453) (w 0x1a9c3bc4a2d8186 0x21b4259887c8d4f 0x28c63d88762945f 0xb9e175817905cd)))))) (q (q (q (q (q (w 0xbae0bb817d05d1 0x28ce1e6843f09dd 0x1e0251ac79b0f09 0x5f41724a378f62) (w 0x6d40cd4a3982ee 0x28ee51b87728337 0x147a3c0c9bd0f01 0x1e5433149bd9302)) (q (w 0x36c06a801a947b 0x17662a085d8947f 0x290613f82870609 0x19f43cbc9e10f2d) (w 0x1e8434a4a438cbe 0x5bc00386bf148b 0x29262618660948f 0x1e0a525c30b0609))) (q (q (w 0x28dc3ca4a4d8f52 0x153a528c613149f 0x1ea43aa4a53830a 0x185c2a787838f06) (w 0x1a5c34a800694ab 0x364069801a8d2b 0xc740f983568d2f 0x1ab43b1859694af)) (q (w 0x29664f087748ec7 0x1ff252dc4810a29 0xd5a159c2b3056a 0x47c27542b5866e) (w 0x1aae35586e894bb 0x1a02374c62b0d01 0x292252fc5010626 0x3540a24a498572)))) (q (q (q (w 0x130c4de8a4894c3 0x298e0598144937b 0x14ba532c0d30289 0x1e92297c16b0a7a) (w 0x140433e46e78dce 0x147c4c0866294cf 0x10cc10d85fe8a3f 0x29ae2b1866294d3)) (q (w 0x1a2a4cac9950e29 0x10cc2ff4a6d8c52 0x29c6050814494df 0x19424edc50313b5) (w 0x16bc5364a738912 0x13941834a6d8c22 0x29de3bd876894eb 0x1fba3b2c7a90ec9))) (q (q (w 0xa444ec82b9029e 0x29e6241846c93b3 0x1d9a53dc2c906ad 0x1a423c2c7850f36) (w 0xd9c2774a7d891a 0x158c28f4a7f86ca 0x18a4330451f8866 0x1c263d087089503)) (q (w 0x282a541c62b1215 0x1a3a505c92b11e6 0x85c2fe4a858642 0x2a262d88682950f) (w 0x234a545c9d50ee5 0xae44684a8d8b62 0x2a460518144951f 0x13ba549c0750f81))))) (q (q (q (q (w 0x16c42fe4a9588c2 0x2a66189880a952f 0x2a6e013802b0951 0x107254ec4870709) (w 0x127c0a24a9f8056 0x2a8e01584a69543 0x5124c4c9890e29 0xaac4414aa58232)) (q (w 0x12a2553c2af0572 0x293c3304aa98742 0x2aae0bb82ec949f 0x19b433a82890ca5) (w 0x2abe25c8660955b 0x7e4558c1f50429 0x2ad633888d09567 0x20ce41988bd147d))) (q (q (w 0x19b2536ca6d0b29 0x19d255bc5610c52 0x9fc1714ab98ac2 0x19c40e185889577) (w 0x6d45124abd8cda 0xab4560c2a9157f 0x1fac3ef801a9587 0x2b163bb85fe8fbf)) (q (w 0x1ab635687a50d05 0xdc40038a450ded 0x2a401a80310def 0x291607480eb015a) (w 0x2b1e2f585e70a59 0x2b26343828b0ca9 0x2ab20b8c1710035 0xab2565c66d0a86)))) (q (q (q (w 0x15843374acd84be 0x2b4612f8308959f 0x5e4161819d054d 0x2b4e18e8306833b) (w 0xce256ac4890d15 0x14b256bc6870516 0xe41c2452d8a7a 0xeec1d3403982f6)) (q (w 0x14441bf8512874f 0x144e3a4877c8a23 0x33a56cc4610949 0x123430f40cf898e) (w 0x2b7622f84eb15b7 0x2b7e2c184c90cd9 0x2b8633681c30ce1 0x2b8e277840909d5))) (q (q (w 0xaa2572c25f0c4d 0xafc0754ae784aa 0xf6437b4ae98066 0x1641f84aeb879e) (w 0x1942576c4eb09d2 0xc12577c2850c36 0x1ab43984af1823e 0x16c42ca46ad89b6)) (q (w 0x941df80408e63 0x277c28e40258382 0x1bda57ac49915e7 0x1cda57bc44f0882) (w 0x166c26d87690ef6 0x189c32182648ed3 0xa2c1814af98c3e 0x260c3314afb850a))))))) (q (q (q (q (q (q (w 0x137a57ec5630986 0x270c28c4aff89e6 0x144c3a34b0189ba 0x2c0e12f86208a27) (w 0x2c162b2842f0bf1 0x1474583ca0f0831 0x17262e481829613 0x2c2e43282dd0305)) (q (w 0x1ca6394897f0a31 0x2b424bfc4250bf1 0x130c28c4b0d83ba 0x2c460d98a24961f) (w 0x2c4e3a785290a91 0x62434f873d0d9d 0x153c2a480070352 0x21fc19488048353))) (q (q (w 0x1b22367c4f309ea 0x1bfc1b846c98f62 0x1ea43a085188dff 0x13cc33e8b158f4e) (w 0x2c5e314864510fe 0x1c942a782990931 0x1cfc3a487b10eb6 0x172455e4b198e8e)) (q (w 0x19c22e4c25b15c2 0x15222e4c5c91362 0x167430f49a99352 0x128c58ec4891637) (w 0x2c863208b1a963f 0x2c8e2b184251351 0x2c6a396c7490e59 0x2682592c5af162e)))) (q (q (q (w 0x28bc5924b2783ba 0x21a41d48b1f1642 0x273258fc86f0bca 0x13bc590c82710d2) (w 0x1e9433e4b1f963e 0x2c7e2cf8b1e9653 0x158c4c389770bf1 0x218a4bbc87510f2)) (q (w 0x25f443283410642 0x52c4324b2b90c2 0x1b8e37a86e2965b 0x2cbe25180290949) (w 0x2c944374b1d963a 0x21cc41385c8964b 0xb4c33845c98c82 0x19043f086230b92))) (q (q (w 0x21b40058a2f096a 0x2c942558b1f163a 0x13a42468b1a8b93 0x10944bb45c98b92) (w 0x167c2e4497790f2 0x2c6e28985168b93 0xc0c4314b1d8bf2 0x2c961858313163f)) (q (w 0x1d1c3a487ad0d05 0x25a44ca85f89663 0x8e41ab4995884a 0x17262f185c89667) (w 0x145c2b084ab0ce9 0x179443584250bf2 0x2cd64be886505ba 0x2cde59783a90945))))) (q (q (q (q (w 0x21ac59cc4250a35 0x1e9c3d487410bca 0x21fc30f86290cfa 0x2cf606e84a89677) (w 0x2cea59fc2d10ce9 0x171c43c85af0b3a 0xe142e5887f09e6 0x2cee43988690b92)) (q (w 0x2c2a5a0c4250bf9 0x1584337827f12fa 0x209c55e84ab163a 0x2c72585c87910e6) (w 0xb4433784ab0ac2 0x9c5124b43957a 0x26a25a2c2a70552 0x13a443749a98ac2))) (q (q (w 0xe14208840b1676 0x172643988690b92 0x2cd2585c61b1615 0x1e9c3d487410eea) (w 0x18a4321867d0306 0x188259ac873104e 0x109459a859d1616 0x17242d785e510d6)) (q (w 0x2d0c0c14b0b90f2 0x145a59ac61b04ae 0xa9c4f187410956 0x60c3d382d10f52) (w 0x188431486430cfa 0x17944358425166a 0x16bc43988270b3a 0x146a3d3c8790b92)))) (q (q (q (w 0xc3c58f4b359386 0x1e9c5854b1f8616 0x172c2e7887f09e6 0x11fc2418abc8f4f) (w 0x21a443987a7070a 0x1d1428d47a78b92 0x17e4585c7790ef6 0x17944358b3b884a)) (q (w 0x16bc2e5887f09e6 0x21e43d3887d0ac6 0x2a2c24a4b4390ea 0x2a2e212838f0bf2) (w 0x1de43bd87450a39 0x21aa5a3c5f90ef3 0x2a2e5458b498bca 0xe1422e886d145e))) (q (q (w 0x1e9c43e85631686 0x16bc434887310f2 0x176c43a85c9087e 0x109457984948f4f) (w 0x19d429489a895e7 0x60c39e82e10e9e 0x1f841b886430dfa 0x12c425a84ad157a)) (q (w 0x10941c78af30956 0x209443385e510d6 0x182c4398871104e 0x172421f85af0b1e) (w 0xfdc2e7887910ea 0xe142e3846110da 0x17243d3886f08be 0x2a2a256c87310d2)))))) (q (q (q (q (q (w 0x12b443e8a2f0ac6 0x21b41c285c710f2 0x1e9c437846108be 0x10fc2d7886910e6) (w 0x218a256c8750b92 0x158c2a445c7823e 0x1d0c4e984968b93 0x26a616482a68f4f)) (q (w 0x12b2545c0a10551 0x296433e44ad8bc6 0xa2c1824af38bf2 0x219416682aa9687) (w 0xc3c1d4802b0052 0x21a412f8863167a 0x2c9c1f285ac861f 0xbfc2d643e58036))) (q (q (w 0xe1c4b48145079a 0x2be41f280db0952 0x1eb438a8681061e 0x1d1c39f87490f62) (w 0x189c2568869104e 0x18fc43f84f30c52 0x21e42f2886b0c3e 0x27c1d484a8861f)) (q (w 0x12ac28b830f0016 0x17944358425166e 0x13cc313887910d2 0xc3e30f863f10fe) (w 0x5441f2ca450f75 0x19bc2b0854b052a 0xc7c0c1880505ba 0x96c16d830715a6)))) (q (q (q (w 0x25f41a0886510c6 0x21c4412886710c2 0x6c02287e110e6 0x2cf4059882710d2) (w 0x1d6c25485210c32 0x1d243a586f50d6e 0xb6e27985170e8e 0x2c9458f8b2d1009)) (q (w 0xb6c31186290d02 0x145c3a387490f5a 0x2caa16dc3f709e6 0x21fc31f868d167a) (w 0x21d425683a905b6 0x21cc1c2830f0b52 0x21a459b84cd0956 0x179443c886b084a))) (q (q (w 0x5441f2880485b7 0xa6414a83d9021a 0xe1c2a78969028a 0x21944318a3f0952) (w 0x219c430897d0682 0x21a44388827104a 0x267c43242958012 0xaac1668acd0533)) (q (w 0x1c5414a83e581be 0x1bd43d8875b0d6e 0x1d1c3a5873f0e92 0x2a6c21284f30a2e) (w 0xaac1668298852b 0x1a3459580df04be 0xa5443f863f0c46 0x21d425682db1536))))) (q (q (q (q (w 0xe14187852107ee 0x12ac43c886b10e6 0x179459b84cd0fc2 0x354254429590d2) (w 0x179414a800b0752 0x18fc345429590d2 0xb6e39f851a8533 0xf92187c3410b8d)) (q (w 0xc3c43089cd1536 0x21bc5718869104e 0x21cc4348385052a 0xf962f28b36852b) (w 0x1a2e3c6690551 0x1a7c1ec844f003e 0x1cf44b484950932 0x1ec43a787150e4a))) (q (q (w 0x145c58c873f0a52 0x1f824e6c425071e 0x273425a8a3f829e 0x1794435897d10ca) (w 0x163c438882510ce 0x21b4430887510f2 0xc3c57149cd89e6 0x21a41c289cd10de)) (q (w 0xa54305886110e6 0x18fc595868c939b 0x273625689cd10fe 0x1a7c2b2873d1625) (w 0x113c00f800715ee 0x25a424a849907b2 0x1ec43ad87150e4a 0x145c3a3873f0e92)))) (q (q (q (w 0x1622392c425071e 0x2c4e33a8af98372 0x1f8416980c90556 0x21ac39284ab096a) (w 0x21c441288670bca 0xfdc2c7860b10e6 0x13cc436887510f2 0x19d40a784ce9633)) (q (w 0x219416682ab15f2 0x47c08e899f0d2e 0x21a41c28ae3104e 0xe1458c886f10e6) (w 0x273414a887310d2 0x2af431486808d2f 0x21bc392886a904f 0x13c44ed84ab0bca))) (q (q (w 0x21fc31f8299157a 0x21c441288670d2e 0xfdc43a858f0c16 0x21b44398869070a) (w 0xa562568879052a 0x126434bc9df0a2d 0x12a406884d4939b 0x1bf41b84b198946)) (q (w 0x152439e838b0dfb 0x187c0b785210d8e 0x18a431a86370356 0x1df44c386630bfe) (w 0x1d1c3a4879f0eb6 0x158c58e85170b7e 0xf842744747884a 0x1d1c27884f310de)))))))) (q (q (q (q (q (q (q (w 0x17944358b370956 0x21d4438882510ce 0x21cc434838507ee 0x2c7e14a887d10f2) (w 0x187c31382850ca9 0x13cc3a38b48964b 0x21c44128867145e 0xe1443a887d07ee)) (q (w 0x21cc14a887910d2 0x28bc3a34b27963e 0x13a427885e510d6 0x2c7c593886f07c2) (w 0x21d4438882510ce 0x21cc434838507ee 0x2c7e14a887d10f2 0x170c3cd81ed1589))) (q (q (w 0x19744bb876d0f32 0x187c3a686290f42 0x209443385210a52 0x158c2c7860b10e2) (w 0x170e43c842510ea 0x1cfc28b84f10d15 0x26343a986290f62 0x109443a85630a92)) (q (w 0x32c254479990f2 0x13542e18799070e 0x17944358b370956 0x21a41c283f7095a) (w 0x21fc14a887d10e6 0x170c3cc4977963e 0x28bc2f2886b071e 0x21f41fb8875095a)))) (q (q (q (w 0x2c7c4bb887f10da 0xa544398869070a 0x170e4c0865c852b 0xf9214ac5db0529) (w 0x25a24bbc869098a 0x1cfc1e787b10e2a 0x21fc27985170e4a 0x109425584870532)) (q (w 0x21ac43c8abd071e 0x209443385e50bb6 0x163c305887310e2 0x1c563208875095a) (w 0x21b239cc7490e71 0x1c5614a89770e2a 0x2af43a4c48709d1 0x13ba4bbc5db0b4e))) (q (q (w 0x25dc437498d8246 0x190430f88730e2a 0x16f43924715852a 0x176c43c497789e6) (w 0x21ac58b8977158b 0xf944368a2f0bca 0x21a4438882510ce 0x21d438a858f0c16)) (q (w 0xa54322887f0912 0x25a44c4898687cb 0x21b4517838f158a 0xf341f3886b166e) (w 0x21a41f2886f09d2 0x18a443a871510fa 0xf9614a848d0912 0x13cc3a385bd1639))))) (q (q (q (q (w 0x13a4212856310de 0x219c2ed85a710f2 0x17944358871104a 0x187c43a871510fa) (w 0x121c345887f0956 0xa5625683e5052a 0x219c51789771645 0xe3c43e8871104a)) (q (w 0xd04431474790da 0x21e4305874692ef 0x28bc3cc474790ea 0x21f42c7874710fe) (w 0xe3c2ed861f0a42 0x21d42f2886b10da 0x1e6621285168e8f 0x21bc27484f1145e))) (q (q (w 0x1d4c3d8873f0e8e 0x21b42b1838f0a92 0x169c4358b3710f2 0x12b443485e50bb6) (w 0x148438a887d10ea 0xa5614a83e50c3e 0xf964cf825f12f9 0x25f2256c0f90289)) (q (w 0x47c4cf471581ba 0x1d4e18583568e8f 0x1ec6086831f0609 0x10624c4c1c306ad) (w 0xe3c4b44b17871e 0xe7e1cf84a2963f 0x152a591c5e30529 0xaa44304b27830a)))) (q (q (q (w 0xb343a388649657 0x19c2596c30f10c2 0xda42974b3d859a 0xa0e04d82828a5f) (w 0x9a2296c16b0a59 0x5940d0426982d2 0x11ae1b3846a8343 0x194a328c5430ca1)) (q (w 0x5ac29846538a86 0xeae1b183aa8a63 0x99a1d2c3630749 0xd9c237426782d2) (w 0x77e0b381de88df 0x7820f1c16703c5 0xd941f741e182ce 0x11a61b3846887df))) (q (q (w 0x11c2236c36708d9 0x5940cf447186ce 0xea61b183a8833f 0x992327c5430c9d) (w 0x150c4d2426582d2 0x19562a18654934b 0x175a1f9c36507e5 0xd941f845d78a82)) (q (w 0xfb61b283ec87e3 0x161a1fac36507e9 0x14fc2c245878a7e 0x162629f85888b0b) (w 0x17522c6c53f0b19 0x14fc2c545d58a82 0x26c60b489b08b17 0x29e20cdc1650335)))))) (q (q (q (q (q (w 0x150c5394a7986ce 0x2b1e0b58ac694e7 0x2bba1d3c363074d 0x12345644aef8a86) (w 0xc3e1a2830e9593 0xe5a31ec53b0c79 0xd741ef439786b6 0x15d629b857487bf)) (q (w 0x94231dc53b0c75 0x5740c4416182c2 0x9461af84588313 0x115a22ac35f08a9) (w 0x57c0e6445786be 0x11660b18526839b 0x14a2292c1630a49 0x279c16a452782c6))) (q (q (w 0x14a64ec891a85ab 0x2a9a4ecc85b1415 0x5d40ce49e7857a 0x282e1ae8aea833b) (w 0x1a553c35f15ed 0x1a84003469f8d3e 0x1a6634c80068d43 0x1a34dc69b000d)) (q (w 0x1acc04b40078d3a 0x1a7635f816e812f 0x5ba359c6c102dd 0x1b140b746bf8d86) (w 0x5be363816e8d83 0x9f20f8c6d703e1 0x1bb41a3427d8dc2 0xd1e37583468d87)))) (q (q (q (w 0xdc2362c6f906e1 0x1c1c1db43718df6 0xede38283b68d8f 0x101236bc7130809) (w 0x1c4420246e18e1e 0x1bae390847c880b 0x1b8223ec72308f9 0x1ea437546e18f52)) (q (w 0xede3cd83b68dd7 0x1b1a23ec79b08f9 0x1dec36b46c78ef6 0x1ac637a86b08daf) (w 0x1af235bc6f50d6d 0x1bd404b46bd8dea 0x1bb63d0874c812f 0x1b42365c7a10d95))) (q (q (w 0x1e841a346d18f42 0x1a663d18698868f 0x1b12359c7a30d65 0x1e4c34d46c58f46) (w 0x1afe3c986be8d37 0x1b02003c771000d 0x1dc41b846c18ee2 0x1bd639e870a86e3)) (q (w 0x1bf234fc73d0d3d 0x1bbc35046f98e7a 0x5960b2801a8d43 0x6a0bac1750035) (w 0x56c00d416b82d6 0x59e0b3801a82b7 0x6a0b4c1690035 0x20dc00d417382e6))))) (q (q (q (q (w 0x1bee426801a8ddf 0x6a37ec8570035 0x200c00d470590aa 0x1c2e42d801a8e0f) (w 0x6a387c8510035 0x340c1401b8f72 0x4e0098182801b 0x60a00bc0170305)) (q (w 0xd8422c41839072 0x14961b0852488b3 0x1162293c3610a4d 0x14d429244598a6a) (w 0x149e29a85268a4b 0x14b2388c8e11091 0x14f4298471386d2 0x1c8629e8ac68a63))) (q (q (w 0x2b22391c48315dd 0xda40b5473d8a86 0x56e41a815a82d7 0x60a377c3590ddd) (w 0x239437d418391c2 0x1bf647786fc8df7 0x1c1a382c8ed0e09 0x23cc3854707901e)) (q (w 0x1c3e474870e8e17 0x27a200dc7c50035 0xf5c58b434f869e 0x1dc639987168e9b) (w 0xd0443282cd10c1 0xd0406e88608ef7 0x1b9e373867e8f27 0x1e6e009800d02d1)))) (q (q (q (w 0x1e8623580a70c41 0x1e8e2b4856b1321 0x2c423d4c66706ad 0x1ee615482a701b2) (w 0x2b0a3e2c05703c1 0x782401c00b0142 0xc2441ac30503ea 0x20e600880a5106f)) (q (w 0x13b236fc69f0dbd 0x120456d484987c6 0x18842418626909b 0x215650884e090a3) (w 0x21e242bc5e910d5 0x434182485b8bba 0x2b1e4e284de93d3 0x2b2606c80d302d5))) (q (q (w 0x189a56dc0a108d5 0x6641554aeb8a42 0x5c0068a1e95df 0x10fc3114af78026) (w 0x2d260058124962f 0xaa2575c43f15d5 0x1a425a5c26101a6 0x10fc24b4b4d8642)) (q (w 0x2d4621f84ea969f 0x2b425a9c6290c3d 0x12a241ac25f106a 0xe8c2544b5588ca) (w 0x184451a871896af 0x282e2298a0a96b3 0x1d523b8c77109b5 0x284424b4b5b93c2))))))) (q (q (q (q (q (q (w 0x178c43b4b5d89ba 0x1e2439c84dc96bf 0x16c41eb86ac96c3 0xb5c16e8af696c7) (w 0x1e4c4314b6590e6 0x218c4cf877a8f27 0x1ebc379834c8ef7 0x2a1e2d78a8696cf)) (q (w 0x2da606c80d3143d 0x125a5b5c4830d1d 0x1be43af4b6d817a 0x2dbe52686108ebf) (w 0x12542ca8a770e55 0x11341eb838f0a46 0x106e20d84a296e3 0x287a5b9c5e310e9))) (q (q (w 0x2dd62528b2f013a 0x2dde2df85bd1321 0x17e25bcc2450c25 0x18a43384b7b8b62) (w 0x2dfe166867496fb 0xc12401c0a71005 0x28d439a4b81848a 0x2e1635b8a449707)) (q (w 0x128a22bc36d08ad 0x2e1e26d8387087e 0x136a57bc87315ed 0x2e2e21f8b8987ae) (w 0x12925c6c021072d 0x142c1c24b8f8196 0xf5c5844b918a12 0x2b562438ad49727)))) (q (q (q (w 0x19f25cac9e10cf9 0x2e1c4b44b978b62 0x128c050846e9733 0x5343dd4b9b894e) (w 0x21d25cec51b084e 0x129a5cfc38f0bba 0x2e3420c4ba18196 0x191422e861e971b)) (q (w 0x2e9632386209747 0xfee1ff83fb0831 0x1a821ffc1890a9d 0x2e9e20c804b003e) (w 0x126404782510e3e 0x117c5914251892a 0x2ea64398869070a 0x184c308809508a9))) (q (q (w 0x106402583de88ab 0x2eb6212851c9757 0x1d825abc0df16ad 0x10fc5a94baf8d46) (w 0x2ec658a868096a7 0x3da5d9c62b172d 0xc9c0f04bb58506 0xc841834bb78612)) (q (w 0x1e9e3d385189773 0x94424a8477130d 0x1d0c50689d512ea 0xe3c21285170e7e) (w 0x2ef61d184a69777 0xc1c5dfc28104cd 0x44c1834bc18612 0x12525e2c1dd1787))))) (q (q (q (q (w 0x29c41c4bc7871e 0x2f261c784989073 0x2f2e18281f30f89 0x2f3618e81d7060d) (w 0x108621085bd0bf1 0xa9a5e7c3f109d9 0xc9c57b4bd184be 0x2f56314866e97a7)) (q (w 0x1c265d5870913d9 0xd5a3afc75f0ae9 0x2cc428d4bd7859a 0x29b25ecc5010626) (w 0x13ac276843f079a 0xaac13f826894db 0x3640cc8bdb855a 0x1324262838497bb))) (q (q (w 0x2f8606f8bbc97bf 0x19ba5f1c6530ce1 0x1a425f2c64b058e 0x1a3a5f3c5cd064e) (w 0x99a5f4c64b0646 0x2fae18183070146 0x14ba5f6c5a10d0a 0x1a843864bef8bc6)) (q (w 0x1a7436881cc97e3 0x2e7639f8b9c97e7 0x17e25fac25d0559 0x1d14353867d156e) (w 0x194a55bc74113c2 0x10fc5ba4bf78516 0x15ec59f4b7589ba 0x2fee0bc865297f3)))) (q (q (q (w 0x2f44304bfd8b12 0xf342d64bff8fc2 0x282e2238a0a9803 0x300e28c89c309bd) (w 0x1882602c44d178d 0x16c458e45c78b8e 0x8043474b1d884a 0x28344e08b98980f)) (q (w 0x18ec1b685749733 0x104420584e89813 0x302e28282988817 0x2f7a606c9bf0ed5) (w 0xc12205c4610816 0x10945d54c0f84be 0x1d3c2ed86f510f2 0x1c6c3ac85490a4e))) (q (q (w 0x21d41c784950e56 0x2ea421f83f70bc6 0x21bc305858f1646 0x2dee2128b7a8deb) (w 0x2ea6321825b0c45 0x302a608c7590a91 0x2dca205cbdf0816 0x2fc41ef4c0b871e)) (q (w 0x12c00f836f088a 0x27544b48251092a 0x145c4e6873f141a 0xca42874445884a) (w 0x2fc631f82990d1a 0x2f4a609c5d10d19 0x1e8430f4bd3850e 0x305618e83568f43)))))) (q (q (q (q (q (w 0x201260bc25f1689 0x6fc2c44c198296 0xdec3248abc9837 0x16042bb8a24983b) (w 0x30862e6868c983f 0x146a5b6c4b516d9 0x144c2fe4c238866 0x26064c08518984b)) (q (w 0x2bda613c43f0951 0x143a614c32f0656 0xe1c2a44c2b86f6 0x1d843c88c08985b) (w 0x17f40d681eb0d46 0x2a7213cc2790bf2 0x2cc5a74c098812 0x30be2f28876969f))) (q (q (w 0x30c623280d70949 0x30ce22e86410c3d 0x30d6591847f099d 0x99261bc4650949) (w 0x3241544c398502 0x30f613183089877 0x11ba36ec6dd02c1 0x170c28e4c3f88fe)) (q (w 0x310639687888b87 0x175a621c03101cd 0x144c2ff4c4586fe 0x31262198999188f) (w 0x2e82625c44d092d 0x113424a4ba1898e 0x313e4d08304989b 0x314626d8a110935)))) (q (q (q (w 0xe6623083990945 0x19c2629c245054d 0x30a41ab4c558c96 0x30a43d4868c98af) (w 0x18062c086010c0e 0x2d9457b864b0cdd 0x1d323d4c2330472 0x1c9a3b8c3d70ee2)) (q (w 0x177c43c4b6f96de 0x316e053846c98b3 0x1e3a62ec2dd0ce9 0x7f4346478f8d3e) (w 0x31862198bd898bf 0x318e185821706ad 0x1b64363807f0445 0x18cc5bb86b30716))) (q (q (w 0x209443388710c62 0x1a9c2fc85ff03da 0x127c2568b0080ff 0x1c94591886d087e) (w 0x13cc340807f10f6 0xd24412886710e2 0x10843a089e1078a 0x1d143538b7b10ee)) (q (w 0x10942b084ab0a3a 0x1bd4230886c8843 0x1a0403f887b1646 0x21bc0a588050a02) (w 0x162418581a30842 0x85c2f1835710ea 0x27845bd85ff10ee 0x14743a287410d4e))))) (q (q (q (q (w 0x12ac1a48879084a 0x1fe33583c50ac2 0x10862808b310a31 0xd5c185814b100a) (w 0x162443b81bf0b62 0x1bd643c85e90bca 0x21fc37a807f10d5 0x1fe33583c50956)) (q (w 0x278434185b116bd 0x201428085190e82 0x70c1ab830b0296 0x21e42c2858d037e) (w 0x1fc1e284ab10fe 0x111c05686ea80ff 0x194c314826b16ee 0x133426287e10cde))) (q (q (w 0x219c4388c0510da 0x21ec255887f104a 0xc3c24f8b2a8cd7 0x194c27684e9050a) (w 0x2f7c26283e10cde 0x1c221f0c87310d2 0x21b41c784950886 0x1594335886f07c2)) (q (w 0x21c42f188750ace 0x21dc2de84ab10ce 0x140443d887f0b62 0x194a1f0c42510fe) (w 0x1bd6337866b8912 0x28343a083e11831 0x17f42ff873f13aa 0x12ac28e87450d4e)))) (q (q (q (w 0x21e42128357042e 0x1c94605844487c3 0x10fc14a84c910da 0xc5c5bb80ad08fa) (w 0x1f8440285010d02 0x159c2b2814f0296 0x178c33788750c52 0x16f443b83e10c16)) (q (w 0x27842ff85fd0b62 0x1d143a087430d4e 0x21c443584250a3a 0x21fc43c882510ce) (w 0xf861ab82170956 0x554120817d0de9 0x2f5433e444586ae 0x27842f288770b62))) (q (q (w 0x201428085190e82 0x12ac43f8879088a 0x17f42d88c2e88fb 0x10cc4cc87450d4e) (w 0x21e423e82370f76 0xd5c10b84ab10fe 0x10cc612899888fb 0x8dc1188af68e13)) (q (w 0x21dc2d887090f76 0x11f433786430bca 0x85c255887f10f2 0x544120447d86ae) (w 0x102429785ad03e6 0xd5c22285150bc6 0x11162438bfb090e 0xde459184611869))))))))) (q (q (q (q (q (q (q (q (w 0x53c0a585110a2a 0x16c443b866f088a 0x1d1435385fd0b5e 0xf8421284870a3a) (w 0xd5c10b847d10d6 0x1fc255887f10f2 0x27845ea868087c3 0x11f6145866e888b)) (q (w 0xa9c15580d304d1 0x146422287409657 0x21fc0a588050a02 0x2ec2222c4ab0616) (w 0x52c4028bfb8a02 0x11141f04c0b8616 0x1324436407f80fe 0xf3c21f87251646))) (q (q (w 0x99c57f8b010c16 0x45c43a886b10de 0xc0c2f280f9165a 0x163c0eb83070bc6) (w 0x12ac412886710e2 0x1dec5b2831d05ae 0xf6c34f43e1859a 0x3ac58480a90172)) (q (w 0x11161da83b101da 0x1bfc1e880650dc1 0x2c1437f4445888a 0x2f7c2f483f710ea) (w 0x219c438887310d2 0xa6c2a385748e4b 0x3ac57a860f0766 0x1c9443680bd16da)))) (q (q (q (w 0x21ec318844510d6 0x195c412886710e2 0x27543a586e30d6e 0x278433e85f90e7e) (w 0x17f410f85010e82 0x1d1435388770b62 0x1d8421984ab1332 0x4b4080886e8767)) (q (w 0x2d404084610d3e 0x3b430f886d0172 0x11ec2968b6d01d2 0x9e431d854508ee) (w 0x5bc3c883b30c16 0x19f410f83170d46 0x21dc2d885fd0d06 0x270435389e107c2))) (q (q (w 0x1d0435b86bd13aa 0x14043a5873f0e8a 0x1eec40284331332 0x21c443481510296) (w 0x195c255882510ce 0x2d940f28669055e 0xb3443082df0fc2 0x1fe43f887900fe)) (q (w 0x158c13ccc470a39 0x178c4358875084a 0x26421d9c4ab0bca 0x10bc2b886350632) (w 0x17ec33e86830856 0x1d0435389e10bfa 0x140413585190e8a 0x554118880515ee))))) (q (q (q (q (w 0x21c438487bb046e 0xf8610b882510ce 0xf842d883b310ed 0x21f42558357042e) (w 0x1d44293854887c3 0x6ac5bb86a30716 0x17d443588750cc6 0x21c41d985e50bc6)) (q (w 0x16fc255882510ce 0x25d434185b110ee 0x1d043a1896f13c2 0x18d428085190e7e) (w 0x302c402862b0c6e 0x12ac1f0830b0296 0xa4c0b043b390fa 0x149430886130896))) (q (q (w 0x1a8c34e87510db6 0xecc43c43e196ee 0x17f421288568767 0x21d42d887450d4e) (w 0xf540e6442b935a 0x116439883d58b2e 0x1a8c37686d10dfe 0x21dc18c83130d3a)) (q (w 0x21d45bb85e30d06 0x15bc31586370c6a 0x198c33085630ae2 0x1d0c51889e112ea) (w 0x140428c873f0e82 0x219c438814b100a 0x10be15784ab104a 0x111634185f50cc5)))) (q (q (q (w 0x1fc43e842f0765 0x2dda03fc87f10f2 0xf821d9c6370c6a 0xc5c18985710ade) (w 0x198432e89870632 0x18ac3408bb30cfa 0x1d044f0873f146e 0x198a1f0c74312ea)) (q (w 0x21da217c571057e 0x19436b85e307aa 0x2ae42ff43d58446 0x1a9c0a887bb0866) (w 0xd5c10b85190e8a 0x21f42b18b728897 0x17fc2d888770896 0x5443dd84330e12))) (q (q (w 0x1a9c43c8357042e 0x21fc03f85190e8a 0x21ac1c588748897 0x1372296c5e50bc6) (w 0x14b436345478206 0x10cc1d9856f006a 0x5443f087bb085e 0x21dc338887d029e)) (q (w 0x302c34186290b62 0x27844ba844b0616 0x14643a287410e86 0x21e4412886710e2) (w 0x21b2225c87f00fe 0x15842ff452d896a 0x146c3a286750d4e 0x85c0a887bb0866)))))) (q (q (q (q (q (w 0x2ddc18b86808c1f 0x17fc2fe85710cb2 0x1d143a086a713c2 0x20143dd84330a36) (w 0x130c3f0815302ae 0x183c43e84bb097e 0x219c4388357042e 0x2df4340460f904a)) (q (w 0x10cc0a887ba8c63 0x1eb44df851b0d8f 0x183e307830b0c62 0x183c43e84c3147d) (w 0x21fc03f88790896 0x183e2808c188897 0x21da225c87f0896 0x158c43a85e30856))) (q (q (w 0x10ae3a189750cc6 0x10ac4f089750889 0x21ba222c7410e86 0x3e4596811b16ea) (w 0x18c62d88877179a 0x2c041bc843f0529 0x99c43785e300da 0x2cb408d81170406)) (q (w 0x2f340eb830301f2 0xd542d785b110ee 0xb5c5b2877b06a2 0x2adc166814b02a2) (w 0x5443dd84330a36 0x21b43188ab6852b 0x1cfc4e08295096a 0x5443dd84330a36)))) (q (q (q (w 0x1dec5b282df0fc2 0x1b4422c83d4852b 0x21d43a886ff0db2 0x18d435186b30d3a) (w 0x17d42b1856f0bee 0xc5c3318661035a 0x25d40f5831307c2 0x1d0c21588051462)) (q (w 0x11140a5873f0e8a 0x209443388710a32 0xabc1a4887f10f2 0x112c43c829510fa) (w 0x21fc307887f00fe 0x21f4307829483d7 0x53c3f081eb0986 0x1fc43f88790896))) (q (q (w 0x9c050816480ff 0xa5606d814483d7 0x129a1eac5010dd1 0x764183442b8742) (w 0x112e15e889a888b 0xc222fbc0cb0fc5 0x1d4430463183b6 0x201c087888c8da3)) (q (w 0x277426185f68e4b 0x13cc39245f79136 0x77418447258a02 0x215e08f84ee8ec3) (w 0x28fe18382810611 0x224400b80131055 0x2c8e27a8b009573 0x187a55cc00d1571))))) (q (q (q (q (w 0x19725b9c48908fe 0x3040a2465d8c56 0x11345094b758232 0x11fc56d4a13989a) (w 0x28f64ea8a3c95b7 0x136a5bec4271611 0x3012605c5191386 0x125242ac44d10aa)) (q (w 0xc0a60cc4e11422 0x45c4154c2584b6 0xdec2694c358236 0x1d3412844d189a2) (w 0x1d0a269c9d5141a 0x319601a851d076e 0xc1255cc8911571 0x262c2a64c6784c6))) (q (q (w 0x262e15e85630cc6 0x52c28d8501100d 0x96c321862098d3 0x31b603a888898d7) (w 0x17fc2b188930bd2 0x10cc10d87450d4e 0x5443de889b1332 0x31b2637c33f1106)) (q (w 0x1ef463788970bbe 0x31be19f888302a2 0x31c6181811b03c1 0x31ce18e831b1571) (w 0x31d618380a30605 0x3d607a81c10085 0x2a2263bc9db09d5 0x2af2503c433140e)))) (q (q (q (w 0x1842556caad17fa 0xa1413347838f06 0x31e62d785fc97fb 0x31ee25181eb094d) (w 0x2a92203c4070871 0xa0419c4c7d81aa 0xc22640c1f918ff 0x30fc2534c838546)) (q (w 0x321e1d08aa9190b 0x992644c09f02d1 0x322e313861f050a 0x3236169835502b1) (w 0x12a425283bb0751 0x324610b8214991f 0x189a649c4610c4d 0x3256230861f050a))) (q (q (w 0x118464a82650c4d 0x326607984d4992f 0x147a64dc1d91781 0x4f40374c9d8986) (w 0x4f60ca82aa80df 0x327e06d80d51089 0xe84554847f094d 0xc2418d82669943)) (q (w 0xb0c1344ca3860e 0xe12652c2ad0556 0x9a4154439b8736 0x28940bc81b5194f) (w 0x127455e4ca997b6 0x2c6e58d8a969957 0x1a3c34684110a1d 0x32be31082fb195b))))))) (q (q (q (q (q (q (w 0x24fa658c21b0f7d 0xae464e4cb39452 0x32d62d785ac993b 0x26b626182bd1359) (w 0x14d61b08535148d 0x129a65bc2331829 0x1d2265cc3c5077a 0xd441714cbb8b4e)) (q (w 0x32f63388ae1050e 0x185a65fc68717ed 0x1a32519c59b1466 0xc1c18285a10e46) (w 0x18b431789909983 0x161665c85849987 0x29c2662c4d50949 0x18fc30f4a718232))) (q (q (w 0x36406989ba998f 0x2ede5db83049993 0x2634236848109d9 0x2400880e09997) (w 0x1a340fe85d6999b 0x3646444ccf86ae 0x19fa668c2ab054e 0xa7c0a247978f2e)) (q (w 0xe1422f8c7699a7 0x140c5b58c7688bf 0xad25b5ca7f06f6 0x28940bc81770366) (w 0xad615482a701b2 0x19fa66ac0c90289 0x18c5234cd78b62 0x2a40974a4780be)))) (q (q (q (w 0x148c3094cd981fa 0x337631f8b0299b7 0xa042d682f904c9 0x172c345868d0812) (w 0x138c17c85ac99bf 0x29d2271c68b0d1a 0xbec27646898d12 0x167c2d086890d1e)) (q (w 0x1e8433789b109c6 0xd9c1c28bdf078a 0x188430f80a719be 0x2fc22cfcb730c7e) (w 0x6042a0826509c6 0x29c66f8b730b3e 0x138e31f86210c3e 0x1e6c2e683270d19))) (q (q (w 0x19b44d8827f0a7e 0x29c271867115c2 0x18fc310861f06ce 0x167e21287c689c7) (w 0x17fa344c3a50059 0x280c4414a758852 0x10945a34a0392fa 0x222c1a2886c968f)) (q (w 0x21d41a2889299bf 0x21ac1a2888899c3 0x33961a2887899c7 0xb8a673c5010a31) (w 0x47c1834ce98196 0x2c7c352871899d7 0x2cd426f46a5871e 0x1a7c36a4ced89ea))))) (q (q (q (q (w 0x3437e46d5839a 0x32677c93b0026 0x1e6a678c229044a 0x78a679c229044a) (w 0x344174cf583ea 0xc2267bc8ad0026 0xd044174cf9823e 0xd044464cfb9056)) (q (w 0xd144bb4cfd9152 0x67e2f5819e92ef 0x12cc5804cff842a 0x340e2f68aec9a03) (w 0x33da682c44d1601 0xf5c6764d07802e 0x13e4348889c9a13 0x46c1834d0b89e2))) (q (q (w 0x1394240846e9a1b 0x13e45b38a889a1f 0x12343284b67862a 0x2b1c5444d118d1a) (w 0x294432f4ac787ae 0x1e5e3cb865e94a3 0x34689c0171391 0x345646381cf03b2)) (q (w 0x231c00680131a25 0x64c06682ac9a27 0x16c42b187969a2f 0x188442889a48f2f) (w 0xd0c10a8864934b 0x34660648acd113e 0x184c51b87a507a9 0x32418582ad048a)))) (q (q (q (w 0x227c192880b0c56 0x23342f088650686 0x233c31585230f2e 0x234418588c91a32) (w 0xf5668981f903ea 0x22fc432814d1525 0x1e5c46685df0bc2 0xa744d288cf0c56)) (q (w 0x19e415782cf07aa 0xc2c2c787131192 0xf560a788d1050e 0xf5451c81470671) (w 0xf560a782870cf2 0x47c46184f3158d 0x25ec0a288cd01f2 0x81418580c70bc2))) (q (q (w 0x7d40fc889f19fe 0x280c4418d130682 0xa1c1ea82d305c2 0x10a467643d5829e) (w 0x202c1eb814d0f82 0x3e408f810d1186 0x17844bd8307119a 0xd0444f8a03040a)) (q (w 0x280c68a8a399106 0x2a4e4418341113e 0x30468cc1170289 0x26541eb88c28183) (w 0xb40a28387023e 0x158c0608167018e 0x28e446681d90b62 0x70446885e112f6)))))) (q (q (q (q (q (w 0xf5446488bd05c2 0xd0444f8a03040a 0x290a4cac14f1106 0x230c405862b09f2) (w 0x43446785b10ac6 0xc144d288cd023e 0x232433c82af0bc2 0x23441ea858f0e26)) (q (w 0x109c6764a39829e 0xb6451c4a4387ae 0xf544ca8a9304fe 0x280c4418341113e) (w 0x17844664995829e 0x1e5432f85631a37 0x18ac2918613146e 0xabc1228261119e))) (q (q (w 0x265416988d11192 0xd0c43282ad029e 0x26540648bf5113e 0x28c1564d1d829e) (w 0x348606482ac9a3f 0x202c30a84f916c1 0x47c08688cf1186 0x2ca25b0c0f9159a)) (q (w 0x137446689c10b62 0x219446185e109e6 0x227c5ed834308c2 0x23045c7843f16c2) (w 0x3e406484ab0966 0x1e5c0a38a989653 0xd0c43285e1119a 0x2b3466d88ce9533)))) (q (q (q (w 0x1e5451b8a99113e 0x33540648b290cc2 0x202c63087c09533 0x23342d88147029a) (w 0x227c1a188650bc2 0x2a6431588cf159a 0x3cc5c74a998192 0x10fc22688c11653)) (q (w 0x47c5b088cf1186 0x2d86064814f159a 0x347469082451531 0xabc4ca82d311a2) (w 0x26924cac14f1192 0x233c32b8679053a 0x269254cc14f0c56 0x233c54c82e504fe))) (q (q (w 0x1c4c0a786790c56 0x195c4ca81b50b1e 0x9fc51c889e9533 0x280c44182e50682) (w 0x195c4ca81b5029e 0x31860818a429473 0x51c0a6880b0f82 0x26064c086609a3b)) (q (w 0x2e3c27c88c10966 0xabc0a380f31016 0xc5c4c84d21829e 0x146c340856b085a) (w 0x25d439f87a50cbe 0x1cd44e084bf0976 0x51407c84dd1602 0x202c3e0843f09f2))))) (q (q (q (q (w 0xabc0a3814d1a42 0x32441888c51176 0x6d41628d1303ca 0x232454c89951472) (w 0x64c432442d829e 0x47444f89c90686 0x3245ba8145023e 0x12fe25988c08977)) (q (w 0x28e421684bb1185 0x2a4a216c995029e 0x10b446882d305b2 0x53c1ea8995036a) (w 0x45c08d89c887ab 0x10b41a1889e885b 0x15ae0ca819910ca 0x65c1a0842d113d))) (q (q (w 0x15ae2b58a031106 0x227a4cac5e9117d 0x17ac432499b9336 0x47c44f83431473) (w 0x51407c8a431186 0x202c0a687c1132a 0xf540a780ef028e 0xab41228b6087ab)) (q (w 0x2b34467862b028a 0x23444328343113e 0x26560a78a0305a6 0x1f0425384bf0a3d) (w 0x176c466814d01e6 0x230c015880b09f2 0x47c216810d1192 0x265414e83090ad6)))) (q (q (q (w 0x75c16988d1055e 0x227c16782c51a26 0x232c50188650686 0x23024cac14f07aa) (w 0x2652549c8c9071e 0x53c1ea88cb0bce 0x2a662f38a02932b 0xf5446589950192)) (q (w 0x18fc13343d5829e 0xc0a4cac3030d1a 0x34445f34b61850e 0x97c5bac3270b9a) (w 0x344c0eb83270606 0xb1416982cf113e 0x179c4328a030686 0x2f9e0a783d511a6))) (q (q (w 0x2c2a688c2ff0289 0x25bc2a54d2189ea 0x2a064ba8a809a47 0x349621f8627119d) (w 0x1cda680c44d1a01 0xc9c5f549939326 0x29f653e86509a4f 0xb3c68989b303ee)) (q (w 0xc14060826705a6 0x53c1ea88d3060e 0x22fc2f488c89a53 0x138432f83d70ac6) (w 0x1e2451b87390f2a 0x11342e88615119a 0x2e3c24688c10d22 0x18a4391865114e6)))))))) (q (q (q (q (q (q (q (w 0x34ae4688245119e 0x121c5c78d011181 0x343c2e9850f09e2 0x344c695868f0d1a) (w 0x99c16982cf11a2 0x232c1ea88d3055e 0x230c07c88cf17ce 0x17842eb4d2b829e)) (q (w 0x1a3c34681e10822 0x17840f04d2d9366 0x123434881f70bae 0x280a697cd2d06fe) (w 0x194416982e11a2a 0x34ac1818d2d1a5e 0x46c08f8117021a 0x53c1ea88d31a52))) (q (q (w 0x46c69642e197ce 0x9fc14483050606 0x53c1ea88d305c2 0xbf410a42e197ce) (w 0xb3c10a8a029a53 0xc9c68981bb036a 0xb8414383d511a6 0x31c4e44d2b829e)) (q (w 0x34ac0ec80c1028a 0xb3c0da8a031a52 0xa1c1938d130376 0x53c1ea88d305c2) (w 0x814521897a85c3 0x11aa694c14d0f82 0x2b9442880f3094e 0x2b342b5802b0e26)))) (q (q (q (w 0x202c6948a0304be 0x45c08680c71186 0x27f407c842d023e 0x53c5f388cb05c2) (w 0x1394603868a85c3 0x12cc4c14c078e46 0x2e3c31488c10cbe 0x2f6c1568c070c3e)) (q (w 0x230c21481190976 0x5340798d1d0f82 0x232c1ea88d3055e 0x1c84064897b17ce) (w 0xb141678d13117a 0x23242f088cd0ac6 0x23441a188650bd6 0x227c1a0888305a6))) (q (q (w 0x3240a2814f05c2 0xb8444f83411106 0x109c48242e1829e 0x26fc1a6851b0442) (w 0x1a043d787ad0de6 0x1f4c315879687ab 0x1f5c3ec87d50fa2 0x13b443744bb8fb6)) (q (w 0x2d823d7c4f109ea 0x17b4444498384fe 0x76c44a8a4316c3 0x25f40a687bd01f2) (w 0x47c446810d100e 0xcf44fe833b1102 0x260c4404be785c2 0x2f9c170833d0676))))) (q (q (q (q (w 0x6ec0da8214980f 0x16bc4ca889c9a3b 0xd342fe830b062a 0x1d2c3a286f30d4e) (w 0x225c11084330a36 0x301c68e82e50bc2 0x5343de84f517ce 0x45c086888d100e)) (q (w 0xabc4be8881023e 0xb8419e833b029e 0x29f432742e593fa 0xc54213890a8c9f) (w 0x1bcc39f834d0a36 0x24124bec73b1382 0x24724cac4270866 0xc544b0895f1a02))) (q (q (w 0x146c3a586f3069a 0x137421f8b8f132a 0xc5425d497d92fa 0x2bca25dc97d0fb6) (w 0x16c42b1897d8866 0x207440d87b50c56 0x208c40f88211032 0x13d441144bb8976)) (q (w 0x12ee25d8a7d89e6 0xc54280862b07a9 0x24ac40a87cb1252 0x193c34684bb125a) (w 0x32407c811f159a 0x18a434988b887ab 0x146c32f831509e2 0x1bcc4df8975069a)))) (q (q (q (w 0x17fc3bf877d0eee 0x1efc40485630866 0xf5445b88b3115e 0x7f4113814701e6) (w 0x17ac2f6821703f2 0x64c2f082150bce 0x27f4170833b055e 0xf5617282d3058a)) (q (w 0x1efc4048a431151 0x47425dc8b1114a 0x12ea349c0f90236 0x12ee07c81170232) (w 0x1c1c4178a4313f5 0x12ec00d870f107a 0x53425dc0f90d26 0x1a4e2f385ed028e))) (q (q (w 0x10cc27a8b0b0bfd 0x1efc40488a90ac6 0x46445b88b3115e 0x42619d81170212) (w 0x17fc4048d211151 0x158c219810b023a 0x22cc45787bf105e 0x426084833b116e)) (q (w 0xb8419d83d50d25 0x27045ce43d593fa 0x2a04311477789ba 0x146443d874304be) (w 0x2ca44368a2f089a 0xb4c43e82af087e 0xb943a3886f09ea 0x27f44cf810d100a)))))) (q (q (q (q (q (w 0x21aa3bfc2e1067e 0x1ddc2558a2f0856 0x201427a877f1602 0x46c08b810d143e) (w 0xf543a3899f10de 0x27f407c82e1067e 0xf5617280c905a6 0x64c10a85e10485)) (q (w 0x53467b811b1442 0xb3c1628b29014a 0x22b400b442b8192 0x13d46804777822e) (w 0x24fc40b89211276 0x3240c9800d159a 0x27e4540c33f15ee 0x47c086842b1082))) (q (q (w 0x2bdc3bb8cf70236 0xcec0a783d50306 0x27f407c82e1067e 0x32416782d3058a) (w 0x43454043d585ca 0x21040b38cf7023e 0x3e419d81830eee 0x28bc580442b80ae)) (q (w 0x21bc07c877f09ea 0xcfc0868805023e 0xb3c1ea842b039e 0x27f417282c505a6) (w 0x134c39f477785c2 0x10a428e880909fa 0x51c3df838f0a3e 0x53445788a50966)))) (q (q (q (w 0x22cc2f585ed0c16 0x64c45885e117b6 0x22dc4cf88a703a6 0x2c3bb88a1105a) (w 0x10ac064833b055e 0xb9416282d3059e 0x74e1ea82e113fa 0x27f40e98693133d)) (q (w 0x287a349c2e10676 0x74c3498117039e 0xb14170833f0856 0x15c17282cf05a6) (w 0x31ea0e9c9fd07aa 0x59c156802b01e6 0x280402b811705fe 0x118409240f38192))) (q (q (w 0x345c13481471652 0x2ca2215c2c50016 0x267c2158a21014a 0xf5402b81d301e6) (w 0xb844fe82e50192 0xb862f683a883a7 0xeec05182ad032a 0x288405284a9094a)) (q (w 0x167c28e42e581ba 0x86c38443d59332 0x15762ae8ac28857 0x12a405182ad05ca) (w 0xb9606e8a21014a 0x3744cf856b1585 0x1a4e39086208b3f 0x10fc3bbc4ab1645))))) (q (q (q (q (w 0x344a3bfc8c31016 0x130c11388d1058e 0xee40ac8b23010e 0x1dfc25380250752) (w 0x74c3f3880b1186 0x474028810b01f2 0x323c21f81b505ca 0x37414e859f032a)) (q (w 0x89c1638cf68eff 0x5642618087116e 0x20240e987e51646 0x129c01283a90772) (w 0x42c00880f903a6 0x323c21f81b500a2 0x37414e859f032a 0x4743bf833b1152))) (q (q (w 0x2024454877705ca 0x323c21f877f0676 0xb9408e810b01f2 0xa742cf819501ba) (w 0x9614e859f0bda 0x129c4d782e11449 0x11fc26a42e1934e 0x2d1a170c9a705c2)) (q (w 0x2074408859f8ac6 0x248a3bbc8211032 0x24ac47d89270b3e 0x17842cfc7771646) (w 0x20123bfc0f9032a 0x12ec1a1886f1646 0x16bc3bf8ac30bc6 0x13541be80130406)))) (q (q (q (w 0x12ac24e847f083a 0x474028810b01f2 0x6d4170843f053a 0x74c06e805700b2) (w 0x26be2618b2285c3 0x1f9440488a9116e 0x157425349f98686 0x109448449fd81ba)) (q (w 0x1cfc2a6851b0ac6 0x137439b89c10eb2 0x208426187dc9503 0x2a0627a8a8095e7) (w 0x2c2e49584c30fe1 0x25cc540caf31502 0x80c2d7877f12e2 0x17841d4837d0026))) (q (q (w 0xe1c4fe81950bda 0x74c21f82e1094e 0x144085805701f2 0xa740da8185023a) (w 0x5441aa82c3059a 0x374172802506a2 0xb862f68c8e804b 0x15743bfc0dd032a)) (q (w 0x37414e80250952 0x1eec5218876804b 0x1576437880510d6 0x3e42f184bb0686) (w 0x266e4cf899a93fb 0x21bc40289af0fc1 0x10fc4fc89af90fa 0x3e40e989fd191e))))))) (q (q (q (q (q (w 0x544166811d0216 0x27e606e82e51336 0xf4c31a86370f45 0x137c33086631172) (w 0x22cc4e089750ba2 0x146428f873f0e86 0x130c27a81e50406 0x1efc45b8cf71162)) (q (w 0x1f9440488a9115e 0xabc45088ab105a 0x147c62c463583a6 0x1eec43a84f50986) (w 0x21f443788050fc2 0x17a42f286350686 0xd540a8835113f2 0xabc4cd82cd0592))) (q (q (w 0x42c02b80f903a6 0xb94008811d00a2 0x37401282ad04fe 0x18d6113815880a3) (w 0x22e24fcc3551a26 0x7e40fe868d16ce 0x22a467b88b11166 0x186c4fc833b1012)) (q (w 0x17842f68217191e 0x34742f382150bd6 0xab45ed827f00a2 0x15c085811d004a) (w 0x74c15782e50022 0x10a457e402581ba 0xb9665c858a80a3 0x1f8426181031645)))) (q (q (q (w 0xd0c43e886f100a 0x27f62198afc93f3 0x1632012c0251345 0x157c0e18cb90bba) (w 0x2d5c1d182ad0c3a 0x2c06e8bdd0332 0x64c13f82ac8b1b 0x2ca60e9899b05da)) (q (w 0x177c5b3c0751149 0x22cc2f08863173b 0x2ca40a887bf13fa 0x74c3f280dd055e) (w 0x942c688af116e 0x8542f381e297bb 0xb240dd81b51336 0x13525f3c00902ee))) (q (q (w 0x12942548489073a 0x49439084610c3e 0x2c0048a01028a 0x10fc23089f8980f) (w 0x4941e6874898b3 0x5142138b0909aa 0x12a44358387073a 0x130c62c84a51552)) (q (w 0x301c43e87e10f76 0x2f740a581510686 0x2ca4652800903a6 0x9400580dd17ce) (w 0x21d44fe88788e93 0x301e43e87e10f76 0x21ac43f842717b1 0x18242ef868f0b5e))))) (q (q (q (q (w 0x1eec60384e514e6 0xd0c4fc8c59100a 0xd540a8835112f2 0x10fc23f8bdd0296) (w 0xac54d8c7b028a 0x2ca416187490326 0x74c157858d05ca 0x2f9c00480dd1402)) (q (w 0x132407a458d804a 0x32aa3a4c4a7005a 0x10f44cb49f98c36 0x78c1fa817f03ee) (w 0x179c39085ed1866 0x265a5eec2150bc2 0x179c3908c3307ea 0x90c21e817f03fa))) (q (q (w 0x4d41ce824397ba 0x5643a48139021e 0x265e0a280091402 0x329625286690c3d) (w 0x11840928149132d 0x17842f68721194a 0x266c0c98bdb028a 0x2c5f3858d059a)) (q (w 0x37450080250012 0x6ec5ee402583a6 0x4d40a581490486 0xe740a281250272) (w 0xd5417141358012 0x51402b8d1d042a 0x19a4253813519f6 0x17842f686930512)))) (q (q (w 0x4d601289b103a6 0x118425286690c45 0x4d601289b1026a 0x267444f83411105) (w 0xc4c3928a068487 0x225444e88070f7a 0x1cfa2c6c341112e 0x266429185b10ec6)) (q (w 0x22cc45888b9116a 0x34b42c688af0f7e 0x5441a882150392 0x240a2810f06aa) (w 0x17ac0128243191e 0x12742f685e70bc2 0x392c4ab0cd2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,118209983750327),(28,7822338328240803946633),(40,36574175471417386980286481),(55,995407679378817165),(63,1135039060446134318),(75,130869245464505973024653331),(96,12550611091),(103,68916704736828746720551047),(121,64986662719836433367130265),(122,977391082718494857),(132,5030631862444568762444583470112816),(154,41377150526712050558030899224310366354),(158,1040432681274695830),(173,80273610948643),(176,11289668611578937106450),(178,873790146729820294),(179,873792345753075846),(180,873796743799586950),(181,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(196,10846928735012546469894),(205,1035929631336022183),(206,69520355895311878990446726),(207,819751350724518022),(208,1035927981531652230),(212,487301465229079083184048208329127470645254),(230,10994520702001000833034),(233,1515673),(239,1053944579064430763),(240,1053937981860438154),(241,1053944578930204810),(245,950366185211486346),(248,129359047465727611898249228),(289,12886425782),(296,3813882065134267505692918882532686877061300258),(306,837769598330101906),(307,1089971177462849682),(308,1089973376486105234),(316,508963938403745840),(318,129359342613637189834522644),(321,116560246309013),(330,14429667463),(332,1139547611231781084),(345,1116976274834137143),(346,5111736730875826035725387250909340),(362,7121285487298574753916),(365,27649605712),(368,8486470663286744596614),(370,9150634525731381903510),(371,1116998273120780440),(373,1116994424628682904),(390,1134992872366907451),(391,120408201453623),(419,1751935443311968302),(423,8412584596255769239727),(440,14794739153262386675778),(459,12027736550504451858438),(460,8966104026902922125513),(461,69823878766432928203858114),(463,1040450275608510671),(466,1035945575865450695),(467,977398780709625990),(468,1035941177416278150),(469,1035945575865442438),(473,20771641895413477735266988153133924386),(475,127243279833567804797796360),(490,1585380328196677720),(495,12175328519691929477130),(496,480499473734255572127530993747382554083357),(498,133602676686913),(502,1053962173398221003),(503,981897982156300426),(504,1053955576194228362),(505,1053962173263995018),(506,1053962173398212746),(509,1504253408134668358),(511,7261830577983853547571568783458310),(514,126941195970631135958482956),(515,941365585442832528),(517,626472924476817990714052501698),(525,972895731106570443),(528,563009332955283485),(533,508966137426731025),(534,864793943195304000),(535,13872496541112807530521),(546,846779546028163211),(549,9150404751430072582169),(554,916177787583101432530488442964),(555,12470512451469747757074),(556,194621209362531),(559,626471110534645705914879328410),(564,1089990970954121427),(565,981902380739747986),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(574,1121523863249158325),(598,1228827),(605,70729761208660938741301306),(607,963875881494454336),(611,8412692696941886718105),(616,136354006220952),(617,4605259070036403376382635194481843891018940450),(625,9335174031210683580598),(648,138553297944732),(649,3023201),(655,36574175471424535953604625),(658,194620672491619),(659,194621209395299),(660,1117010361103884343),(662,963865983741968409),(663,16242229475),(664,133056612294850),(666,245127845437653925773738852358),(675,12765561280206010277917),(686,579421832443569236417880375322),(693,1040437078247301184),(698,13282196222757367775272),(706,9150666052579047956630),(707,1117024664621465768),(708,1080992019110232232),(709,1117020816129196200),(710,5111761502067953694312059586150459),(719,41210936217155580590124869242357170202),(737,544999333566283856),(739,75264598406563314047271062),(740,13208413754460270772294),(746,1135039063399415980),(747,1080994218401956012),(748,1135037413930401964),(763,1116992773280178230),(768,76473745654669618911232046),(775,869290393983492142),(792,1058448728716075162),(794,7084346957657390940312),(797,13724918087124272185396),(798,13724936101522781667380),(807,9150688575525389566132),(808,1117027414004367540),(809,1135041812513849524),(810,1135043461982617780),(814,13872514559911175979096),(821,1135041812513890484),(836,569517103203583678677785837703),(841,1099011912761753775),(842,14351864145614343323654),(843,188572418900048),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,34155991790799201449361446),(851,3481969),(852,28790456400),(853,3547451),(854,37782916774058281973399612),(856,3547409),(857,14499591230488700059682),(859,3547417),(862,3547421),(863,14647165183078376472610),(864,14794739135668052885538),(865,1801475039213043758),(866,14499591248083033849922),(867,869290393178087470),(868,1860035030454681622),(869,3186983),(871,6973711528656282279982),(872,819750794995089425),(874,1338782648789837784812605715595270),(875,128452353245149422426865676),(877,3186995),(878,14757656497436332810258),(879,11326598117525976858630),(880,126034501605920164077453324),(881,3547447),(883,1418702609883955260),(884,14020088512500852293692),(885,126034796753829742013726740),(886,3187043),(887,80273610948675),(889,3547457),(890,76171514204269013099806900),(891,2028448957264014187361744988487686),(892,14942313105852063088706),(893,1035908187906162790),(894,1089951383434608754),(895,15052993570294320398402),(898,1080944184179867760),(899,702641815480746012),(900,508966137426739217),(901,1116972981198831736),(903,1053922586415644778),(904,125903880405126),(905,15705358563),(906,118209178165313),(909,3481935),(912,15235301551),(913,136355885244595),(914,338961451042512237478547573248270674477206),(916,23019094104),(918,3514711),(920,13356005721448725102666),(921,3416411),(924,3514715),(926,136355885326525),(931,120408201453633),(932,616559126632667573607482916999),(934,100949254004974105169363023),(937,106115221553213),(939,2941271),(940,3481959),(943,2434149150677748508063339809095720),(944,1058448728715903115),(946,3416427),(948,32342381650910976496189482),(952,264950301641537240492568870991),(955,614090803521155595299235495964),(956,24763891792),(957,1121498574213201966),(959,7933045808233914359942),(960,3121523),(961,1616856045618741330),(962,3039595),(967,13761568335255637671942),(969,968376186144219182),(971,309521584107542001946609549368),(972,1585329197416120399),(973,68915929865480813025755282),(976,9003105606939157643476),(977,20106703344301110340738612848971055138),(979,414379550068850710),(980,626472924403049014521387925550),(983,7453268316782458159133),(984,106115422896285),(988,8486331036855090684078),(994,1053937981860438171),(1007,684627416971264024),(1025,1035943925054292115),(1043,63143380714055553733164956448631521340),(1045,819735405792378934),(1047,837749804301860922),(1049,968379483135492160),(1050,73450877460088965743984778),(1051,8633918497494601515146),(1052,1053958323832209555),(1054,927821796849270862),(1056,963869287847886934),(1058,981864992377716826),(1060,990912328303329419),(1062,133605831188693),(1064,133605831123122),(1066,284757342233196325944452268058),(1067,120410617757883),(1069,127005270868014),(1071,1135006073687965820),(1201,1094495120471548102),(1202,13429788191944845393964),(1203,864786795631353905),(1204,1504264403250921542),(1205,196819561537603),(1206,196819561537571),(1207,3383655),(1208,1117019161626460249),(1209,1117024659184681049),(1210,3449209),(1211,12483674167),(1212,1117012018828288152),(1213,105558351282222),(1214,37783212016548400826384401),(1215,1657386792527921231),(1216,544999332760977464),(1217,102816753819818),(1218,544999332492476472),(1219,13872496542763753201752),(1220,1049444828667314345),(1221,299615645461891774238419107865),(1222,986403780672577675),(1223,1080990364070625361),(1224,2028448957264014187371642338213922),(1225,1562805702123634726),(1226,131955220422673),(1228,193521630511121),(1229,12886425774),(1230,12483739713),(1231,12483674177),(1232,8965991420966902775942),(1233,14429905050),(1234,9298276039463032791218),(1235,118211527385238),(1236,869295345343209638),(1237,36574175493949131160223792),(1238,309521583996834513705014525977),(1239,614084152362887196401167876122),(1240,837771247731761298),(1241,139104596893867),(1242,851266649557827642),(1243,1139547611231617208),(1244,3121505),(1245,963850593868234838),(1246,4464634533977390506009),(1247,3514721),(1248,3383643),(1249,2892123),(1250,3121499),(1251,1134987379708313724),(1252,864771402066083904),(1253,8080588240571584856128),(1254,3394597274163891191830),(1255,14765744323),(1256,16980418780),(1257,3449175),(1258,3383639),(1259,2810191),(1260,9150283194377475915866),(1261,9335079443522806939842),(1262,1117010367546597430),(1263,2892119),(1264,3416445),(1265,9187573042176412975271),(1266,64684652643872754857623598),(1267,7084297404314104045593),(1268,103366643826845),(1269,9298028306845622304814),(1270,14315123807345938333762),(1271,869297544769192109),(1272,16980418748),(1273,133606032556210),(1274,1139516821147631770),(1275,14698373270),(1276,41377150588619934404338074605753786547),(1277,102814740168794),(1278,4464621029224211488785),(1279,12550586507),(1280,14430003350),(1281,12886393006),(1282,864791193812287622),(1283,37783101309053563637825553),(1284,1139547611231699122),(1285,2332724719933924086383570313297926),(1286,3383631),(1287,2892111),(1288,2842967),(1289,34760011924706101771681818),(1290,1139547611231748312),(1291,990912328639307915),(1292,8929260079443331440723),(1293,9297942725251046023214),(1294,13208413754460270542886),(1295,783706608773414958),(1296,7932924192900087103622),(1297,16309330130),(1298,1035923583082487942),(1299,869297544702107818),(1300,16711983288),(1301,842274297670189203),(1302,842274297670213779),(1303,1117010367009726510),(1304,3383659),(1305,7505387888133931411227947395596330),(1306,3449203),(1307,3383667),(1308,127006478434350),(1309,3039601),(1310,1544801199621603384),(1311,102816485294234),(1312,102816753819802),(1313,3948013102772590428177),(1314,3122240455364105195389349438561857214248787978),(1315,16616688715103144019930474951534026758),(1316,1693419988129865753),(1317,102816283836477),(1318,3416435),(1319,1670901989993283640),(1320,36574286205938771480215602),(1321,1612380482732572742),(1322,34760417784597621097512998),(1323,869297544769151147),(1324,3121521),(1325,1135028616293875868),(1326,120960977617083),(1327,1711436585662636061),(1328,14429667475),(1329,1261591),(1330,12282183827),(1331,1711436585663037469),(1332,1657386792259018769),(1333,13872496541113814548536),(1334,7505387898412236316570225952514146),(1335,1657386792259026961),(1336,14698569875),(1337,1117027414004408500),(1338,13577312602188029493265),(1339,3481963),(1340,1103514963975757970),(1341,869298094457880745),(1342,138548934844507),(1343,14698438810),(1344,2765589165072537651618250413915106381238943770),(1345,9298086821201158496334),(1346,1139544860908855483),(1347,1657454966879428688),(1348,14020088508102268911676),(1349,950360688727310483),(1350,9298023766407791861824),(1351,9150449786876590481433),(1352,12013715603),(1353,8486466149785069477952),(1354,1094495120404332698),(1355,13577366650333239574576),(1356,15772156086),(1357,118211594215559),(1358,8412710712439907877058),(1359,936862535503896711),(1360,119311441748122),(1361,972895728220422279),(1362,14698070163),(1363,2028466291749516060052333485178886),(1364,968389382498336903),(1365,9150449853405299318936),(1366,5111783787408652626005325860470984),(1367,13872496542762007986201),(1368,851277098341736614),(1369,103915594293414),(1370,9002983991055238496320),(1371,874060931337305936670510252112),(1372,819754099772031030),(1373,7084382990303103352984),(1374,75264635363109006095352008),(1375,1035929630799093894),(1376,69519986937908557633470598),(1377,8486326530506415587462),(1378,129204294123566),(1379,309519165923766794971609792538),(1380,124806851911818),(1381,9298280542513307254996),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1385,869297544030929050),(1386,139104060383445),(1387,9039899997201130422428),(1388,1094495120471548054),(1389,981904030141407383),(1390,1094498968963555482),(1391,1121530462063894697),(1392,136905573990569),(1393,120410617782426),(1394,1094498968359362743),(1395,828762948898046099),(1396,84629271881429188815798289),(1397,133602608963667),(1398,70730278001252019864174786),(1399,1040432681274491015),(1400,120409141239986),(1401,1116978479696125980),(1402,396364601333694486),(1403,810743601982406702),(1404,8855486620552901755047),(1405,134702725243050),(1406,4464621029225822355481),(1407,1558314196654440474),(1408,414381199403401242),(1409,1099011914909311159),(1410,1657386792527913033),(1411,1589814654229102662),(1412,396360752975921222),(1413,1117012564556595289),(1414,8966176068551893532811),(1415,193522167414809),(1416,1035925232752582790),(1417,616566683599825468032359530663),(1418,25569230936),(1419,134156727500883),(1420,74961333870937287085834423),(1421,37783101309053563637989424),(1422,37783101309060160976257103),(1423,12322934004626561294410),(1424,986383986308726830),(1425,409875950105501722),(1426,76171477315282266889027794),(1427,1612380482799722594),(1428,614076294787912180517957714055),(1429,8929061902373466046630),(1430,9187464938742254624814),(1431,118761685926023),(1432,1589839395187032124),(1433,1085473625686343849),(1434,23287529552),(1435,69521204589670402503540930),(1436,193521630543951),(1437,508966138500841551),(1438,1121530462130938039),(1439,1121523865061089449),(1440,1657386792527716400),(1441,1103484725191131290),(1442,8486331036855090659496),(1443,508966138500808783),(1444,8043618171440365387911),(1445,133603012305043),(1446,1139540462862344379),(1447,1540347081171599447),(1448,120960977158227),(1449,133605830336595),(1450,1094492920239800467),(1451,1040449725516931207),(1452,1508769654561849426),(1453,3121511),(1454,27808651554922487624187926),(1455,127005270818862),(1456,100067302817846),(1457,309519165923766794971811274812),(1458,9187347845151943131182),(1459,927843781712404497),(1460,824254399454986286),(1461,9335079442422892560538),(1462,1540278906819895321),(1463,1544798451580813394),(1464,284758853980834210783664201807),(1465,133605831155925),(1466,76473708765686170228523181),(1467,20771479616325677961960456857401491490),(1468,1666430276203339874),(1469,13577366650333239771215),(1470,396360202884530193),(1471,1121523865061171383),(1472,103366643630131),(1473,3039579),(1474,4828247463051697865716831886419456869456289802),(1475,104580053358429769665429575),(1476,12765628834750780817487),(1477,12766097217358431739983),(1478,827042477460455760500823244872),(1479,118761685926041),(1480,9335079443521531822237),(1481,3948013107723815739462),(1482,1878069771875745884),(1483,14020088509751939129436),(1484,1022603762376592206078753235018),(1485,8929206035155875692742),(1486,1085469768670371857),(1487,8892114317697224335406),(1488,8412683683694915371161),(1489,1139544311555875029),(1490,1139544311555596466),(1491,8296332496021207130562548075782162),(1492,1121529911972421813),(1493,827043686533867342118183862342),(1494,193521630511183),(1495,13318999609771288756258),(1496,563013731270459452),(1497,114852565094406983399596124),(1498,534854176828931903333271257224),(1499,76473192009122789901680778),(1500,1139516821147566234),(1501,164715609380841480036808396924593428250658),(1502,1040450275608019079),(1503,1089975025887764626),(1504,8929066404872709161106),(1505,846779545692643467),(1506,1058449279075721355),(1507,12618036865563303231567),(1508,12618036865563303206934),(1509,70729097265498520244568235),(1510,1058452027854921882),(1511,70730278001249820706291850),(1512,1094477526137757862),(1513,76471531802160004332847150),(1514,136904768422005),(1515,1121502422705299632),(1516,563009332418404381),(1517,8929061901822569136274),(1519,9187505488733838868674),(1520,1040450275608289415),(1521,76171514204260216671240372),(1522,1139547610493149365),(1523,837771247798788231),(1524,1139547609687875765),(1525,8929070911221921120426),(1526,626471715514145429128184512692),(1527,16242270435),(1528,626472924476854018960980017339),(1529,2028384577127457100133599765872650),(1530,842273746773524627),(1531,1135041812513849533),(1532,1121523315305275561),(1533,563013731001794589),(1534,1103514961828012178),(1535,6715398552734161813527),(1536,1062978719843696715),(1537,414381199403335706),(1538,103367400792108542938767439),(1539,614090803521011477914552041518),(1540,8412710712439840768194),(1541,414381199403401290),(1542,2974049),(1543,1094478076094898330),(1544,1914087023150121030),(1545,1139544862318100653),(1546,869297544769175725),(1547,73450729886136926427529384),(1548,27506309415048039130251290),(1549,1080992019110232241),(1550,76473745650164372365574357),(1551,9187564044322335940742),(1552,1139544861915447469),(1553,193521630543889),(1554,1094478076094881962),(1555,118210788769875),(1556,9334921799940642766894),(1557,995415378108162204),(1558,1612398074985767010),(1559,113811131285550),(1560,1094493471136735379),(1561,1121529913046393045),(1562,842273196279382070),(1563,1094493471136465043),(1564,851282596369686674),(1565,101167352135833),(1566,1094477525197996179),(1567,1089990971155439762),(1568,3039575),(1569,84628054112583101765001223),(1570,1080994218402029740),(1571,1589832797848731696),(1572,508963938403483665),(1573,12618090910408166268950),(1574,12618090910408166268998),(1575,73449401725068866288173190),(1576,27808651550416138681237526),(1577,101167352037427),(1578,1139547609419415733),(1579,76471679362596847324823598),(1580,614091709662140511956793229371),(1581,1089988771796639923),(1582,1121523865061171369),(1583,1139544858761240749),(1584,3948013102774603718673),(1585,106115220611121),(1586,31435318297265438485323793),(1587,1094478076094660755),(1588,12987377122683554234422),(1589,1121529913046163637),(1590,927841582420713489),(1591,1116992769052033071),(1592,70729097265498520043225243),(1593,7121294495598012334134),(1594,103366643761299),(1595,76472970792326687394119834),(1596,1657454962584191024),(1597,7969961822627082592394),(1598,14698602643),(1599,9298023808193931870364),(1600,9298023808193931911324),(1601,6899906535768877908119),(1602,73148055835491134084399250),(1603,73148055835488931839885447),(1604,873796744135131270),(1605,8966135548799832473746),(1606,9187311815255613735056),(1607,8486470663288824971398),(1608,96218677297201),(1609,1094498968963571890),(1610,1094498968963571893),(1611,73450582456316567458594962),(1612,1117012018828214457),(1613,73146911988719982226849931),(1614,36574175471424533738758161),(1615,981902926401323098),(1616,968391031765778567),(1617,73147133372170714242826386),(1618,75264598406562216347639958),(1619,73146875104243433853862034),(1620,599232499111764944048062873734),(1622,9335151499467107565724),(1623,5132053817913626334644123978662043),(1624,6862837375892594237487),(1625,15369437304),(1626,1058470170803388525),(1627,1085473625619234989),(1628,128107534688406),(1629,8670992152169989972178),(1630,9187577545776375971992),(1631,1103514964445528253),(1632,76473708734147778764562586),(1633,20106946762926914808466907235166257186),(1634,74961333870937287085457558),(1635,1139547611231699154),(1636,963870935705796694),(1637,599229175598864247485581377675),(1638,963870386017198219),(1639,626471413208890021335142990008),(1640,873799495061913738),(1641,101717107957914),(1642,12282183833),(1643,14020088509751939129404),(1644,85837127803408787347546131),(1645,13651113095330943262770),(1646,9335174031210079281335),(1647,117659959410774),(1648,126456052432998),(1649,113261912899662),(1650,131953073193015),(1651,193522435817501),(1652,64986847187276621310918807),(1653,120409141239978),(1654,409871551522119706),(1655,8929034874177625145458),(1656,8412584591307564245127),(1657,564559297937638673671957897362),(1658,1053946229137170570),(1659,6862999537922155364410),(1660,120409074057386),(1661,837769596048064646),(1662,119859251167322),(1663,6715407572583371309190),(1664,4464630030378501595162),(1665,70730278001252019729875119),(1666,4243165518152600313882),(1667,8412553066109837049914),(1668,3948013103325701709850),(1669,71333560152741101678542877),(1670,103366643761291),(1671,1089992620019769490),(1672,102816351084694),(1673,864790096045736000),(1674,58035339234529919429312576),(1676,12550586515),(1677,105564861235264),(1678,101716571013289),(1679,824250001677009043),(1681,1860043827621675046),(1682,8338793110309358428224),(1683,76473487157030168680571050),(1686,9335151508261589835914),(1687,9335106460720444039306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872382,get4 s1872382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c68786910ca5 0x5fc39284a5157a 0x17842f381e303ee 0x8541a882d70bd6) (w 0x33ec1ce824306aa 0x1d240128145023a 0x52c02b8167024a 0x5141aa8151042a)) (q (w 0x4d60128243026a 0x1c9667b83411571 0x33ec00780db0269 0x1c94112821503a2) (w 0x9412182d705ba 0xb862f582e0826b 0x3540058145014a 0x265e27a88088ec7))) (q (q (w 0x5c55c83411159 0x4d63b1813497bb 0x2f7c2c685d30d19 0x5441a884ab0cd2) (w 0x179c0a284a70296 0x33fc013802b0bc2 0x8944438891026a 0xb5c16e83411572)) (q (w 0x4d410980250486 0x67e005819e8b1b 0x185c027824d0da9 0x28c451b85970e62) (w 0x148c45c873f0b62 0x19a445a868f1332 0x129c23084e50956 0x5142f088b3024a)))) (q (q (q (w 0x220441688a1040a 0x240f287bf06a2 0x65c457802b003a 0x22c467f8a9b087e) (w 0x67c39282130bce 0x52c16e82d702a2 0x941218355026a 0x84c67f80270b1a)) (q (w 0x90c1aa813505ba 0xd0c4404135804a 0x9409a89770ef6 0x65e5c2874a826b) (w 0x178444989fd112d 0x90c0a887bd0bd6 0x4d444d834310c2 0x941a081d30fc6))) (q (q (w 0x2e4522419f855e 0x1a8c3a88458849b 0x1d8e1eb84188b1b 0x178445789fd1165) (w 0x74c3f282af0bd6 0x22044bb8135116e 0x33fa09ac025033e 0x5443df4b859a3a)) (q (w 0x94121819f026a 0xcf40a889c8826b 0xc020cfc82b0036 0xd54171827f050e) (w 0x764655cd1d19fe 0x36c06e8143033e 0x32120cfc13503a6 0x342267bca9b0056))))) (q (q (q (q (w 0x10946764cfb884a 0x232c67d88cc9a13 0x345e461880b117e 0x225444b8315158d) (w 0x201c4468d0b113a 0x175468b833d1112 0x260c0ed85e11a5a 0x5f414482870bda)) (q (w 0x46c086811f01f2 0x342e09a819f028a 0x223444a8cfb112d 0x345c19e8889100e) (w 0x34742f681db0bc2 0x3e40e98d0b05c6 0x67c0a2810d023e 0x34243ea4d0b826a))) (q (q (w 0x17b43e385e107ae 0x1f2c3da85e70fa6 0x47c07c8d0b02a2 0x4d40cf8145021a) (w 0x1f4c113879a9a13 0x33ec49c4d0b926a 0x1e6c47f8921102e 0x17b46858159044e)) (q (w 0x8541aa85e10bce 0xab413f82ff1a3a 0x34245108a010326 0x3e408d811f021a) (w 0x4d40e9819f028a 0x1464606859a833f 0xfc2606c4f507ae 0x2982684c4ef15c6)))) (q (q (q (w 0x4d40cf8d0b822e 0x28c451b8a32833f 0x166c3c286169467 0x13b427583cd087e) (w 0x28cc39f851b09e2 0x31f40b347858a46 0x76408f8a7f052a 0xa5453081669467)) (q (w 0x348609a81d91a2f 0x254c3fb89fd129d 0xcf444a4d29928a 0x14044de4d2b9196) (w 0x17844764d31884e 0x16bc5a688f70b62 0x146c39f8a310b32 0xddc287842709ea))) (q (q (w 0x23541eb880f06ea 0x2882407c8dd0bda 0xcf44438d3381ba 0x64474880f1392) (w 0x7240cf82951a42 0x4d451981db03b2 0x272419e8c349a43 0xab269ac1171442)) (q (w 0x74c0ac4d378326 0x3269cc19f00f2 0x3d269dc2d705ba 0x3d6253802d078e) (w 0x10fc59784ab1611 0x106438b873309c2 0x27f44954d3d87ae 0x1fc449189271a76)))))) (q (q (q (q (q (w 0x34f269fc2af1242 0x27f44844d3d932a 0x1fb448089051a76 0x34a26a0c2af11fe) (w 0x350469e89351a76 0x84c07a83871a7e 0xabc2f585e10bda 0x76c0e7807903a6)) (q (w 0x3d609a8a33033e 0x3d40b3880f0e1d 0x3e40a181171a72 0x7640e4819f1a42) (w 0x3d609a8a3303b6 0x268c0a280d51409 0x3d4086814b052a 0x32aa07ac13503b2))) (q (q (w 0x203e004811b1346 0x3d468e898305c5 0x562502c1d3026a 0x3745108295021a) (w 0x203c0cf8079140a 0x28160e9813501ea 0x37451081930429 0x208c2798b009957)) (q (w 0x291c0964d219646 0x19f437c80b508f6 0x278418b816f0536 0x6b42b286bd0dc6) (w 0x2d1c3a58741140e 0x109c28e85010e12 0x248c493892d0b62 0x20543f88925111a)))) (q (q (q (w 0x348446d891f1086 0x204223dc1d3055e 0x11ea37cc8fb1646 0x34fc1c281e507ee) (w 0x32bc37c8d211242 0x91413384c90cd2 0x10fc255847f05d2 0xac63d89830606)) (q (w 0x17b439081851536 0x47c2f585e10bce 0xa5468e821501f2 0x52c0cf800f003a) (w 0x28141aa8cab06a2 0x3d40e98135101e 0x28141aa8cab170a 0x74c09a80f5101e))) (q (q (w 0x2bda07ac1351a16 0x2c020cfcd13067e 0x202a23dc86f0d9e 0xcfc407c8c31646) (w 0x10fc25384ab08f6 0x4345108a9b0056 0x3e408d811f022e 0x4d414e83090606)) (q (w 0x11ee07a8a0301ba 0x176c2d78b051199 0xf5c50588cb0b5a 0x270435384df079a) (w 0x2c8c28c873f0e8a 0x22fc46788c909ea 0x231441888c31016 0x1abc03b4a058a5e))))) (q (q (q (q (w 0x270426f83d90d36 0x13d422985190e7e 0x21ec43588051646 0x2c16433882510de) (w 0x12ac582833f1409 0x280c2528b571552 0x176c4664a05803a 0x146c29184251196)) (q (w 0x270451a873f0c2e 0x232427a84dd0e6a 0x230c40588bf119e 0x10945628876960b) (w 0x1cfc30b851b0a46 0x137439a89c1146a 0x21ec435880509ea 0x2c1419f887510de))) (q (q (w 0x11bc23f8ca117c2 0x56403c8a05087e 0x46c08f810d1442 0x2fd456689a301f2) (w 0x11ec1568245026a 0x3d450180dd03a6 0x288454d82ac88f7 0x3744d1811b05fe)) (q (w 0x3462502c0dd1a32 0x4d407a8a0301ba 0x3d44d18a02958b 0x7842d48620960b) (w 0x74c176817d0512 0x67c0eb8712970b 0x11bc5c282c70b8e 0x6d401584a708fe)))) (q (q (q (w 0xbfc51082ad0332 0x2b14582811b023e 0x280c06e847b140a 0x2d9223dc0f5026a) (w 0xb5c1668ab9068a 0x1d43de45c785ba 0x32bc03f8345158b 0x17a42ee855b0df2)) (q (w 0x11bc0b987490336 0x54416680f9022e 0x19a423f84ab087e 0x171c1b3849f093a) (w 0x46c09a80f508f6 0x66e24f8145026a 0xd9c18381d51a2d 0xd1463687bc8df3))) (q (q (w 0x75c582c55d0e93 0x2d9607c85c7059a 0x176c18189f904cd 0xe845de8b65160a) (w 0x45c2538173073a 0x1be407c81430236 0xb5c16681350336 0x54407a85c702fe)) (q (w 0x66e1b3847b06a2 0x118437cc2670609 0x4d40cd811f08c6 0x11ec1a882d7059a) (w 0x2f7c20d83f08337 0x2b8c6758bcd00b6 0x5fc08f8a7f09de 0x27e664481448837))))))) (q (q (q (q (q (q (w 0x187a5b2c363052a 0x36c334826702d6 0x2d9425484a301aa 0x4d4183830503aa) (w 0x3d42e382d7059a 0x2d960cd847b06a2 0x173c346874900fd 0x2f7c5548b050bb6)) (q (w 0x280425281730cd2 0x3e40a1811b022e 0xd440cd841b16ca 0x5fc166813502a2) (w 0x52c07a847b0b8e 0x11bc662419b88f6 0x268a20dc37906fe 0x173e06e8a210236))) (q (q (w 0x66c09a81d305d6 0x1be652086f88e93 0xd144464b0588c2 0x16c0b34b6590de) (w 0x2e1653f84ef19d6 0x2d9416482c30025 0x2c125f0c8451242 0x27ec5f08b851346)) (q (w 0x2c1623d80f5026a 0x17de1a285f718dd 0x2e1650f83451055 0x1a742e083190d05) (w 0x9ec05480310d2a 0x3a40758ae91492 0x1adc4f08975148a 0x14643a587410e86)))) (q (q (q (w 0x201443f887d0986 0x20943f088610f76 0x2cc2fb887110ce 0x52c1578a7d028a) (w 0x2e1408d804502a2 0x1d241a88b050b9e 0x3d40e9847b0336 0x1e3c31e45c1826a)) (q (w 0xdbc13d80a90062 0x291407480eb1492 0x1d2c3a186b712ea 0x21f43d784c30a32) (w 0x1f8443087bb100a 0x17dc4388867104a 0x16c30581450166 0x170433c83070df2))) (q (q (w 0x173c5c280450236 0x3d409a81d3055e 0xd440a8814b0336 0x130c637427b88f6) (w 0x17061a287e31136 0x342c13d45cf83a6 0x2e245b2427b826a 0x188421f846104be)) (q (w 0x21ac43b87130c3e 0x21ec2ee85df0bb6 0x25d433086290c56 0x146439f87431382) (w 0x21f403f85010986 0xabc3f0880510fe 0x66c07a813503a6 0x1c4a2fbc47b0296))))) (q (q (q (q (w 0x26940cc863d8b52 0x1d2612f8acd0606 0x2a6c015811f1909 0x36c00582ad060a) (w 0x2054280892c8f1f 0x1d447d47af94fa 0x18543fd4a7d8f96 0x1f6232cc4c30cb2)) (q (w 0x146c32c8909084e 0x1d6451a873f0a9a 0x1cdc39a89c10416 0x29f458084dd12e2) (w 0xe1c14a80f90f5e 0x11bc23f8bbd094e 0x914005815103a6 0x173c06d87490f1e))) (q (q (w 0x9ec0cd814b0bee 0x10fc09a847b06a2 0x1e3e08f82948cb3 0x196609a827b0cb2) (w 0x20844a98a430fb1 0x1d43e94b059212 0x2a0c4834b8587ae 0x2a0e5828661170a)) (q (w 0x242448583e11209 0x2e1641d88fd120e 0x18bc42e87a31299 0x25223d1c5370c56) (w 0x1fec4ab87d713fa 0xabc33186610f46 0x10ac3ec47a383a6 0x2e141e787a312b2)))) (q (q (q (w 0x137c54185db0eee 0x80c4e089750b5e 0x1cfc3a1835f03ca 0x1b428c8b01001a) (w 0x3e453e838308e6 0xc1c26a841b0f5e 0x2d5c25583bb19d6 0x19645978a050952)) (q (w 0x5441aa81d3055e 0xb0c164800b0012 0x52c2fb85cf0e92 0x11ec1a8827b01b6) (w 0x1f62036c1350336 0x18ac4a8420380ea 0x1f6c31587d68837 0x11ba32cc07508e7))) (q (q (w 0x2aa465089a3023e 0x17dc2e7874900da 0x11ec1a8819b026a 0x1b613d80db0016) (w 0x29cc26a84870d1d 0x2cbc2548acd0776 0x7dc5a645cf9536 0xdf4181850f001a)) (q (w 0x11bc26a825f06f2 0x1a3a2fbc00b08fe 0x2b341568d0f0e46 0x17dc25382950056) (w 0x2c16482c30b9e 0x33040f045cf81b6 0x10fc4d780f9060e 0x1044243850e8bef)))))) (q (q (q (q (q (w 0x17dc346868f165e 0x130c27a89810c52 0x17043f0880510fa 0xabc2e782eb16ca) (w 0x52c0cd80f503a6 0x9ec004847b06a2 0x9ec3c7813500da 0x180c346406d826a)) (q (w 0x176c2ee87128337 0x11ee672889684f7 0x19f22e7c63f0d19 0x1e3437f863b0b6e) (w 0xd401986c10d46 0x3a407580ab015a 0x1d2c3a086b713c2 0x227425a85010a32))) (q (q (w 0x1f8c40387bd112a 0xabc442888f1052 0xe3c36445f783a6 0x146443a886b0e7e) (w 0x12d42ee85df0a02 0x1f8403f880510fe 0x2f342e785f7068a 0x195c2e381e503ee)) (q (w 0x182c1838a0303a6 0xabc2ed8c068b8f 0x7842f185c103a6 0x27c37c85c705d6) (w 0x2cc66f8305060e 0x312a2e0c1d3199a 0x50c2e045c78e52 0x1b4501814b02a2)))) (q (q (q (w 0x148c44945c1828a 0x1eec1a287bc8bef 0xf641e78aa68e53 0x1dde10789828e93) (w 0x76c3c7c4110bad 0x60a3d1c68f0d1a 0x96418049af8452 0x232419e8892940b)) (q (w 0x344c19e8ab89507 0x201c19e880a96af 0x2c5e3148b16970b 0x2e2640e8a431209) (w 0x2ef6446833d1185 0x2f86469833d1139 0x31b63de833d0f81 0x1e3e346878f0d1d))) (q (q (w 0x8ac637c18d0429 0x10344ed850e990b 0x2be2650c48d1722 0x32ae3378671078a) (w 0x194c244837b1625 0xde421e4b139956 0x18fc237443b8876 0x33062b185fa887b)) (q (w 0x275e24a89d70831 0x143a662c32106ad 0x32843484ce5881a 0x17742c54ca18d1a) (w 0xc8c346458b8c12 0xb746624d0b8c96 0x34861eb84de9a2f 0x1522694c11509d5))))) (q (q (q (q (w 0x2c1d447838f06 0x1a725cdc46f1736 0x13c434846db8db6 0xd401989909a73) (w 0xccc0be83349a77 0xcd61668c148667 0x314269ec2cd054d 0x12e43f24d3f889a)) (q (w 0x26fc6344d41916e 0x192c2ff889d0efa 0x89444b8ab90866 0x1ef410b8229045e) (w 0x6242a54c6982a2 0x1e0c3c383930eb2 0x10fc2918c6108aa 0x2cdc44a871d0d96))) (q (q (w 0x179c1b889ed1112 0xe1444c83f70bda 0x160c60e863f1126 0xcdc0d185810af6) (w 0x221444388911572 0x201c1a18861111e 0xa2c33a85610c52 0xbbc44581350ce2)) (q (w 0xac63d43718682 0x7d467f82150012 0x31a41ab837102ee 0x4d433886750ac2) (w 0x12d426084bd1116 0x12ac0a581510f7a 0x2184443833b1106 0x4d61a082ef0686)))) (q (q (q (w 0x1f8c09a84c31135 0x12e438541358682 0x59466843718fbe 0x12cc25a87fc8727) (w 0x1c7626187ee88ab 0x186c3c1c0a704d1 0x2b1c4654c69850a 0x25ec46684f90626)) (q (w 0x178446188d30bce 0x51408e863f01f2 0xd0c177816504d2 0x350e142833b117a) (w 0x148c2268b590e99 0x46408e816496b3 0x1f9c25a88c09a8b 0x130c4684d478676))) (q (q (w 0x12941548c690ce2 0x1f9c6a380dd004a 0x4d419d82ef0956 0x115438e891a9a8f) (w 0x151a6a5c2cd1a93 0x208427a8433166a 0x10fc0c28a80966b 0x129c25282ab070e)) (q (w 0x25cc582871d004a 0x96255845512e2 0x1a0438ec3d712a9 0x1d044e089e109be) (w 0x23e24b8cb390e7e 0x253a540c7ed096a 0x2a044b887d51712 0x1e6c185832f0f5e)))))))) (q (q (q (q (q (q (q (w 0xa14252837306ae 0x2be40c582110146 0xaac154862918d2 0xb345148b3d16fe) (w 0x52c0a88143004a 0x179c2f680f90956 0xa9a012c5eb0bc2 0xbbc0124971850a)) (q (w 0xaa2012cd47026a 0x2cf4582c4a518d2 0x12d4495890d059a 0x943f881430986) (w 0x351c09a82ef0956 0x2e2651089ba804b 0xaac07a82cd1235 0x46408e8b890326))) (q (q (w 0x130c25a8d4d8286 0xb3422a87ee9a9f 0x1f7c0c982ab01ea 0x353c0a18119023a) (w 0x966a38135004a 0x2cda3c0c7810cfd 0x152a6a7c4a3077a 0x152a6a8c7870eb2)) (q (w 0x12d43fb4b5b96b6 0x355625a87fa9aa7 0x2a043fa86a50ff1 0x16c45ec46a5896a) (w 0x247448b89951503 0x1a9440987c9122a 0xcbc0ff805d079a 0x34c14581650026)))) (q (q (q (w 0x84c53f814506ae 0x17b42f385e10422 0x6140c581950326 0x158459e81510296) (w 0x268c6a48a2916fe 0x351c2558135004a 0x18fc32085148d4b 0x31a413484eb15c6)) (q (w 0xaac15380d3050a 0x352459e814b0d4a 0x351c17780251346 0x352416684ab026a) (w 0x946a381351346 0x3d607a8d4a8d4b 0x352e1a98ab1066d 0x8a4112818319e5))) (q (q (w 0x9a431f8d4b06ae 0x189a6abc2a3050a 0x190423585e70e26 0x28a42f08b129ab3) (w 0xa2c10883569ab7 0xa9c0ca8d591ab6 0xbbc0a58a291aae 0x352459e814501a6)) (q (w 0x4d407a80251346 0x1a962558d470d4a 0xdcc197801302c9 0x17841088af906ae) (w 0x62c0ca86a50c96 0x34c06c8d57054e 0x28a40a582ef028a 0x268c6a48b7f167a))))) (q (q (q (q (w 0x4d46a3802501ea 0xcbc1ab40258956 0x37458240f5844a 0x21f4436877b167a) (w 0x266c3f084c3096a 0xbbc2558135004a 0x53c4cd40258686 0x12cc5d088c0826b)) (q (w 0xf241df867511a2 0x62c0c9803f06f2 0x22f446384ab0556 0x12fc46846a58192) (w 0x12142488b8f0ce2 0x51c35280f70506 0x32415484ab029a 0x4d40a781d30486))) (q (q (w 0x96012833b05de 0x11346258c410c2d 0x46c08b8b88826b 0x19d2141c0dd1346) (w 0x28aa242c4a3077a 0x179c25d44bf81a6 0x17b40a2810d02a2 0xe3c57a46a585de)) (q (w 0x1f1c50389049457 0x245a582c9031216 0x24543e4891d140e 0x351e19e88889743) (w 0xf5c291899309c1 0x264c2f388e89327 0x23bc37d844d071e 0x235461a8ae5032a)))) (q (q (q (w 0x26ec19e83670bda 0x10b469a816502d6 0x3e408d89fb022e 0x133c3364d35830a) (w 0xdf42a183830a7e 0x1a9469a81449ab3 0x25ec2f68d468d4b 0x7646444d47840a)) (q (w 0x23026aec305060e 0x1eba6afc88b067a 0x1d7a6b0c4f109d6 0x1d7e29b835b0712) (w 0x358e11c82331571 0x8de11882371571 0x1c82298c3690a61 0xd9c0f5472186d2))) (q (q (w 0x2b6e24f8ada83d7 0x343a65fc48d197d 0x14fc57c4d0f814a 0x332606e8cc895f3) (w 0x1e6a604c3651811 0x37c69b479b802e 0x1c965ee87249a6f 0x2dd229ac1630a69)) (q (w 0x13242424b7582fa 0x33e00780ce890b 0x2c925eec9cf15d9 0xe0c60e4b259446) (w 0x18062f08600983b 0x2daa36ac15f0da9 0x28a46554b6b8706 0x340e2f38d029957)))))) (q (q (q (q (q (w 0x2dda3afc38f0ebd 0x14e41d94b778a72 0x10c62188c648767 0x326a29cc1830f35) (w 0x8bc3d4479b8022 0x10c626084308f53 0x2222632c1f70bad 0x17ac2f688931792)) (q (w 0x58402686de9793 0x136c04580bb04e2 0x312c30b861109ba 0x3052026c523089a) (w 0x139c1f9408b85d6 0x22b468346df80b2 0x214432a86209937 0x35960c98bda9a0f))) (q (q (w 0x8526b3c0250a39 0x1cfc6b34cf599ea 0x35ae2268b229ad3 0x224a6b6ca6315e9) (w 0xd0c4308d6f8bd6 0x35be1c78d6e9ae3 0xd041a185eb10c1 0xd0c2f388609ae7)) (q (w 0x6bc2a64d758682 0xc4434e80ed034e 0x4b4097806300f6 0xf444f684fd015a) (w 0x1c434a8d75112a 0x35cc449838f0832 0x20a4442802501f2 0x53c3f1896f111e)))) (q (q (q (w 0x1af435b814b100e 0x1ef40398d670e96 0x35a4506824302a2 0x35c2031c34105de) (w 0x940318d6d071e 0x35bc24c40638682 0x21840128063016e 0x1f8c6b489d50686)) (q (w 0xd041778243029e 0x1ee3a484de80c7 0x31840d3c5e71129 0x52c403834310c2) (w 0xbbc12181510f7a 0x148c1ff454d8682 0x2eac6b988930ada 0x1c34366854d04a2))) (q (q (w 0x1c405b8ba70d32 0xd41c48af5076e 0x1cc031836b06da 0x20a44428343004a) (w 0x35a44b789d5141a 0x5443de814f0fc6 0x90c6b387430682 0x178444b403585de)) (q (w 0x192c52f889c80c7 0x13fc0f7899086db 0x2a4096812b09fa 0x18a41b6412b81f6) (w 0x224c2b1889b0cde 0x1c942ff85611ae6 0x8bc1128229112e 0x201c1a18861042e))))) (q (q (q (q (w 0x27843a286a70296 0x1b41218d670e82 0xbbc1a080351116 0x78c54d8214825b) (w 0x4744e7843f02e2 0x33f4536861118fa 0x179c44a8c610a46 0x18fc34387251132)) (q (w 0xa2c5fd889d01ea 0x158c44d866f0c52 0xd0c43080250ac2 0x1ef46b48a371462) (w 0xc2c0a5880702a2 0x90c036812d06ae 0xd0401a888b05de 0xe1c0a18c2686db))) (q (q (w 0x33f42a48a6d0c22 0x179c44a8c610a46 0x218431f86871132 0x28dc518896f0686) (w 0x201c0a887bd1ad2 0x1b409683570296 0x170c44d80351116 0xd041778243004a)) (q (w 0x31844ed8cfc876f 0x78c3458895002a 0x2b7c65582150bce 0x942e1889b076e) (w 0x201c0a887bd1122 0x3d439288930296 0xd5c195834310c2 0xd4445806d025a)))) (q (q (q (w 0xede17783410486 0xbd41278a470261 0x2264522878504da 0x33f40a28a950166) (w 0x16cc022805700b6 0x7240f184f118c2 0x179c10a868b112a 0x20a444280250372)) (q (w 0x201c0a787e3111e 0x1d2c35e86b70296 0x1ef4039830b1ace 0x3d439285af02a2) (w 0xd5c195834310c2 0xd4445806d025a 0x4b617783410486 0x33f444c8c7d192d))) (q (q (w 0x5443de8c610a46 0xbbc121814b100e 0x152c0d385210682 0xaec34e86cb0312) (w 0x4b4337889b00a2 0xd0c43083b70c52 0x1f8c4b7888f1052 0x222c2f8806d029e)) (q (w 0x8746b48073006a 0x1d143538a75043e 0x16bc0a887bd1ace 0x90c449836d168e) (w 0xd6012834105de 0x22742808b1d034d 0x94449836d006a 0x52c403834310c2))))))) (q (q (q (q (q (q (w 0x17ac1a082ef0486 0xd61a0834310c2 0x18a096c0710a69 0xd041a18861006a) (w 0x940818d04806b 0x218401a8b60834f 0x2d2201ac3410686 0xd5a127c1450012)) (q (w 0x5443de426d85d6 0x22242f088970852 0xd0c43082430bda 0xd601a834105de) (w 0xbd60a884330f79 0x177c3dd842710d5 0x26fc28c436d8bc2 0xffe3cf8501076f))) (q (q (w 0x13f6161832b06ad 0x13fe48584270fb5 0x15363da84271021 0xdb22b6c3130841) (w 0x15b21b6c34302a2 0xb0c1ab456d804a 0x5400c89c88d97 0x297e0698ae68f0b)) (q (w 0xdb453ac5e11335 0x1d44293436d85de 0x25bc5d38c050a9e 0x273439f8a0d13aa) (w 0x35140a24ae78a2e 0x2d261778a74963b 0x1f4440c8c611245 0x13d403d4bab928a)))) (q (q (q (w 0x2e7c6b6407b8206 0x941a185e110da 0x2e7e01a89a306da 0xd0c5cf85e110d5) (w 0x28840538c8e973f 0x315a63ec06d0552 0x2f64313887f053a 0x10fc291859110f6)) (q (w 0x2c2424a854f031e 0x21dc2ae838f1642 0x177413d85db10ea 0x201443580f9006a) (w 0x25bc4ea8b4902a2 0xdb4012851d0e7e 0x2bda62bc1850686 0x9a26b3c2c90586))) (q (q (w 0x11dc37f4d698146 0x15a41e880b7174e 0x2bd424a89850cc6 0xb341c7887d1612) (w 0xaac43a8877055e 0x25d42ee85db18ae 0x1cfc3a18a0d13aa 0x53c0a1851d0fc2)) (q (w 0x2d241b68035004a 0x21ac4338871104a 0x2a6a1b6c34310da 0x323a2b4cb2108c2) (w 0x2c0400485e3087e 0x21bc092855d09ea 0x28c14082690ad2 0x1b415483570556))))) (q (q (q (q (w 0x20140a8814306da 0x2d2401a802505de 0x17840a5834301f2 0x28921b6cb49173e) (w 0xdb22b4c2690016 0xe3c4a6436d8bbe 0xea42534b499216 0x1d044f08a88973f)) (q (w 0x315e0ca8caa974f 0xab26b7c0a50c4d 0x35b26b8c0d304c2 0xa146b44d73871e) (w 0x69a6b4c1450552 0x21b443781a789ea 0x35d61a1880510f6 0xcbc009818302c9))) (q (q (w 0x35d42f5818b1ab6 0x50c0698a7909d6 0x35a465f80d901ba 0xb3465982ef1656) (w 0xa2c0a58657006a 0xf544ca87d49ab7 0x2fec48e4d758a3a 0x1cfc4ea84971026)) (q (w 0xa8c313843f1aea 0xd401280b301ba 0x13fc3a6892c9aef 0x2e84582894d12aa) (w 0x1cfc50687af0d02 0x2c166ba874113c2 0x35141ba8515139d 0xaa463482e1160a)))) (q (q (q (w 0x1c840c98d77028a 0x352c2f585e70bda 0x356c31f864100fe 0xd0c17786290516) (w 0xc2c01a82cd004a 0x133a4e7c14b02a2 0x5e406e8b2b16e6 0x1c8462b85890556)) (q (w 0x2c1633783c50bd6 0x3742d78ad5099d 0x6e435382ab0bf2 0x26642198c290e8a) (w 0x2c1443c87bb00fe 0x2cf43378561078a 0xbbc0a78151139e 0xd416680250686))) (q (q (w 0x273e01a836d17ae 0x18fc1eb8855119d 0x4dc6a283331186 0x64c0a2878501f2) (w 0x179c46585eb1192 0xb445588d12826f 0x4de14581370556 0xaac634819305c1)) (q (w 0x4dc460806d0552 0xbbc4cd8035004a 0xcec1a189cf12f6 0xcce62b82aa826f) (w 0x233c461844d1325 0x1e1431080f91a8a 0x6140c9829d028a 0x179c4658721006a)))))) (q (q (q (q (q (w 0x232403688c1071e 0x25ec177899b0bd6 0x854558c33b0686 0xb1c1688d1303ea) (w 0xd41b681370666 0xcec4e782ef1336 0x202c08788c2826f 0xbdc2cc831307ae)) (q (w 0x1cbc39586ab14ee 0x187c2d8843f092a 0x7244d9826911a6 0x51410a80f90146) (w 0x344c156838f048a 0xb1c1688ab11182 0xd4012833300da 0xd0c4bd836d119a))) (q (q (w 0x232c2f588c90e42 0x273c177899b0bce 0x1b9c17b4ab18676 0x2b562128b928dcf) (w 0xc4c405810f1186 0x173c46985b10dce 0x28c0e481f704d2 0xe3c0a2821501f2)) (q (w 0xb4412288c11a26 0xaac156806d058e 0xdb44668035004a 0x17ac464834312f6) (w 0xbbc4cd85e71196 0x18a409b833b139e 0x42c40541379562 0x1e1405181691a86)))) (q (q (q (w 0xbbc4cd80350326 0x349460c46e78676 0x1b4460838f10aa 0x230c1eb86e70552) (w 0x5143c280f91a8a 0x9455881370326 0x1c841a1897b006a 0x179c46585eb1192)) (q (w 0xcec4e782ef1336 0x13b42788518826f 0xf5c19d80251186 0x1cfc0a18b1f079a) (w 0x126439589d50e36 0x2cc06e88c1071e 0x179c46488cb026e 0x23344cd897b0bd6))) (q (q (w 0x941a182ef139e 0x4de1b680350676 0x1d642a485231775 0x10fc27884950e56) (w 0x20c401284ef09da 0x23241c785631176 0xf5c46183cd0bd6 0xbbc4cd85e71196)) (q (w 0x1b9e19d834312f6 0x3646688be71651 0x4644e4800f0326 0x230c37389cf823a) (w 0x25ec468803507ae 0x266c2f388cb0686 0x273a373c33b05de 0xbbc4cd80350676))))) (q (q (q (q (w 0x1e545068b1e939f 0x10fc30f8629130e 0x230c42a8c19119e 0x234401280f9139e) (w 0x17ac464838f0e42 0xd0c4bd82ef1336 0x2c7a42ac6e70676 0x2cc24c872b0e36)) (q (w 0x17ac464838f004a 0xd0c4bd82ef1336 0x21540a28ab18676 0x10fc40746e78dce) (w 0xb8407c89cf0216 0xaac0c9814518fa 0x1b9c460806d01ba 0xd401285eb0bda))) (q (q (w 0xb8619d82ef1336 0x4dc1b6833b119a 0x3746b989168dcf 0x109c01a80250286) (w 0x4408c8d08901f 0x203c1568bdb014e 0x20743ea8c61124e 0xd4177814b02a2)) (q (w 0x251c2f689050dce 0xdb42f3894f0bd6 0x134c23b849490ab 0x1b43308917071e) (w 0xaac4ea8975055e 0x109c407873f0e86 0x940a887d51aea 0x23ac42986e7006a)))) (q (q (q (w 0xdb4482813712b2 0x251c4a788550c16 0x17b42f385eb06da 0x158c51e849890ab) (w 0x1c2c37d89cf871e 0x2cc06c8cc9107a 0x6a51ec035004a 0x20f43ef870b00a2)) (q (w 0x26fc1ea40518df6 0x2ca62b186630f3e 0xc44076803302dd 0x134c34f82f7015a) (w 0x1c405b86b70d56 0x35d457a874b0e7e 0x254c410838f0866 0x24f43fe891b0fb2))) (q (q (w 0x94594885911e2 0x1f1a5c9c13706da 0x2e4c48487ed13fa 0xc4c4a64b93826e) (w 0x18a43558d2d05ee 0x10cc6ba89850e96 0x2e4c4a587d11032 0x3e40e481e303ca)) (q (w 0x14400e8145042a 0x941778bdb0c16 0x179c2f5813706da 0x53c0a588550bda) (w 0xd4403682af02a2 0xd415682450dce 0x14601a82ad1522 0xabc02880d31479))))))))) (q (q (q (q (q (q (q (q (w 0x17b42f58137006a 0x33d41ab405190aa 0x179c37382ef00a2 0xe3c2198d6c80a3) (w 0x210449887cf11fe 0x16d434e4a3d8a72 0xaec34a8b471523 0x246c48a80fb0ac6)) (q (w 0x235c48787ef1026 0x940398a2b107e 0x170c5a984969727 0x2e4c48488f90ac6) (w 0x1cfc35589d505ee 0x946ba89950e96 0x28aa5a9c13706da 0x1f1c3e48b93884a))) (q (q (w 0x1e9a5a9c02516a6 0x13bc276843f09e2 0x24044898bab1743 0x28ac48d4bbb804a) (w 0x2422594cb29084a 0x1d0c4ba8b2914d6 0x68c5a94b299aea 0xa04134830b147a)) (q (w 0xabc1538357048a 0x268c0598bbb1652 0x15c0e8805b028a 0x4402282150392) (w 0x52c0a7815100a2 0xd401282ef10aa 0x17ac373813706da 0x14639085ed0bce)))) (q (q (q (w 0x25820e8ca5f002d 0x1f1a42ac94d0ac6 0x10942198a3d8bda 0x2652594c6e702a2) (w 0xdb459487d50bda 0x2b9a594c6e702a2 0x10fc3bf8917071e 0x31840818b2309ea)) (q (w 0x214c0c98185004a 0xd40ca894711d6 0x2b9c552892695cf 0x22406985ed120a) (w 0x52c40e803500a2 0xdb437381510faa 0x203c0a24b539652 0x1dfc48b4be79a8a))) (q (q (w 0x2c8c573843f089e 0x24145f389270206 0x6544a38193004a 0x542f687d5006a) (w 0xdb440e8b530e0a 0x52c01a80510326 0x113e59486e702a2 0x2b9e069801118f9)) (q (w 0x287450c81191ad9 0x1cfc4b789d5092a 0x18ac5fd4b538a3a 0x3066012831317cf) (w 0x25240d38aa51245 0x1a2a552c03501a6 0x306447d890b13b6 0x23fc48385af034e))))) (q (q (q (q (w 0x158c1c786290bf2 0x645a98aa5130e 0x1d0c4ba87450d4e 0x35b2552c0250a3a) (w 0x25741c78c0513b2 0x44552894b1212 0x161c21d83ab0796 0x62c0a8803b06da)) (q (w 0x147439f89d509a2 0x113c2f6819315ce 0xd40ca86e7029e 0x9409b8051030a) (w 0x2bac2a749d99652 0x252c484838f092a 0x18a43494aa5804a 0x9841578aa5130a))) (q (q (w 0x275400c89d91696 0x17b428e873f12de 0x1440c28035032a 0x27665948025026e) (w 0x17e415d81ed0259 0x2bf4039854b0bfe 0x246c3e4842f0ac6 0x27643f7891311f2)) (q (w 0x1d0c4b786a712ea 0x2b9c28e873f0e8a 0x61409b80250112 0xd402881950326) (w 0x2ca43738151029e 0x4aa044c5ed089e 0x18b434f86ff0806 0x14ec4dd8919008a)))) (q (q (q (w 0x11bc6a289a2825b 0x280464784a708fe 0x27660ca819301ba 0x23e41c580730259) (w 0x1b9411182c113b2 0x5bc35186b30db2 0xe1c0f681ab04ee 0x25b42ff85f90cc6)) (q (w 0x1a9c4ba8a1d12d6 0x1d0c29d86bd12de 0x170c3a5873f0e8a 0xcec01283430a3a) (w 0xd40c981850682 0x179c5d5412d8ac6 0x240400a89a31a8a 0x6540c986fb1226))) (q (q (w 0x5440a5803500a2 0x24aa111c5ed0dce 0x3534160c43f166a 0x1f6406e8c8f1346) (w 0x4dc111812d1236 0xd402881950326 0x2ca437381510296 0x4b604485ed089e)) (q (w 0x69c0598b1d1255 0x24244ae80151456 0x64c012894b0e16 0x125a1a0c035032a) (w 0x1834022869f016e 0x1fb4483883d02de 0x14ec0f681ab04ee 0x25ac4b6838f072a)))))) (q (q (q (q (q (w 0x152c2ff85f90cc6 0x27542b18a1d130e 0x1d14353873f12de 0x31da29dc74312ea) (w 0x25346a28145169e 0x540d38c191246 0x14ec49886fb1292 0x9428e873f13aa)) (q (w 0xd40ca8193030a 0xeac26883cb0682 0x6542c3812d0926 0x53c0c9803b026e) (w 0x2ca401a80510316 0x5442f6843b089e 0x4b604486e706da 0x1a2c4ed884d0f41))) (q (q (w 0x23fc41e890b002a 0x14840d585af0766 0x198c1c6838f0c52 0x25b42a585ff0bf2) (w 0x158c50e898712d6 0x20407341a78926 0x1a7c054812b016e 0x198c13b81ed02de)) (q (w 0x1adc2e185ff0bf2 0x1d14353874b0d7a 0x14743a18975085e 0x1ec2a341ab804a) (w 0x276c424407b89ea 0x15b21a0c01508be 0x25341898bfb0766 0x1ec4918d450682)))) (q (q (q (w 0x238c4978931004a 0x10c203dc0151096 0x1cc03d856f0712 0x1fd448087d1085e) (w 0x1a9c4ba81a70df6 0x1d143a189c112de 0x614012851d0e7e 0x4b4044844f1652)) (q (w 0x161c21d84d10796 0x54401d813706da 0xeac0c586e7029e 0x64c2f681950926) (w 0x258201dc03500a2 0x16440098bd901ea 0x153c293829d04ae 0x27544b7874f154a))) (q (q (w 0x2c2405b873f0d3e 0xe3c515851d003e 0x1c2c3fe8909008a 0x2164478893f1296) (w 0x61409b80250076 0x1440ca81930316 0x2ca4373814f006a 0x4b430580890bda)) (q (w 0x323c23082c08077 0xd448d87d901ba 0x69e07a801280f7 0x16c400980f51259) (w 0x2c8c2cf8921124a 0x10fc12b80f90bce 0x323c15484611346 0xdb4012806d01ba))))) (q (q (q (q (w 0x6540c9818b026e 0x113c373814b00a2 0xb0601a812d0bda 0x7b429a807d0255) (w 0x28742a585ff0716 0x1af44b786a700e6 0x1cfc3a282bf0576 0x14745a38afd0e96)) (q (w 0x243c3f788f90f92 0x114160883f11ae 0x2ca40a78185004a 0x17b4096807b0ac6) (w 0x654373814b02a2 0x4dc01a80510326 0x113c044803b0446 0x26ec6648c7c80f7))) (q (q (w 0x64c044803b00f6 0x17b401a8051032a 0x288412b81a68077 0xaa457389d91046) (w 0xe2c40983b301ba 0x25bc50e8387071e 0x2d1c15782bf0e7e 0x158c57e851d0b86)) (q (w 0x20043ee88191022 0xec40b8821101a 0x53c594844f0bda 0x1b9c09b80250296) (w 0x6540c9818b030a 0x1b9a01dc03500a2 0xd0c01d836d00fe 0x10bc2c640518cf2)))) (q (q (q (w 0x1d0c51889750b2e 0x204099407b8e7e 0x3fc098407d81da 0x2a40b78a470d3e) (w 0x1bfa040c07d0156 0x1ec35183d10c5a 0x20417883110b32 0x219c438882500e6)) (q (w 0x10cc4c2814b100a 0x28c43a586bd0d6e 0x198c2b7842f0e7e 0x1f844cc874312ea) (w 0x79409b887d029e 0x1eec01287091ace 0x21e4373803502a2 0x16bc1a1836d0076))) (q (q (w 0x1a34347886b09e2 0x10cc4c286290bd2 0xdb443c81510f76 0x21d4012813710fa) (w 0xec028887f06a2 0x3aa03dc6e70686 0x71c155802f0166 0x1ec1ab8c290322)) (q (w 0x15843a586b710ea 0x26643a189750cc6 0x53c3f081510f76 0x4dc43e836d10f2) (w 0xec028887f004a 0x2d7c1a180350dce 0x1eec2198c0715fa 0x1b9c0a781510fc2))))))) (q (q (q (q (q (q (w 0xec43e836d10f2 0x20a028c343026e 0x165405485f5148e 0xf34017852101ce) (w 0x15f427781c70abe 0xe241a0843f0356 0x21bc0398497070e 0x318443680451ada)) (q (w 0x2cc3c98b690286 0x2cac155886b10ee 0x21cc0c885e90bc6 0x20144338871104a) (w 0x30a40d1832b0296 0x14415d82af06ae 0x1ac4219813710fa 0x28c44ea874b0d6e))) (q (q (w 0x5443dd89990e7e 0x21e40a787e1004a 0xbbc01a86e706da 0x6aa03dc03b0686) (w 0x2bd40228395071a 0x209401280b316d2 0x52c402886710e2 0x1eec219814f0fc2)) (q (w 0x158c01a86e702a2 0xec43c813710fa 0xbda040c34306da 0xe342c981ab01fe) (w 0x91450e854b072a 0x20415582a9030a 0x20144338871104a 0xabc1ab830b0296)))) (q (q (q (w 0x25bc3a586ab00a2 0x21f42b185f90e7e 0x1d143538433026e 0x940a887bb1332) (w 0xdb443c814f0fc2 0xec1a180350dce 0x12a462c887a8103 0x28742a583870a46)) (q (w 0x21b406e82ab030a 0x52c02882af0102 0x1eec4cc873f12de 0x1b9c0a7802502a2) (w 0x4dc43e8563006a 0xd0c1b6803b10f2 0x226038869e8103 0x100c435812b00e6))) (q (q (w 0x21dc4b285e506d6 0x1afc0b7876f0102 0x158c2fc85ff03da 0x21c4412807b10ea) (w 0x52c402867910ce 0xabc1ab8c290346 0x4dc43e80510576 0x1a9c3a586bd0866)) (q (w 0x5443dd89990e8a 0x21e40a787e1004a 0xec1a186e706da 0xdb4373803b00fe) (w 0x17a42ae403b8686 0x50c5778b2080a3 0x2e34221845880f7 0x1ec27783cd0b36))))) (q (q (q (q (w 0x10fc02885e910d6 0x16cc37f80ad0dd6 0x20143f08b5f0b1e 0x53c0a887010dda) (w 0x1acc34e86a30296 0xbcc0f782f104e6 0x219c4388825004a 0x219415780350a8a)) (q (w 0x2642028c3430676 0x1f8409782bb015a 0x20940a5814f100a 0x21aa03dc86710e2) (w 0x1a7434a85e900e6 0x1eec07d80ff0576 0x53c0a888050fc2 0x209419d88650296))) (q (q (w 0x1ec1a1886710e2 0xcec43285b30b6a 0x1441a1874b0d7a 0x17f42b8856f0cb6) (w 0xec10b87450d4e 0x1d0439f8a0d1462 0xd0c5af80250a2e 0x16bc1a9868c80f7)) (q (w 0x19841d9887f0c52 0x1a9c2fe874312ea 0x85c01285170e8a 0x219443388250076) (w 0x15bc03d83430676 0x2ac13e407b8ae2 0x15d2040c2490622 0x7c37b40fb975e)))) (q (q (q (w 0x2b4054840300be 0x6c407680eb0106 0x39a02fc08101f6 0x3fc34c8031003e) (w 0x9d430a812f0126 0x15d407d875d0492 0x9402f81af00a2 0x219c4388825042e)) (q (w 0x201443d86290a8a 0x8c43dd81e50296 0x53c3f0803b15ee 0x19bc31f8b2b0322) (w 0x1fc01a856117ca 0xbbc43e877b0be2 0xc61a1833b10ca 0xeb426780dd1ad1))) (q (q (w 0x122431f814f0062 0x1dec5bf866f00fe 0x1a9c2fe807b10fa 0x1af45068a31146e) (w 0x1d044df86b10d6e 0x145c3a5873f0e8a 0xbbc01d8217004a 0xd41a1833b10ca)) (q (w 0x1fa018c5f10ac2 0xe1c2af86190d16 0x21b43848af50b5e 0xaac15380b30f26) (w 0x9040bc81b31656 0x17c410b80251ace 0xbbc19d88650d8e 0xd0c3dd80350076)))))) (q (q (q (q (q (w 0x34e430789ea80a3 0x1440be81f903fa 0x1b1c01884f102a2 0xd0c19d88650076) (w 0x156c31040318ac2 0x17e0d98b2a80a3 0xc61a1803110b5 0xec10b86c70bfd)) (q (w 0xc41a1833b10ca 0x9443c86c70ef2 0x17741a1833b10ca 0x1ee2bb866e8063) (w 0x19ba040ca470265 0x21ec60c887d0c0e 0x2fec31482b504ae 0xc4012887f0626))) (q (q (w 0x8e457b814b100a 0xec01a82331ace 0xd0c19d886505de 0xaa406c819c8107) (w 0xc4301868d050a 0x8cc6b3823915ee 0x219401d8353006a 0x20e04183430676)) (q (w 0xabc0e982cd180d 0xd0c19d8865006a 0x36465340fb8062 0x6cc07fca250016) (w 0x2f94337863f1656 0x17fc2b0856310fa 0x3ec4cc87450d4e 0x1fc0a887bb0866)))) (q (q (q (w 0xec10b8035004a 0x21d419d886505de 0xd0c04188790062 0x33440c981648063) (w 0x3ee27a8c028107 0x4ae19d834312f5 0x1094095822d1479 0x4b6018803b0866)) (q (w 0x4ce33782850551 0x95c3218c57054d 0x25242b1895c826f 0x69e15d89fc833b) (w 0x33c400980170df5 0x23241618229044a 0x5c38541ab9262 0x7be49f800d0026))) (q (q (w 0x6ec11282c3059a 0x11dc23a867c8447 0x275426989e1092a 0x2a5c2d887730eea) (w 0x173c1c788cb11a6 0x2f6c4bd85e70c16 0xbbc4e4819301b2 0x85c01a80250686)) (q (w 0x7e445d8831025a 0xcec018803b03fa 0x9d62f388ca8493 0x230c18984f91512) (w 0x2784085811d1016 0xf34558410b8eea 0x1b4460814500ba 0x30144bd427d8676))))) (q (q (q (q (w 0x230c46985cf119e 0x275413e811d0216 0x7e401283430ee6 0x6ac12481fd03f6) (w 0x344c01881f30bd6 0xec0dd8035058e 0x42e19d806d1182 0x2f6c46585cf1519)) (q (w 0xc417782110bce 0xb1c68981fd03f2 0x17f419d81bb006a 0xec10b812d0216) (w 0x42c0a1827c8217 0xc42f581ab0492 0x7ec0f9806d1182 0x6ec01a82c71a26))) (q (q (w 0x512085c03b0676 0x42c06982111a3e 0xd419d822311a2 0xcca085c0310076) (w 0x2a5c05988d30c7e 0x274c3b988cf0932 0x275c38c8a0d089a 0xcec012838f0e9a)) (q (w 0xc401d8217006a 0x88e1eb812d0be2 0x64c6478c6918ad 0xbbc06e82a90556) (w 0x9262f88031006a 0x9d213ec6a718f1 0x105c12488c10446 0x230c01885450256)))) (q (q (q (w 0x17ac464412b8676 0xc419d812b0447 0x5946a28a648257 0x20a124c78519a2) (w 0x926124800b001e 0x7ec042841300dd 0x2ac41e6805d09da 0x23040a2803b041e)) (q (w 0xc401a811d1346 0x234409582490676 0x42c01880350676 0x2162d8870880df) (w 0x943e8894d128a 0x2cf2095c03b042e 0x8441538d57160a 0x32400885f105de))) (q (q (w 0x32cc0a58035028a 0xec0378031023a 0x17b448441fb8216 0x246c2f5894b1456) (w 0x268c0a280b303f6 0xc401a8025023a 0x3c38541fb825a 0x92649f81d10106)) (q (w 0x342415ac1430555 0xd9c2f682110bce 0x92451481d10106 0x894085803503f6) (w 0xec018806f0452 0x26ec6648a0083f7 0x162409942bb801e 0x13d45ae4133827a)))))))) (q (w 0xaec22681330166 0x52c37e87070206 0xdcc0c18845026e 0x28a40e88083001e) (w 0x17c401a80250492 0x1bc11482250216 0x4ce0fd803b0062 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,729147),(24,1425467),(26,1491003),(28,7822338328240803946633),(29,1441851),(38,2268352339660451890939053325606752926706107784534572679193),(40,1099011915244781735),(47,73146875104243433854083241),(49,100067303096374),(54,1761465),(55,105561170255931),(61,1121530463808970936),(62,386607293668238145668766643469147292467217),(63,1135039060446134318),(64,25942769225118331704216396750799578304220217090054),(65,7158165463547801387146),(66,4612194984015058829329),(68,122406654118801118360379398),(69,74960522101592658407694488),(75,130869245464505973024653331),(96,12550611091),(103,8412683683694915035271),(121,64986662719836433367130265),(122,1139516820946280621),(125,409875949568630810),(127,4908912632723615355678769680810151),(132,5030631862444568762444583470112816),(133,101712879558715),(149,76170960747855220793196603),(150,7583965243),(153,75874356305979),(154,34760233285634986286137366),(173,80273610948643),(176,11289668611578937106450),(178,873790146729820294),(179,873792345753075846),(180,873796743799586950),(181,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(196,10846928735012546469894),(203,3936217655110472940055403155513522409217073162),(205,1139544862318100657),(206,9150675058121249792105),(207,864790096179986600),(208,1035927981531652230),(211,4464621029224010162193),(212,487301465229079083184048208329127470645254),(213,69520060747404500412448832),(230,10994520702001000833034),(232,8412544060559849750675),(233,1515673),(239,1053944579064430763),(240,1053937981860438154),(241,1053944578930204810),(245,116009685147786),(247,1116991675178483832),(248,129359047465727611898249228),(253,120404577230907),(257,1116971880478793775),(273,105564861153344),(283,7121262966551994310710),(289,12886425782),(294,25577393810342749760629556947743772732714110763015),(295,981886983818363015),(296,3813882065134267505692918882532686877061300258),(306,837769598330101906),(307,1089971177462849682),(308,1089973376486105234),(310,74960522106096258035064984),(314,105564861186112),(316,508963938403745840),(317,1974499),(318,1914160141344309296),(321,968376736503873622),(330,14429667463),(332,1139547611231781084),(345,1116976274834137143),(346,101167352037531),(349,878302542450212950),(362,7121285487298574753916),(365,27649605712),(368,136352327671867),(370,9150634525731381903510),(371,1116998273120780440),(373,1116994424628682904),(378,869294791224598582),(390,1134992872366907451),(391,120408201453623),(409,75264635363083714307678358),(410,9187347846252058771629),(419,1751935443311968302),(423,8412584596255769239727),(440,74959009283906837427200087),(457,7158165463545855164550),(459,12027736550504451858438),(460,8966104026902922125513),(461,69823878766432928203858114),(463,1040450275608510671),(466,1035945575865450695),(467,977398780709625990),(468,1035941177416278150),(475,28790456408),(490,1585380328196677720),(495,12175328519691929477130),(496,480499473734255572127530993747382554083357),(498,133602676686913),(502,1053962173398221003),(503,981897982156300426),(504,1053955576194228362),(505,1053962173263995018),(506,1053962173398212746),(509,1504253408134668358),(511,207266331164701),(514,126941195970631135958482956),(515,941365585442832528),(517,626472924476817990714052501698),(525,8929278042715825545322),(528,563009332955283485),(533,508966137426731025),(534,864793943195304000),(541,131955422773392),(542,76473745672675772358877330),(546,846779546028163211),(549,9150404751430072582169),(554,136349643120727),(555,12470512451469747757074),(556,194621209362531),(564,1089990970954121427),(565,981902380739747986),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(569,9298248963432396005392),(573,131953610571888),(574,1121523863249158325),(578,1121514518809747640),(598,1228827),(605,70729761208660938741301306),(607,102816686727315),(611,8412692696941886718105),(616,136354006220952),(625,9335174031210683580598),(638,1139516820879220912),(639,1135020365459718225),(648,138553297944732),(649,3023201),(655,36574175471424535953604625),(658,194620672491619),(660,1117010361103884343),(662,963865983741968409),(663,16242229475),(664,16242262243),(668,1026919683100868776),(675,12765561280206010277917),(678,927827294809628700),(692,599232499111751435999570624679),(693,1040437078247301184),(698,13282196222757367775272),(706,9150666052579047956630),(708,1080992019110232232),(709,74962293209714411527602344),(736,6936818046562150498458),(737,544999333566283856),(739,4243165518152600313878),(740,13208413754460270772294),(743,1139547611231781052),(746,1135039063399415980),(747,1080994218401956012),(748,1135037413930401964),(763,8486321992267675230262),(768,9335174030111037464622),(792,1058448728716075162),(794,7084346957657390940312),(797,13724918087124272185396),(798,15436898475),(807,9150688575525389566132),(808,1117027414004367540),(809,1135041812513849524),(810,1135043461982617780),(812,76171255508438188076687407),(814,13872514559911175979096),(821,1135041812513890484),(836,569517103203583678677785837703),(841,1099011912761753775),(842,14351864145614343323654),(843,188572418900048),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,842269348794122374),(851,3481969),(852,28790456400),(854,37782916774058281973399612),(857,14499591230488700059682),(859,3547417),(862,3547421),(863,14647165183078376472610),(864,14794739135668052885538),(865,1801475039213043758),(866,14499591248083033849922),(868,1860035030454681622),(869,869298094457921712),(871,6973711528656282279982),(872,819750794995089425),(874,163425616307353245215308726278),(875,128452353245149422426865676),(877,11326751249810657181730),(878,14757656497436332810258),(879,1053963822531436699),(880,126034501605920164077453324),(881,3547447),(884,14020088512500852293692),(886,3187043),(887,80273610948675),(889,3547457),(890,76171514204269013099806900),(891,2028448957264014187361744988487686),(892,73146948904731627220058258),(893,1035908187906162790),(894,1089951383434608754),(895,15052993570294320398402),(898,1080944184179867760),(899,702641815480746012),(900,508966137426739217),(901,1116972981198831736),(903,1053922586415644778),(904,125903880405126),(905,15705358563),(906,118209178165313),(909,3481935),(910,9298212923638247186507),(912,1859759),(913,136355885244595),(914,837769598330044584),(916,100067236249616),(918,3514711),(920,13356005721448725102666),(921,3416411),(924,3514715),(926,136355885326525),(931,120408201453633),(932,2028466291749516073564784185065478),(934,100949254004974105169363023),(937,106115221553213),(939,2941271),(940,3481959),(943,297137346941367964621597106216),(944,1058448728715903115),(945,12322906976431257542726),(946,3416427),(948,32342381650910976496189482),(952,264950301641537240492568870991),(955,842274847292006575),(959,7933045808233914359942),(960,1670904189016703036),(961,1089987120784113843),(967,9335151511563211866284),(971,309521584107542001946609549368),(972,1585329197416120399),(973,8929066404873044705419),(976,9003105606939157643476),(977,626471413208682846405227020459),(979,414379550068850710),(980,76473745654669069155442734),(983,138553096110173),(984,106115422896285),(988,8486331036855090684078),(994,1053937981860438171),(1007,684627416971264024),(1025,1035943925054292115),(1031,72541120598047799183368209),(1043,63143380714055553733164956448631521340),(1045,819735405792378934),(1047,837749804301860922),(1049,968379483135492160),(1050,73450877460088965743984778),(1051,8633918497494601515146),(1052,1053958323832209555),(1054,927821796849270862),(1056,963869287847886934),(1058,981864992377716826),(1062,133605831188693),(1064,133605831123122),(1066,9298276032309361516649),(1067,120410617757883),(1071,1135006073687965820),(1201,1094495120471548102),(1202,13429788191944845393964),(1203,864786795631353905),(1204,1504264403250921542),(1207,3383655),(1208,1103483076057931942),(1209,1117024659184681049),(1210,3449209),(1211,12483674167),(1212,1117012018828288152),(1213,105558351282222),(1214,37783212016548400826384401),(1215,1657386792527921231),(1216,544999332760977464),(1217,102816753819818),(1218,544999332492476472),(1219,13872496542763753201752),(1220,1049444828667314345),(1221,299615645461891774238419107865),(1222,986403780672577675),(1223,1080990364070625361),(1224,2028448957264014187371642338213922),(1225,2332742054721546701969483549163546),(1226,131955220422673),(1227,837755298839748666),(1228,193521630511121),(1229,12886425774),(1230,12483739713),(1231,12483674177),(1232,8965991420966902775942),(1233,14429905050),(1234,9298276039463032791218),(1235,118211527385238),(1236,869295345343209638),(1237,36574175493949131160223792),(1238,309521583996834513705014525977),(1239,7195099482442733838508),(1240,837771247731761298),(1241,139104596893867),(1242,851266649557827642),(1243,1139547611231617208),(1244,3121505),(1245,963850593868234838),(1246,4464634533977390506009),(1247,3514721),(1248,3383643),(1249,2892123),(1250,3121499),(1251,1134987379708313724),(1252,864771402066083904),(1253,8080588240571584856128),(1254,3394597274163891191830),(1255,299615645461891783585207615510),(1256,16980418780),(1257,3449175),(1258,3383639),(1259,26599578134329822517215302),(1262,1117010367546597430),(1263,2892119),(1264,3416445),(1265,9187573042176412975271),(1266,64684652643872754857623598),(1267,7084297404314104045593),(1268,103366643826845),(1270,14315123807345938333762),(1271,869297544769192109),(1272,16980418748),(1273,133606032556210),(1274,1139516821147631770),(1275,14698373270),(1276,873796744336457862),(1277,102814740168794),(1278,4464621029224211488785),(1279,12550586507),(1280,14430003350),(1281,12886393006),(1282,6936818044362321772691),(1283,37783101309053563637825553),(1284,1139547611231699122),(1285,2332724719933924086383570313297926),(1286,3383631),(1287,2892111),(1288,2842967),(1289,34760011924706101771681818),(1290,1139547611231748312),(1291,990912328639307915),(1292,8929260079443331440723),(1293,9297942725251046023214),(1295,783706608773414958),(1296,7932924192900087103622),(1297,16309330130),(1298,1035923583082487942),(1299,869297544702107818),(1300,16711983288),(1301,3800425643785501401110),(1302,842274297670213779),(1303,1117010367009726510),(1304,3383659),(1305,986406528444915883),(1306,3449203),(1307,3383667),(1308,127006478434350),(1309,3039601),(1311,102816485294234),(1312,102816753819802),(1313,3948013102772590428177),(1314,3122240455364105195389349438561857214248787978),(1315,16616688715103144019930474951534026758),(1316,1693419988129865753),(1317,102816283836477),(1318,3416435),(1319,1670901989993283640),(1320,36574286205938771480215602),(1321,1612380482732572742),(1322,34760417784597621097512998),(1323,869297544769151147),(1324,3121521),(1325,1135028616293875868),(1326,120960977617083),(1327,101167352160403),(1328,14429667475),(1329,1261591),(1330,12282183827),(1331,1711436585663037469),(1332,1657386792259018769),(1333,13872496541113814548536),(1334,7505387898412236316570225952514146),(1335,1657386792259026961),(1336,14698569875),(1337,1117027414004408500),(1338,16174809274),(1339,3481963),(1340,1103514963975757970),(1341,869298094457880745),(1342,981897978128842799),(1343,14698438810),(1344,4612194984014522048541),(1345,126456723587174),(1346,1139544860908855483),(1347,1657454966879428688),(1348,14020088508102268911676),(1349,950360688727310483),(1351,9150449786876590481433),(1352,960675626661731354803788120098),(1353,8486466149785069477952),(1354,1094495120404332698),(1355,13577366650333239574576),(1356,15772156086),(1357,118211594215559),(1358,8412710712439907877058),(1359,936862535503896711),(1360,119311441748122),(1361,972895728220422279),(1363,2028466291749516060052333485178886),(1364,968389382498336903),(1365,9150449853405299318936),(1366,5111783787408652626005325860470984),(1367,13872496542762007986201),(1369,103915594293414),(1370,9002983991055238496320),(1371,874060931337305936670510252112),(1372,819754099772031030),(1373,7084382990303103352984),(1374,75264635363109006095352008),(1375,1035929630799093894),(1376,69519986937908557633470598),(1377,8486326530506415587462),(1378,819734302320672815),(1379,309519165923766794971609792538),(1380,124806851911818),(1381,9298280542513307254996),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1385,869297544030929050),(1386,4169446095852172599366),(1387,9039899997201130422428),(1388,1094495120471548054),(1389,119861331779735),(1390,1094498968963555482),(1391,1121530462063894697),(1392,136905573990569),(1393,120410617782426),(1394,1094498968359362743),(1396,84629271881429188815798289),(1398,70730278001252019864174786),(1400,120409141239986),(1401,1116978479696125980),(1402,396364601333694486),(1403,810743601982406702),(1404,1080992019110232231),(1405,134702725243050),(1406,4464621029225822355481),(1407,1558314196654440474),(1408,414381199403401242),(1409,1099011914909311159),(1411,1589814654229102662),(1412,396360752975921222),(1413,1117012564556595289),(1414,8966176068551893532811),(1415,193522167414809),(1416,1035925232752582790),(1417,5111783787408652626005323712725159),(1418,25569230936),(1419,133602609111123),(1420,74961333870937287085834423),(1421,37783101309053563637989424),(1423,12322934004626561294410),(1425,409875950105501722),(1426,9298276039463033012434),(1427,1612380482799722594),(1429,8929061902373466046630),(1430,9187464938742254624814),(1431,118761685926023),(1432,1589839395187032124),(1433,1085473625686343849),(1434,614065412020241121369246883857),(1435,69521204589670402503540930),(1436,193521630543951),(1437,508966138500841551),(1439,1121523865061089449),(1440,1657386792527716400),(1441,1103484725191131290),(1442,8486331036855090659496),(1443,508966138500808783),(1444,9298194954321929101383),(1445,133603012305043),(1446,1139540462862344379),(1448,120960977158227),(1450,1094492920239800467),(1451,864791196094267560),(1452,287236849679589296934451019855),(1453,1715928639545819174),(1455,127005270818862),(1456,100067302817846),(1457,309519165923766794971811274812),(1458,119858982666330),(1459,927843781712404497),(1460,824254399454986286),(1461,1139531116543705242),(1462,1540278906819895321),(1463,1544798451580813394),(1464,284758853980834210783664201807),(1465,133605831155925),(1466,9335169527061300076717),(1467,2535581007851665260734022372622370),(1468,1666430276203339874),(1469,13577366650333239771215),(1470,396360202884530193),(1471,1121523865061171383),(1472,103366643630131),(1473,3039579),(1474,105565331357724),(1475,104580053358429769665429575),(1476,6752183951195412414550),(1477,12766097217358431739983),(1478,827042477460455760500823244872),(1479,118761685926041),(1480,9335079443521531822237),(1481,4169428079804328566806),(1482,1878069771875745884),(1483,14020088509751939129436),(1484,1022603762376592206078753235018),(1485,4908912642396202648349303235002568),(1486,1085469768670371857),(1487,69521204589668203077222534),(1488,8080583716077814079510),(1489,1139544311555875029),(1490,1139544311555596466),(1491,13023964328121953124412),(1492,1121529911972421813),(1493,579425459663668866681252995131),(1494,193521630511183),(1496,563013731270459452),(1497,114852565094406983399596124),(1498,534854176828931903333271257224),(1499,76473192009122789901680778),(1500,1139516821147566234),(1501,318542515083822965667217632730373320826902),(1502,119859653820506),(1503,1089975025887764626),(1504,8929066404872709161106),(1505,846779545692643467),(1506,1058449279075721355),(1507,12618036865563303231567),(1508,103369872980071943854538774),(1509,70729097265498520244568235),(1510,1058452027854921882),(1511,70730278001249820706291850),(1512,1094477526137757862),(1513,76471531802160004332847150),(1514,136904768422005),(1515,1121502422705299632),(1517,8929061901822569136274),(1518,8634067138824709456076),(1519,9187505488733838868674),(1520,138551351492732),(1521,76171514204260216671240372),(1522,1139547610493149365),(1523,4612231017210124402717),(1524,1139547609687875765),(1525,8929070911221921120426),(1526,626471715514145429128184512692),(1527,16242270435),(1528,626472924476854018960980017339),(1529,2028384577127457100133599765872650),(1530,842273746773524627),(1531,1135041812513849533),(1532,1121523315305275561),(1533,563013731001794589),(1534,1103514961828012178),(1535,6715398552734161813527),(1536,1062978719843696715),(1538,103367400792108542938767439),(1539,614090803521011477914552041518),(1540,1026942225639629000),(1541,414381199403401290),(1542,32342381646405727399788573),(1543,1094478076094898330),(1544,1914087023150121030),(1545,1139544862318100653),(1546,869297544769175725),(1547,73450729886136926427529384),(1549,1080992019110232241),(1550,9335174029561080512725),(1551,9187564044322335940742),(1552,1139544861915447469),(1553,193521630543889),(1554,1094478076094881962),(1555,118210788769875),(1557,995415378108162204),(1558,1612398074985767010),(1559,113811131285550),(1560,1094493471136735379),(1561,1121529913046393045),(1562,842273196279382070),(1563,1094493471136465043),(1564,851282596369686674),(1565,101167352135833),(1566,1094477525197996179),(1567,1089990971155439762),(1568,3039575),(1569,84628054112583101765001223),(1570,1080994218402029740),(1571,1589832797848731696),(1572,508963938403483665),(1573,12618090910408166268950),(1574,12618090910408166268998),(1575,73449401725068866288173190),(1576,27808651550416138681237526),(1577,101167352037427),(1578,1139547609419415733),(1579,75264635363083714307678375),(1581,1089988771796639923),(1582,1121523865061171369),(1583,1139544858761240749),(1585,106115220611121),(1586,1080994218401956011),(1587,1094478076094660755),(1588,134704335896755),(1589,1121529913046163637),(1590,105565331259408),(1591,792729753094529159),(1592,70729097265498520043225243),(1593,7121294495598012334134),(1594,103366643761299),(1597,7969961822627082592394),(1599,9298023808193931870364),(1600,9298023808193931911324),(1601,6899906535768877908119),(1602,788223404620783751),(1603,73148055835488931839885447),(1604,873796744135131270),(1605,8966135548799832473746),(1606,9187311815255613735056),(1607,8486470663288824971398),(1608,96218677297201),(1609,1094498968963571890),(1610,1094498968963571893),(1611,73450582456316567458594962),(1612,1117012018828214457),(1613,837768498281513018),(1614,36574175471424533738758161),(1615,981902926401323098),(1616,76473265980763713637466300),(1617,73147133372170714242826386),(1618,75264598406562216347639958),(1620,599232499111764944048062873734),(1621,9187577558973266985127),(1622,9335151499467107565724),(1623,5132053817913626334644123978662043),(1624,6862837375892594237487),(1625,15369437304),(1626,1058470170803388525),(1627,1085473625619234989),(1628,128107534688406),(1629,8670992152169989972178),(1630,9187577545776375971992),(1631,134706416558269),(1632,13577348635934797389872),(1633,20106946762926914808466907235166257186),(1634,1139516821147680944),(1635,1139547611231699154),(1636,100615448510550),(1637,599229175598864247485581377675),(1638,963870386017198219),(1639,626471413208890021335142990008),(1640,873799495061913738),(1641,101717107957914),(1642,12282183833),(1643,14020088509751939129404),(1644,85837127803408787347546131),(1645,13651113095330943262770),(1646,9335174031210079281335),(1647,117659959410774),(1648,126456052432998),(1649,113261912899662),(1650,995415378645098652),(1651,193522435817501),(1652,64986847187276621310918807),(1653,120409141239978),(1654,409871551522119706),(1655,8929034874177625145458),(1656,8412584591307564245127),(1657,564559297937638673671957897362),(1658,70729134154481968390389898),(1659,73148055835466941607329927),(1660,120409074057386),(1661,4169446095851568209946),(1662,119859251167322),(1663,6715407572583371309190),(1664,4464630030378501595162),(1665,8117553796213009563823),(1666,4243165518152600313882),(1667,9298276039463032750258),(1668,8634062630277010899082),(1669,1139547610761617589),(1670,103366643761291),(1671,133055739748507),(1672,102816351084694),(1674,58035339234529919429312576),(1675,9335174003719671251113),(1676,12550586515),(1677,105564861235264),(1678,101716571013289),(1680,12765628834750780792858),(1681,1860043827621675046),(1683,76473487157030168680571050),(1684,990912328639144093),(1685,128655746842730),(1686,9335151508261589835914),(1687,9335106460720444039306),(1688,309521584107388850967010287633),(1689,968374534997622918),(1690,58035339212007522172059782),(1691,968374537145409671),(1692,139104060145757),(1693,16617053857904990317674203731435069449),(1694,1121502422369714342),(1695,34760011924705551143452694),(1696,9150422813659485626426),(1699,105565331513422),(1700,136353804386393),(1703,70428415467721786926940354),(1704,1670892643272114214),(1705,1053925882802675799),(1706,1089954680358510679),(1708,136904567341208),(1710,58639839069350577686372486),(1711,117660630564950),(1712,1135022565288525917),(1713,8892199938323725557814),(1714,73146875099735434166681735),(1715,7121276478999942758446),(1716,9039994569494434865302),(1717,4243161012903637917722),(1719,1094498966211616915),(1720,133602945056915)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872382 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc1428211054d 0x1d1435385ff0ac2 0x4b410b80250a3a 0x4cc5148013006a) (w 0xc4112810b0452 0x1d7a09bc06f0076 0x29142ff8909035e 0xff435b86a70bda)) (q (w 0x40c676874b0e8a 0x11044cc8af50e12 0x246c0a58b351042 0x24f43ec892b0ffa) (w 0x37409b885911e2 0xd401280b30192 0x1bc116812d042e 0x1140fd80310076))) (q (q (w 0x1dfc48d41378266 0x52c59a843f089a 0x8b43ec82ab0012 0x95c4ae81fb1256) (w 0x4cc112893f0026 0xec018806f0452 0x42c01a81370552 0x315c1428012827b)) (q (w 0xaac154813d1452 0x8941148133026e 0xec01a810b00de 0xaaa037c5f10062) (w 0xc401d80350422 0x195c170803b06aa 0x195c170410b80de 0x84401d413380de)))) (q (q (q (w 0x18ac48e41378062 0x9413c413d9232 0x96096803b042e 0x4ac5d583e3199d) (w 0xa140a581431776 0x24041538013069e 0x17b40d586fb1262 0x17c419d85eb0bce)) (q (w 0x37406c80d30166 0x89411680350216 0xec01881330452 0x1bc0128563026e) (w 0x1be1eb859a804b 0x251a085c06d0551 0x17b448285eb101e 0xcec466822d0faa))) (q (q (w 0xc42f080250076 0x4ac1aa82aa8257 0xcec2f08211119a 0x94018803b006a) (w 0xc62618980804b 0x10201ac4830949 0x8cc19a403b8792 0x4ae04e83048083)) (q (w 0x5f451387c50609 0x8e453d412d8636 0x4de06882a88267 0x1c4a0d5c25f1349) (w 0x304a0d7cd070322 0x26020fdc5d10c9e 0x19fa124c4c30a02 0xb062d8852316b6))))) (q (q (q (q (w 0xb861c385610abd 0x2f42178c31902dd 0x250a179cc170366 0xbde49f893b0c56) (w 0x1c2c4e3862b19dd 0xbdc0068013002e 0x85414e830285ef 0x5aa189c1cf0623)) (q (w 0x14f40068013002e 0xd0612985388677 0x30521a1c01702c9 0x120c329434f844a) (w 0x256c315895686d7 0x289c106835686db 0x28ec2fd438d8636 0xeae29185630c26))) (q (q (w 0xd5a0f4c1e917e5 0x1c4a1d6c2dd0452 0x158c32f43b38bd6 0x41c00386ba8797) (w 0xff6230861e820f 0x2ce2201c461165d 0xfac4c6442f974e 0x2a2452c8a968863)) (q (w 0x113e3538a968883 0xc2418383250681 0x11d65f785ac88bf 0xc0a269c3e10a31) (w 0x9c154452784be 0xaa229ac25f17a2 0x9e013818f0682 0x146c29dc513152d)))) (q (q (q (w 0x1a322b6c4330abb 0x114c34a457d8c9e 0x1c8c687868e8b0f 0x28041dd8a9c8b1b) (w 0x2dd22c8c4a50952 0x164e18e81d70a4e 0x11aa2cfc4b91895 0x311432845f589ca)) (q (w 0x2612306c78f0afa 0x1832307c4c30866 0x73c10a465b8512 0x192424386708cbf) (w 0xf0c1e086748d57 0x97c12986528787 0x18ac2b182c08d63 0x18340fe857c8583))) (q (q (w 0x1b1e06b82a88d77 0xd0236cc195054d 0x1b9615482ab0322 0x1a02373c2f906ad) (w 0x1ba2375c4dd162e 0x2dfa380c5191372 0x1c8e2c087198dea 0x19d2128c38f04a1)) (q (w 0x15ec3afc66f0cd6 0x1e04309477585ba 0xb1c168833a8ef3 0x194c2418b2e8ef7) (w 0x16840f046538cd6 0xc123bfc1f70bd6 0x2d0c58147818646 0x15c02d8a948f0b)))))) (q (q (q (q (q (w 0x1f4617186708f27 0x1ff606980d90fbd 0x1fcc00980170fbd 0x1c3a407c7f3001a) (w 0x24d400b8013001a 0x5c0068166907f 0xa1c0da81831093 0x341a42cc2ad0552)) (q (w 0x216e16682c90676 0x5c009800d1079 0x9443148f191fe 0x24be06e84ce921f) (w 0x3447880750035 0x1ea432580170026 0x181c2ef8cb30cde 0x2ccc1ab823d0466))) (q (q (w 0x9464d423d8cae 0xcac19783210f53 0x35a40d04935847a 0x133c01e80d5038e) (w 0xe1421b814f0016 0x177430485e10786 0x19d4342863f0c92 0x5ec19080190cde)) (q (w 0x24d411c823d0b02 0x24f631f866e8343 0x5c24a1cb670f7d 0x22024b5c05d052a) (w 0x35a44b6c025068a 0xdd4207896b0286 0x77c4878439099e 0x17841e184070cea)))) (q (q (q (w 0x19bc34286490c12 0xcbc190814f0bbe 0x68411c823d0bb6 0x101e49a8581127a) (w 0x18241e184370709 0x5ec11e86850c92 0x103e49a85810472 0x10de49a85810cdd)) (q (w 0x3c00a8025105d 0xc842038437081e 0x2bda0d0c1a1047a 0xb5c2e8823d8bc2) (w 0xc0a203c1a105ba 0xd14203440f8642 0xb3416b85d11572 0x2ae2203c1a105ba))) (q (q (w 0xb5c16e82cd068a 0xc8434644378342 0xb5c21b823c8873 0x312a11ec1a105ba) (w 0x10de05e84b50d2e 0x2cb434bc14b0a1d 0x1824324840d0b82 0x18043468691121e)) (q (w 0x8cc0d082cd0bc2 0x1806203823d065e 0x182420686490d2d 0x684197868d0cce) (w 0x199e203823d0466 0xc1437c80a71a11 0x199c675811f03aa 0x68416685db0bbe))))) (q (q (q (q (w 0x101c11e832f0b9e 0x1f5c03a89068ccf 0x684166896c8d2f 0xcbc34886670c02) (w 0x21120d0c407047a 0x6a11ec70709ea 0x3437d44078026 0x18064988013002e)) (q (w 0x13aa333c01719dd 0x24d62308ae30b22 0xef61de83c512c5 0xee61dc83c112c5) (w 0x27c0b483e91a9d 0x100c4b186230aa6 0xe14604848d109a 0x29fc49a8a95077a))) (q (q (w 0xef623084eb15c6 0x2e921e0cc890949 0x75c293496b84b6 0x26960698082931b) (w 0x26e62a1853f0cd9 0x2c9211fc1bb047d 0x27661b4836706ee 0x276e18e81d50a4d)) (q (w 0x2aaa4f5c25f0c45 0x8ac4204a1d82fa 0x3341554a3b844e 0x58636d8160947b) (w 0x189a36dc341054d 0xe5a52cc2611516 0x204a1cbc6a10e06 0xc2c18f8a890a02)))) (q (q (q (w 0x2a360e98c3a94f7 0x11aa54ec1930d49 0x1baa552c62710a2 0x245a375c9e10e66) (w 0xb5c3384aab8bc2 0x944534ab18c86 0x151e27a85469573 0x2bf2573c63f0d1d)) (q (w 0x86c2204aeb884a 0x2bbe29584e28883 0x1f22582c0a704c9 0x2c7647c8b1780ea) (w 0x2c862f185310abd 0x2ca665582851625 0x2cb614482870d19 0x306a599c5230c2d))) (q (q (w 0x2cd64db893d078a 0x24f457383c51721 0xf143384b3d936e 0x2d0e5f2864b0b12) (w 0xa9a5a7c2571749 0x15225a9c281050e 0x62c5954b5b8716 0x2dd6640830696bb)) (q (w 0x2f0a5d3c44d0c29 0x7d419c4bab83b2 0x126a5d7c3050612 0x256a5ddc35b06be) (w 0x13cc3404bc38866 0x2f9618a881097b3 0xe145f7c5830ce9 0x12c42118af49807))))))) (q (q (q (q (q (q (w 0x10943ea44238712 0x2562258c9950f8e 0x146c28c84330966 0x14041f08c22932b) (w 0x306624686b09827 0x23ea60dc4b50fcd 0x146428e84f3084e 0x121c1e284ce9853)) (q (w 0x171a61dc6710cde 0x112c3f14c4589e6 0x2a3c3f3444b8566 0xcfc3f042b38566) (w 0x4c4244a8f8fce 0x18fc3d048498306 0x3166691873e8f43 0x8d611a823b0a71))) (q (q (w 0x199a630ca231275 0x8645a046679276 0x4c0b282a69683 0xcfc4e44c77801a) (w 0x234263eca1f18f3 0x124c2598a2f067e 0x21ec6028874994f 0x2ce2667c86f10d6)) (q (w 0x2c25a0cb410a26 0x2ce2058c0990922 0x249a623c425188e 0x1f2a677c95b09e6) (w 0x2caa689c7db09e6 0x9145254d1f8322 0x348e2bb86749497 0x1e02692c3411689)))) (q (q (q (w 0x101a6a1c0130682 0x14e2203c00d002e 0x14e463b4d45850a 0x352e00483a898ef) (w 0x4da6a6c3271319 0x19c2162c2c504ae 0x1ae40824d4f8d62 0x1ae604981058d36)) (q (w 0x282e26f8a0b09b9 0x94650689d504a1 0xc126abc38f0a9d 0x12cc32e4d5b84b6) (w 0x241232ec9071212 0x1c1a6b4c9030b62 0x35b6009800d002e 0x4c00680170e09))) (q (q (w 0x25542798924802f 0x35d620486909ae7 0x29520e8c1d118ed 0x300a52ac38f0a46) (w 0xc9c29c4c77983a 0x190e321866e9aef 0x19ba221c4430ded 0x13d44054d798c32)) (q (w 0x27164e2867c9af7 0x21226bec50f0d21 0x36060df8d7f83e6 0x27c430682390a71) (w 0xcbc0fd4d838642 0x22cc1e588b69b0b 0xcac19d43cb915e 0xcac3c74d87865e))))) (q (q (q (q (w 0xa2c3104d8982fa 0x363606482aa9b17 0x4da0e8c18303a1 0x9025dac0d1176a) (w 0x22ca6c7c17902fa 0xfac0b84cb19962 0x8cc1ab4d9186ca 0x5e49c80169b27)) (q (w 0x36563f684c31211 0x1eca6cbc4c3116d 0x365421387d90986 0x31526ccc5190a36) (w 0x944a14d9b858e 0x367e424840e9b3b 0x101a6d0c9f10682 0x130c4b044078f9e))) (q (q (w 0x365c3f24da38ffe 0x369628088209b2f 0x369e40885011215 0x147428c84f309fd) (w 0x36642798da29b53 0x1ffc25a891c9b57 0x36966d289609b5b 0x1c626d4cdab1b51)) (q (w 0x5e40d981bf17a2 0x10944b94dab8592 0x25ce28c851b1b2a 0x1f644ac8a0712a5) (w 0x256458d89529b2b 0x36c625a87f49b5f 0x250a6d9c10d060d 0x35ac483494382a2)))) (q (q (q (w 0x36d647c881111f6 0x210c49383e11251 0x236c4958815125a 0x24144fe890091b7) (w 0x36de3f689090f8e 0x1a0a32cc6591301 0x1a026dcc90b1ad2 0x36ee48e891b027a)) (q (w 0x35cc493821b0109 0x21633c84f31a26 0x133a6dec5391411 0x24f44db8b730b06) (w 0x133c6c38b729b7f 0x26dc61d83c515ce 0x36126e0c63f127a 0xc744c64d8582fa))) (q (q (w 0x249c62289569b87 0x2dac62d4dc592b6 0x4542838d29060a 0x12a40158c8e96d7) (w 0x156c3134c5b8556 0x35e26e4cd3d1b8f 0x15544b14d798aa2 0x12842af4dcb96fe)) (q (w 0xff46e586650546 0x35e62308dc91af2 0x30a26e3cdc7054d 0x36a4689892d1616) (w 0x14e442d4c299b32 0x2145e14d998586 0x21628e85191a26 0x6be0bc81af1351)))))) (q (q (q (q (q (w 0x1c4a42dc2c310b5 0xb340d58bc38ab6 0x36a612f82a9159a 0x372606b80df02d5) (w 0x32a26e5c025116d 0x129c4018bdb0056 0x347a654c4ab094a 0xe1c6134d1f82f2)) (q (w 0x28a40208d24984f 0x135463d4dcd859a 0xdf41c180090056 0xd040c18841144a) (w 0x2d1465b82ab04a6 0x94c0964dcf9b9a 0x4b42ab8718825b 0x2f8a6e8c5e3059a))) (q (q (w 0x1c642c4837b078a 0x2f8e1668b4504a6 0xd0417b89871261 0x374e129801703de) (w 0x263c3ea8473130d 0x5e4391498f8fb2 0xcbc6c947238592 0x18244d38ca09b27)) (q (w 0x2b0a4d3c5d10466 0x269a650c539001a 0x9ec5a78ca1065e 0x17740d082e51402) (w 0x60c006834285cb 0x35e456d41838026 0x15446e082ab0c3e 0x24f44db857b0aae)))) (q (q (q (w 0x317c3c743438c7e 0x26dc56d861e8aaf 0xcbc61049a78c7e 0x12a41dd84d49843) (w 0x18fc6554c5f894a 0xde41f98a9e9af3 0xe8463d84d512f2 0x27f43df43a18012)) (q (w 0xfce45b88af1166 0xcbc2e6864f1841 0x2cac0dc80fe8c9f 0x3fe5bf86710c96) (w 0x19424bcc9971151 0x59a01aca73006a 0xd9c40182c90a6a 0x16a45a78ae51092))) (q (q (w 0x15c4f885ef1b86 0xc84293825f060a 0xd42c8868e93fb 0xaac0d9834094e7) (w 0xc844f88cc50552 0x32861648ca09b87 0x6aa6eac7231b99 0xe9a6ebc98d0e26)) (q (w 0x902250c0290942 0x15dc5bf4dd983fa 0x363c1458bd68aef 0x28a45898b2a9bb7) (w 0x29a62b18a689bbb 0xaac22e81b71769 0x2caa6efc0d1094a 0x33022b4cb450ad2))))) (q (q (q (q (w 0x1f6c3e987d50b62 0x253c1b68cda9bc3 0x16c420d4de392ae 0x25143158cd68837) (w 0x335e4a3894d1292 0x7aa6f2c21b1891 0x27bc0968dc70026 0x97c15485e31966)) (q (w 0x341a6e3cbd10322 0x97c5e8812d0ab6 0x14045d94de78bc6 0x1c1437e87070e1e) (w 0x205c6b64de9938e 0x18ac2598bfa902f 0x25344a488191226 0x24c666d89309adb))) (q (q (w 0xc844f88cb71a49 0x1efc0128b9c99b7 0xfa41c94b9d804a 0x14042a64d2586ca) (w 0x12d448b44ff89fe 0x10cc40e454d8ff2 0x2a244934deb8f6a 0x354e6a989149bdb)) (q (w 0x22cc10d85010ad9 0x22e43df88b11012 0x12d4453456d804a 0x17946ce4def8fca) (w 0x1f7425a88129b3b 0x52c6ce856c9be3 0x376c337456d973a 0x37944ad47198e32)))) (q (q (q (w 0x256c42a8df38fb6 0x15b60a8856c9beb 0x37de1c9819919a1 0x24d21f9c3f30fc9) (w 0x288e230811d1446 0x100c62f8cbb16e5 0x2bf440c4cbb88c2 0x1f763ee881d1042)) (q (w 0xb344ec81731b31 0x9220b9c7110592 0x22d445b88090c56 0x366601287e51172) (w 0xde41e185d90c11 0xbcc2c089e3099e 0xb346e680411a7a 0x341c42880dd0192))) (q (q (w 0x176c096827b1b52 0x3752179c25f0bba 0x171c4224dd58bba 0x34c05986fd1992) (w 0x1f6403a89089bf3 0x1a5c2e38b1c9bf7 0xbdc018469794fa 0x2c5a53ec80f03de)) (q (w 0x147439f89d5092e 0x35846d384ff087e 0x80c1c78d6c962f 0xf40e385610cba) (w 0xc2c1a983410546 0x33ac184837b0706 0x13ac571805b0a2a 0x12645a4843f09de)))))))) (q (q (q (q (q (q (q (w 0x1cfc4ea80d90f4e 0x2c5c28c874312ea 0x52c05981430ada 0x1d4a01ec14f1a92) (w 0xf44208dbb0472 0x2c5c28c874113c2 0x176c53f812d0726 0x35242ee814b0bbe)) (q (w 0x2cc65b814f1baa 0xbcc0a180d301b2 0x23ea01ec2050ada 0x241c3f6883b009a) (w 0x2eec50c838f1206 0x1b7a101c7a70932 0x71401d465d8812 0x2c614680b08077))) (q (q (w 0x280a085c0dd0215 0x3243fe41c59a8e 0xef629f83bc851b 0x1b0a36fc14f1405) (w 0x941a346c3804a 0xaee00a82ba868f 0x3612141c4930505 0x5f432747fd8342)) (q (w 0x4ae04f812a8c9f 0x1e123bac1790ee9 0x684391478584a6 0x7ee0be81fa8e47) (w 0x7a258ec15f17e5 0x7d442c41e982be 0x2dae1948b6a90b3 0x2c4a25dc0250975)))) (q (q (q (w 0x28a45944b139452 0x236e48f88da9653 0xaea026c0250099 0xb0c1c642bb8032) (w 0x1a5e3d78696871b 0x5440a5803d0bbe 0x15b41798dd51a92 0xf6059814f040a)) (q (w 0x1c1c3858be7138d 0xa7c1824bbb8dfa 0x15b40a1803d06a2 0x147427f8518807b) (w 0x15b401e89f689ff 0x351e01e814497e7 0x20fc33382f71261 0xc0c11c82450a72))) (q (q (w 0xaa2498ccb706ae 0x4b40f0893105f6 0x28dc6a3811b0bb6 0x2fcc3d785190e7e) (w 0x35240a585dd196e 0x8142b682f31baa 0x37ea01ec03d029e 0x177c3d78db50cb2)) (q (w 0xabc6a380f9023e 0x35240a8814b007a 0x8142b682f31baa 0x63c141403d829e) (w 0x177403682ab1b9e 0x81424980dd029e 0x17ba01ec56d007a 0xe4c586805b083a))))) (q (q (q (q (w 0x133c1b983bb0786 0x278c6e38cab0c82 0xc245e885350cae 0xbce12f8305063a) (w 0xbcc6f3863d1a0d 0x50c18283090636 0x97c0a782a91696 0xc140a18da885e7)) (q (w 0xbcc42d8351131a 0x7cc56942f384be 0x374436d43bb982a 0x332c1c9463d8eea) (w 0x196653f8d910c83 0x1a5c25588271b59 0x1ebc28d874113c2 0x35642f284b10cb2))) (q (q (w 0x29fc69286408db7 0x2a246f287d28c83 0x209e6e289168eeb 0x2143a089e10eea) (w 0x2e9c3e547759be6 0x26fc61187d70f92 0x1a043d287ad146e 0x36b42a68abd0c52)) (q (w 0x19043d787750956 0x34c12286db0bde 0xa9c18580b301b2 0x6e42c18bd70556) (w 0xeec31e8be31b56 0x52c6ac87190ac2 0xf4179814f02a2 0x299a31ec2050ada)))) (q (q (q (w 0x217c17b88170b62 0x1f4a36dc83f002e 0x8243ed87d51636 0xc1c1858db900ea) (w 0x2c5c1c98ccb00b6 0xf417984b114fe 0x1d044f082050ada 0x53c31e8d4909fe)) (q (w 0x364059814b02a2 0x2cc34b871981a6 0x5440a78d490bd2 0x15b4179863d0bc6) (w 0x1b9401e814b040a 0x1d044f086db02f6 0x17a41dd812d09fe 0xbcc0a8814b0bc6))) (q (q (w 0x3524102856d007a 0x37e23bac14f0c7a 0x9040ee86590f5e 0x5440a58357060e) (w 0x34c06c8bcd05e6 0x374c32c86969263 0xc2c5dd81dd0612 0x2cc06c80d31262)) (q (w 0xf45e6820505e6 0x352427f874312ea 0x15b42f2814b029e 0x51431e877502a2) (w 0x364069816689ff 0xdb234bc1450cb3 0x365434086830836 0x25646f189468837)))))) (q (q (q (q (q (w 0x1f642198dae9263 0x263e219898e931b 0x2a5c2ff85631289 0x24c44c6c98d131e) (w 0xc1410b82451263 0x25d420d830b06ae 0x1d0c51b86a713c2 0x21439f87450e82)) (q (w 0x1c6220dcdf50f5e 0x1dd427f841b0c82 0xbcc31e814f1a92 0xf40a58151040a) (w 0x106e06980d90ada 0x11b4240837f179d 0x106c0a244ff9a12 0x1a9c4ba89308837))) (q (q (w 0x1cfc3a28743146e 0x352410b85191bea 0x91417d8b2906ae 0x53c0a882a90556) (w 0x47c3d7814305e6 0x81401e814b0ada 0x3c25d463d8836 0x52c31e8df70bd2)) (q (w 0x106c08b811b02a2 0x300426f44bb8ada 0x236c0d989c11bb2 0x30a41ab8d490e7e) (w 0x179417d82ff1652 0x1ebc07c82a90556 0x47c25d85e30a5e 0x5440a5841b0286)))) (q (q (q (w 0x15b401e82f3029e 0x1344a7441b840a 0x12ee4298917128e 0xd4426fccd30609) (w 0xf8231ec41b0ada 0x1f5c3e687d90f6e 0x263c4c6821b0fba 0x1d0c4ba87450d4e)) (q (w 0x12ec3fc43e19bea 0x27546a483e112ae 0xf8639f8a371382 0x24cc4aa8c1312a1) (w 0x253c4a9881b109e 0x17a46da8d210fa6 0x2704580835f07c2 0x1ebc042873f11b6))) (q (q (w 0x352414880f9023e 0x53c0a8814b0c7a 0x8142b6803d05e6 0x21620d82cd055e) (w 0x211c46f8c130f9d 0x5c33388170a66 0xc145e6834103de 0x11cc28f8a1887c3)) (q (w 0x37ec4c2813d06da 0x236c58085e50962 0x3e408f87af0a32 0x2142f18df507c2) (w 0xb2415781510296 0x53c6a483510586 0xf4179841b059a 0xa0a01ec2050ada))))) (q (q (q (q (w 0x21606e811f19ee 0xaac154825d1346 0xf42b6806d01ba 0x66408b817285e7) (w 0xc744ed8dd7060a 0x2b34154885b059a 0xf406e82f304be 0x16842be403d8ada)) (q (w 0xc140f982531b06 0x5ce01e83211772 0x7f40f08d830605 0xbce190812d0afa) (w 0x46c17985931b85 0x331410281730286 0x13bc6be4173807a 0x33440ee805b18ca))) (q (q (w 0x1924267837306f2 0x6fc337867514f2 0xeec424825d0366 0xc844f88bb9060a) (w 0x684662814f0296 0x11d454f85ee85e7 0x102420681691bee 0x1a44355850f06ea)) (q (w 0xaac15481fd03e6 0x47c08d81171b86 0x6846c782f30286 0xc841028cc502e6) (w 0x5ce0a8814b007a 0x1bf2179c1f71091 0x27ec11e89bb1a0a 0x1f6211ec11b01f2)))) (q (q (q (w 0x1f5c3e487cb1a02 0x245c6b5881c87c3 0xf8220dc957124e 0x10ac3e587b509ea) (w 0xd0407c85d10836 0xbcc1818ceb060e 0xb342be8d490b5e 0x53c0b982c90586)) (q (w 0xc844f8814b02a2 0x14e46cf4173807a 0x106e6c786ba87c3 0x81434682851689) (w 0x177411c87a90c06 0x544102841b1b26 0x12ee0b9803d06ae 0x14ce45987090f7d))) (q (q (w 0x176c1208d8f00bd 0x8141ab84bb0c9e 0x17e0a88173007a 0x86c120c5631891) (w 0x22bc45b87bf0977 0x1ea22b6c0251166 0x1322e8c56d1a3e 0x1cfc4ea89c1146e)) (q (w 0x1f944548979161e 0x22bc45a882d116e 0x9445888a71142 0x2e742e8404d9a92) (w 0x352402f832b065e 0xf40b98151029e 0x174629186fa80bf 0x180e2ed85e30ad9))))))) (q (q (q (q (q (q (w 0x16cc2b785711985 0x10ac624860f03ca 0x1efc3f28c9b0436 0x22d441688ab116e) (w 0x9445888b31142 0x18f40fd87a88c7b 0xabc16482c306a2 0x5cc01e860300be)) (q (w 0x17e0a78d4902a2 0xaa4454814314d9 0x184c3088245089a 0x148c39f8a31146e) (w 0x22d43df88af1332 0x9445888a71166 0x18a42558bd70d0e 0x2cac65580ff0366))) (q (q (w 0x54416681791a3e 0x17a45b340ff8342 0x54431ec0250f7e 0x8140b980ff0ad2) (w 0x3fe01e805f059a 0xcae1958d8f0d95 0x5441958d9d01fd 0x17c0d08173040a)) (q (w 0x16a45e1405f807a 0x47c08b82ad154a 0x97c29383050286 0x35242b640ff8642) (w 0x17c07f8151029e 0x3fc0a8863d007a 0x15b20b9c05f007a 0x5445ce456982a2)))) (q (q (q (w 0xf402f80ff0c83 0x1674389417382e6 0x370461d8dbf0532 0x5cc16683430c7e) (w 0x17e01e805f029e 0x16420b9c1f303c1 0x1a3c20889a31a1e 0xcac06e80350afa)) (q (w 0x17ba01ac32113e2 0x45c51081990742 0xc1402b8d2f023e 0xd412f8acd0a4e) (w 0x124c15d80dd0642 0x15a401ac14f02a2 0xaee102803d00be 0x13d42a389c312e5))) (q (q (w 0x18f415d43a19616 0x17c102803502a2 0x946cb42bb807a 0xf410280350576) (w 0x370a15dc14f00be 0x27c42c985479942 0xcac30185698642 0x178c10280dd02a2)) (q (w 0x32a401e805f0576 0xcac15d85e30ad2 0xf402f80dd02a2 0x32ec6474593840a) (w 0x93c647460388c2 0x2bcc1d08d96849f 0x180c127843f0ada 0x17942f185690b26))))) (q (q (q (q (w 0xf4102832b0576 0x5440a5805f01ba 0x27c42a3424f829e 0xb940fd42bb8642) (w 0x4b42ee82bb02ee 0xaee2ed832113e2 0xb96154878318b5 0x37412782bb0c81)) (q (w 0x93e102803d00be 0x370c12e80850775 0xe8606e82ab0552 0xe8413480a31345) (w 0xcac06e82cd0552 0x35e22a3c1510342 0x68415585470686 0x8140a7824f059a))) (q (q (w 0xf602f80dd007a 0xc1a02fcb6f0929 0x7f42d08dc30286 0xc842be8cc50836) (w 0x3312127c1510656 0xbcc0fb8d830592 0x15f44f88bb9060a 0xd9c30f432b8642)) (q (w 0x106e29181348687 0x151e23a85e507dd 0x20222b4cd41114d 0x7ba2b6c8a909f2) (w 0x248a2c9c31d0636 0x180e24c8c4b071e 0x85231ec22900fd 0x62c59582a705f2)))) (q (q (q (w 0x18f41ab817900fe 0x1de231ec2c9007a 0x16c4291818518a6 0x21d4160c2c10c56) (w 0x21e443e887710fe 0x80c6dd464190f6 0x27544e08a3713c2 0x80e4b9873f0e82)) (q (w 0xc1a347c2a30601 0x50c34746ab856a 0x83c35581930d4a 0x52c148804d06aa) (w 0xabc53e468f829e 0x1aac189804c8d57 0xa4434786cb06ae 0x1ebc01e807f0c7a))) (q (q (w 0x14ea026c14f0296 0x254c3ec89950866 0x14ee48d896112b2 0x22c445c85b11165) (w 0x18ac4a445338a66 0x11cc1b6851f129a 0x183c40744739302 0x67228fc2f7002e)) (q (w 0x25d433188550c56 0x26642198743130a 0x11cc6898cef0d1f 0x8340ec8cd088e7) (w 0x14cc08f8ceb14fe 0x8b46a48217004a 0x4840668de8841b 0x289c18282a503b2)))))) (q (q (q (q (q (w 0x25d436d8dd3071a 0x8943a0874313c2 0x1f6a066c15306ae 0x37ac280895b1332) (w 0x14cc06685190a3a 0x54c1ab822d042e 0x158c280897c819b 0x244c40987c90b62)) (q (w 0x4f448e8917122a 0xd5c11680cd0966 0x834012807f02a6 0x1fc1ab804d0c7a) (w 0x54c22a40cd807a 0x14ec2d88da50e12 0x25844ac89530fb2 0x85c11680cd1236))) (q (q (w 0x33601e807f06ae 0x83628f87cf1091 0xabc6cc831319d6 0xc1c0e7820c88ab) (w 0x115401283f3022a 0x92440b420d855e 0xc4c17b885f101e 0xb2c16182af1b32)) (q (w 0xd54161820d02aa 0xc4c6e5420d8596 0xb0c1aa820d03de 0x1fc31e804d019a) (w 0xf403f85eb007a 0x22bc12087be809b 0x229a066c0251166 0x9406681ef8966)))) (q (q (q (w 0x1fc2f3804c841b 0x1c36e404d807a 0xbdc5fd885e8483 0xc2c18d831d102e) (w 0x304c40442f79a92 0x22ac450882d0f7e 0x9445c88b51166 0x108217bcd4905ee)) (q (w 0x254c41083138b62 0x352417b896112b2 0xc2c0a5814f02a2 0x2024259831285ef) (w 0x22c445388b91166 0x179c17b4313804a 0x13431e803d00fe 0xc6c18e8af6809b))) (q (q (w 0xafc12442f7921e 0x21c4412862b0d3a 0x92618b831910f6 0x20143158bfb068e) (w 0x178443d887f0fc2 0x178443e83490522 0x53c6a4814f0296 0x2012026c03d009a)) (q (w 0xafe43d887f17ce 0x2f4222ac5e1121d 0x1c840d58d07071a 0x3321c6c25f00fe) (w 0x3524487851f845a 0x85c01e804d071a 0xf4026838d1b96 0xe3448785eb029e))))) (q (q (q (q (w 0x2022299c03d009a 0x158c0aa866307fe 0x22e445988af07e6 0x35240128155916e) (w 0xe341ab82af0596 0xfce0268533007a 0x2d1c1ffc5ed1149 0x22cc45c85b10a67)) (q (w 0x15a42b180251162 0x9445b88b3115e 0xf41c6890f0bce 0xc4c45b453b809a) (w 0xc2c29d8153004a 0xe3448785e707e6 0x243c2f5804d007a 0xc4e026803d071a))) (q (q (w 0x6ac2f081af1689 0x6be2ed871304be 0x134189803d08aa 0xa9a026c3130bba) (w 0x1dcc122896f164e 0x148c2d885fb0756 0x21ec43b85630c56 0x21e443e887f10ea)) (q (w 0xc4e10b8355007a 0x1b41c6c7530c81 0xeae0268313007a 0xa0a1f9c03d00fd) (w 0x37403682ab0326 0x17ee1f9804d0a77 0x18f61b183771631 0xc4e189803d0719)))) (q (q (q (w 0xe3611282290f51 0x95406e821117b5 0x19062fd838d009a 0xc4c32080dd0551) (w 0xb044574313809a 0x9445a88b31162 0x9445c42c18616 0x19041608dca8c83)) (q (w 0xb0618985fb06ae 0x13e0d2804f1639 0x152c2ca85971982 0x9bc4b78a310d4e) (w 0xf2c52887950f3a 0x16c4291879703ca 0x22bc64d862b0ac6 0x22d445988ab1162))) (q (q (w 0xeac10280251172 0xb2416182af0bf6 0x6962fd8dcb0582 0x14ca137c03d121d) (w 0xff42b642c19b2e 0xc4e33f86830c52 0x22c42d885630581 0x17ec13780251172)) (q (w 0x140421986a88583 0xc4c3df83ab8f5a 0x54c0ab830b1012 0xb04162838d06ae) (w 0x22e445885b104de 0x17ec389804d004a 0x94457404d834a 0x22ca026c5fb009a))))))))) (q (q (q (q (q (q (q (q (w 0x17ec0268157804a 0xabc6cb8154809b 0x942fd804d0596 0x9ba026c5fb1b96) (w 0x13602685fb0bce 0x158c26184330b85 0x22bc3f287bf0c56 0x5e45ae4155916a)) (q (w 0xcb41128356834b 0xb161648d1e8583 0x21f2189c46109d1 0x17ac1f9432d807a) (w 0x9245fd404d809a 0x1f841a3862b0986 0x53c01e880510f6 0x21fa124c3490522))) (q (q (w 0xcb40a58249007a 0x1340d7826e8493 0x6be02685dd0492 0x6ba124c2c90349) (w 0x165a026c04d0bc2 0x28c42a58595009e 0x26ac317879512de 0x91425c8a510cc6)) (q (w 0xabc165840f0fc2 0x79460a85af05e6 0x15f435d852302ee 0xbbc09688770c1a) (w 0x21ec438832113e2 0x13e43e88790ac6 0x13c3278d67049d 0x21d4026803d10da)))) (q (q (q (w 0x1634539404f807a 0x174c179840f053e 0x15f435d8177182a 0x27c4096832b0c1a) (w 0xd541d041af8642 0x3682127c04d009e 0x93c66286cb0592 0xc8402781af0c9e)) (q (w 0xd407f404f809a 0x13402789fd0bca 0x36841618cda809f 0x4ce190813303f6) (w 0x59c06c82bb01fd 0x189c02b83671006 0x97c2938713060a 0xc8402781330bb6))) (q (q (w 0x83c513404f809a 0xc4207fc3210d76 0x1b2c164857d05e6 0xc844f880ff198a) (w 0x3fe026804f0bce 0x84c0e789a91b41 0x97c2938713174a 0x13c2f080ff0bce)) (q (w 0x1882027c04d0642 0x1a3419d85410a72 0x13c13740ff9842 0x9410688b68267) (w 0x87c0d3869c83f7 0x22bc3f287bf043a 0x22dc45988ab105a 0x53c012834703f6))))) (q (q (q (q (w 0x13c1a4829102a2 0x22da0d3c133040a 0x85c28f41ef83de 0x2bf421283fe83f7) (w 0x326c07a82af049f 0xaee3f288b7115e 0x326c15d82cb01e9 0x9445b81fb09fa)) (q (w 0x4cc0278249009a 0x2e2a0fdc04f02ae 0x1a2c30f88a909e2 0x1cfc31489c107fa) (w 0x2d1c28e85c30b5e 0x22c44528563084a 0x1c4c01288b7115e 0x4cc2f381fb0bda))) (q (q (w 0x55c026804f034e 0x354430b41fb809e 0xaac122843f030a 0x3441658137094a) (w 0x22c43f285230ac6 0x130c01288b5115e 0x69c2f381fb0956 0x13c6e5804f0266)) (q (w 0x377c07a8c9a8577 0x943f282cb02a6 0x372c02684ab0986 0x40e0818cfa8593) (w 0x13c15d8b4f0591 0x4cc0d385e70e26 0x13c0ab81fb009a 0x13c2f08132809f)))) (q (q (q (w 0xe1c1e88b08809f 0x18b42af86a30dfe 0x15842b8856f0c5e 0x10945a38985053a) (w 0x21ac43d82af081e 0x219c43c8877145e 0x7dc43e8871104a 0xf42d78cc503ca)) (q (w 0x6bc2be86bb0c1a 0x178c09683210a62 0x4ce027804d0bd2 0xf46a4898110f9) (w 0x13c415782cb006a 0x34b45a689ef0c52 0xc1402b877f03c2 0xc84099825f0a4e))) (q (q (w 0x9bc026804f0bc6 0x13c2ee804f0bd6 0x13612e86c6806b 0xa0a027c50109a5) (w 0x4ce06e82ab0332 0x18f20abc1cf1091 0x37820d3c37306ce 0x31220d7c56314de)) (q (w 0x256c3ed8da310aa 0x22e40aa88b283f7 0x9843634155916e 0xb262f387128577) (w 0x35c311848918bd 0xb2e2328c3104c2 0xcae08d814916e9 0xcb64e482bd0fbd)))))) (q (q (q (q (q (w 0x232446684bb0f81 0xaf46034347867e 0xe36547834710ca 0x234c467804f1015) (w 0x22ec4628831119a 0xcfc50d82be8743 0xafe1c681490742 0xafa1e5c1b71449)) (q (w 0x13b21e8c0351a92 0x1fc21ffc3e9023a 0x35cc49188c3135a 0x85c10181fb09e6) (w 0xc2c2f382150bda 0xa4418483070546 0x2cc1778d49006a 0x46c0a280b3104e))) (q (q (w 0xd4239832d03b2 0x335a0fdc3d11a92 0x85c35389e1035e 0xf5410a87450e82) (w 0xfa41f5830b0546 0x332c6758309028a 0x6a0d7c11f03b2 0xd40d7832d0d1e)) (q (w 0x6be0fd83d11a92 0x332c4c283e90961 0xdb43fc8705057a 0x7ec08f81af119a) (w 0x1fea0d7cd49006a 0xaf41a587ff0dd2 0x4f4625819c83f7 0x25d40fd86610cc6)))) (q (q (q (w 0x1d0c46d89d513c2 0x1ebc28c873f0e82 0x51405981490742 0x43411e413d9a92) (w 0x4f40598826833b 0x4f66a4819d028a 0xc24151832b0429 0x20c0fdc14503b2)) (q (w 0x6bc09e811f14fe 0xbb2101c3d1006a 0x29040fd8a7f02e2 0x80c0d7813d023e) (w 0x346209ec03507a2 0x4f609e81af81a6 0x55402781491011 0x22ac450882d116a))) (q (q (w 0x352401288b91166 0x1e1419c404f827a 0x2c3418281d50e26 0x97c08d814915a2) (w 0x34c55f8acc827b 0xe3409e8c7d1696 0x4f60278d49006a 0x341c5e8821315f5)) (q (w 0x97c39086930356 0x1e14683415593b2 0x7ee12f8b0d0e26 0x80e12f8ac11599) (w 0x13e02781550279 0x22bc3f282bd049d 0x266c44f88b3027b 0x17ba11ec035004a))))) (q (q (q (q (w 0x8f2127c3eb07d2 0x130c15f404f809e 0x13c29d8035151e 0x55406e8ac2857f) (w 0x8f402782bf04be 0x32435282aa809f 0x27fc382415583a6 0x8f60e980c9097e)) (q (w 0x74c51689ff18f9 0xcfc43c42bf8192 0x55415f432b919a 0x2dda0aac04f006a) (w 0x2e2215fc84f11ce 0x6ac1c9434b81a2 0x266a0d5c9d902d6 0x4244d1436d806a))) (q (q (w 0x5343df8221041a 0x836012889f1166 0xe862798b1517b1 0x55402780350419) (w 0x1efc11080cc809f 0x5246bd40cd829a 0x37446085c702ab 0x2b045fa420d8166)) (q (w 0x2e4c4e58cca87a3 0x8344608c791186 0x51405980dd01a6 0x233c4648865071a) (w 0xd1a106c035085a 0xd4432820d029a 0x12cc14188c0841b 0x21ba106c035041a)))) (q (q (q (w 0x167c24b811b16a2 0x6721a3c0b316d2 0xd1c0a28747022e 0x2c3c278828310da) (w 0x1e543cf89d5137e 0xd454782bd0cc6 0xcfc43a856310f6 0x31243dd4347841a)) (q (w 0xd41a3814d12ce 0x83419f88750ac6 0xd1c1418a2e868f 0x13b2106c20d067e) (w 0x16c5818aa50d0e 0x2c3418283090e26 0x34c63e811b068f 0x83412f82030216))) (q (q (w 0x1bfa106c04f006a 0x18b4351896f16b6 0x16cc2da873f04ee 0x2d1c28e8afd0b86) (w 0x232c45f8523084a 0xd042f381a30bda 0x22ec6ae8309064e 0x20c446288bd118e)) (q (w 0x25ea13bc1d90ac6 0x179c07d88cb07ae 0x44c091880b1186 0x9de102827701f2) (w 0xe364608b9312f5 0x2cc13b89c901ae 0x2bac45f40d7840a 0x9de0c585ed13ce))))))) (q (q (q (q (q (q (w 0xf5618383271a85 0x1cfc254896f1859 0x2c3c460843f0a46 0x13d46b58b231196) (w 0x48c40588c30bce 0x9dc1ea80f90226 0x9de2b188c703b2 0x62c17682131305)) (q (w 0x272412e8bf50552 0xd43f380d704ee 0x9de27a85c681af 0x11ce18487811a29) (w 0x4444618d6b1015 0x11ce23980f90242 0x35e01a80d71191 0x81405980d10719))) (q (q (w 0x148c62c438d9192 0x179c27a88cb0a32 0x44c091880b1186 0x231c0c2818b07aa) (w 0x11ca089c2ab03b2 0x13415288c10316 0xe3408989c904ba 0x158c06b81d31192)) (q (w 0x163206bc0351192 0x345400983d5064e 0x28b412981690316 0x12940e982a90556) (w 0x130c46087e701a2 0x22f446384ab0966 0x35e01a88cf01ae 0x8ac4788b930c01)))) (q (q (q (w 0x56410a85ed1476 0xca419183270546 0x46c0598d5d0612 0x14ec00a81d913fe) (w 0x10942f6883c8227 0x1f7c19686fb15fa 0x31220d7c113035e 0x1bec00d85630442)) (q (w 0x32425f89ff029a 0x26ea152c1af03a6 0x74c06484bf13fe 0xa9429d84b31a92) (w 0x74c1c682a8854b 0x6be12f82a5035e 0x23043f381d3026d 0x97c0d784b30986))) (q (q (w 0xd410682a501ae 0x9409e40d7809e 0x35c44f899b019a 0x422066c035004a) (w 0x268c0a687bf0442 0x3340128d9703de 0x9401a80d7113e 0x5641158214819b)) (q (w 0xc241ea83290546 0x540ec811b1aba 0x35e49c80d30e0a 0x35c4ff8d190e09) (w 0x22cc19f8879047a 0xd401280cd119a 0x97c1a3404f809e 0x35e2168144819b))))) (q (q (q (q (w 0x4261ea81d51a85 0x59a066c0110199 0x4de183830504ba 0x46c08b810d0e0d) (w 0x46c08b8704827b 0x4646648a20835f 0x8f62f688be841b 0x1f7a152c45d0c45)) (q (w 0x38c176432d8696 0xcb41c9817102ea 0x21f20d3c493034e 0xcb601a88d1067e) (w 0x7ec4ae4347809e 0x3246a482770226 0x14ec4ff891b0166 0xd1c0278959006a))) (q (q (w 0xd2e5c989088227 0x246c0598d490bda 0x256429d89ff028e 0x13c4a581131042) (w 0x35241a54113868e 0x332c05980c907d2 0x4429d89ff1236 0x24ac0ec830904be)) (q (w 0x13c4ac894b0226 0x29943854113868e 0x13c6e5804f0226 0xd1e06681fa8227) (w 0x13c6e5811b0225 0xd2c08b870a8697 0x13c6e58113009e 0x233c5318276809f)))) (q (q (q (w 0xf5c4eb41139186 0x177c45f8a93084e 0x5243e088c1089a 0x44c40585db1196) (w 0x233c46188c10966 0x14644ef8cce8227 0x177c19f8a2f10da 0xe3606481588697)) (q (w 0xf5627a833f1009 0xf54239c33f10dd 0xd2e2f083470696 0x1eec1c783d716f9) (w 0x28bc43b886d10d6 0x5021eac33f10ea 0x177c02744918922 0x12ec2f083d48977))) (q (q (w 0xd1c089834b0292 0x13c2ed804f006a 0xd2c2f084728697 0xd1c02780350226) (w 0xdec23f8b9e8227 0x268c089434788de 0xd2e12e83d08227 0xf4601a8c7d01a6)) (q (w 0xf421eac44d1665 0x44e02785e10226 0xdb21a3c347191d 0x44e02785e10226) (w 0x13a1e8c5db009d 0x4466544738bc2 0x29fc675813700b6 0x27241c789ca8977)))))) (q (q (q (q (q (w 0x13b421f883900be 0x2ec440584f11a52 0x148c25d830b17f6 0x17e46088cf1196) (w 0x17a09bc445026d 0x232402789a30bc2 0xfac665405f806a 0x13c2ed805e87d7)) (q (w 0xd4467862b0226 0x1d6452982aa80bf 0x148c308878703a6 0x10fc2ed88c91196) (w 0x34425384a5070e 0x12cc26188c10fce 0x234c315805f0956 0x17e0278035119e))) (q (q (w 0x2a3c30882bd149d 0x13c46948147087e 0x18ac5fd8bb1100a 0x21dc43f88750a46) (w 0xc2c2f0833f10f6 0x44c02780350976 0x441f5444580be 0x13c2ed844487d7)) (q (w 0xf2c5da44459346 0x51c5c782ab08b6 0x2a3c517806d01ba 0xd41e5c4ab067e) (w 0x1114261805f0226 0x29b202fc04f0bc2 0xe453b8a4d0a06 0x8ec043872b0e4e)))) (q (q (q (w 0x28ac0ac8499083e 0x22fc05980c91526 0xfa41f18055028a 0x148c53f80111996) (w 0x2dac46088cf1192 0x2edc12e89c88073 0x4244d18038888b 0xe646388cb088a)) (q (w 0x1cbc01786b701d5 0x107c15e823b010e 0x28ac54781590932 0x21ac05980c9071e) (w 0x332c1f48055028a 0xbe19f886d0022 0x8ee5db825d18f9 0x21cc0848b6b005d))) (q (q (w 0x21d411d89a3067e 0x17c2ed8039067e 0xbe01a804f0226 0x177c5da83bf0751) (w 0x51c5c7845b094e 0x2a3c46080d103a6 0x12cc26184ab0796 0x13c0898035005e)) (q (w 0x2a2a017c04f0bc2 0xbc4cd4039814e 0xbe02785e1006a 0x22fa02fc1fb0355) (w 0x11cc4cd40d19526 0x13ac233805f0357 0x7ee089802f006a 0xc14233873d13d5))))) (q (q (q (q (w 0x7ec1b6825f00be 0x13c2f08113005e 0x2edc3c980cc80bf 0x266c12f8ad10bb6) (w 0x44c017805f009e 0xbe02785e1006a 0x67202fc11d0419 0xbc01a811b034e)) (q (w 0x26ea089c02f022e 0xd408d819d834e 0x45c08984b3005e 0x6ac017811f005e) (w 0x124c02f4113806a 0x11ac08d81a680bf 0x97c5728851014a 0x1c4c089802f006a))) (q (q (w 0x44e02785e106da 0xba0d5c0a31add 0xd44cd8113023e 0xbe1e8804f0bc2) (w 0x232c45f852300dd 0xcb2089c8cf1186 0x7ee02785e1005e 0x110a106c9a30975)) (q (w 0xbec1ab423b88a2 0xdb606c8144865b 0x5121d4c00b190d 0x76418443cb823a) (w 0x107e242838487a3 0x8fe11f81c1010d 0x189a152c6450549 0x1c4a130c26108ca)))) (q (q (q (w 0x347417644438bca 0x440918cca888b 0x11ce1f184e888cf 0xd8e1b383630945) (w 0x17e06e805f0289 0xce456b805116a5 0x20d4568830503aa 0x47c2f185eb04be)) (q (w 0x5ac6e48b5489a7 0x11cc5ee44e98a62 0xfa61f4846688e7 0x1ef228fc2331091) (w 0x15c644485338da2 0xafa2c6caa115c5 0x412642bf8b62 0x93651983088003))) (q (q (w 0x5122e1c0d5186d 0x29c423645d3999a 0x18b618a8a888bf7 0xe6e4b183630735) (w 0x34ea317c0ab01d1 0x18f607480eb0156 0x19c45708abb0c41 0x5ec1718a288c83)) (q (w 0x17a422142e38302 0x120424686248c9f 0x15562aa84a68c4b 0x24b2159c2b31105) (w 0x1a3e4aa890b1a42 0x1374354cded1249 0x1aae4f087330d1e 0x3222363c1490f7d)))))))) (q (q (q (q (q (q (w 0x160459f46cb81b6 0x1b762f5890e8db7 0x99238cc1391345 0x2714690426588ca) (w 0x26e455e47478b62 0x19b42a9861e8ea7 0x109449347758946 0xe74067477991f6)) (q (w 0x4946a584a6819f 0x30aa092c9a301ba 0x3742aa477f86f2 0x129c1438ce88aab) (w 0x28241528553195a 0x19b44db85551362 0xa962e1863f15c2 0x1c4c09289b10c41))) (q (q (w 0x26dc31f85c3054a 0x1a4c132861e824b 0x1822132c5eb0e26 0xcca152c58b1312) (w 0x17ac1668713134e 0x18fc0d08d8904ca 0xdd41bb850c84cb 0x154e5f2890a8a1b)) (q (w 0x15565668aa30405 0x162e5bf85811b99 0x14e22e1cd690cf9 0x313a3c1c25b039e) (w 0x1cc35c47879756 0x270426d8d21008e 0xf5c213851b0e7e 0xc1c3c183048d73)))) (q (q (q (w 0x1e5e4d088368f07 0x37e0cc80df1599 0x303c02b811102cd 0x37c141479d8a4e) (w 0x1c642f08a028507 0x1e7e288814b0a22 0x268408881670605 0xa9a088cbab0f0e)) (q (w 0x1e1e12f877b0322 0x22cc48785b11681 0x229445888b9113e 0x1e7606f879c8f53) (w 0x280a10cc219188d 0x4fc27887a90f3a 0x1ea608682948f3b 0x144401285eb0f39))) (q (q (w 0x1e76288814b0f3e 0x1eb63d4813f0221 0x52c44f87191339 0x1f2e0ec81668f6f) (w 0x1f3659b861b0ea5 0x144401287ad0f6d 0x1e763cf879d0bde 0x2cda3cfc7cb0611)) (q (w 0x27aa3d6c481090e 0x4aa3dbc481091a 0x1ea40a28167027e 0xc1a3e7c1dd021a) (w 0x14443e7810d027e 0x14440a5879d0486 0x2ea457087d08f3b 0x14423e7c481091a))))) (q (q (q (q (w 0x25da38cc79d0e32 0x323a3cec8810bd6 0x322c26a800b018a 0x365c3cc40c5966e) (w 0x1cfc2f0814f1166 0x10fc26d89c112ee 0x1e7438987ad018a 0x22a445883d709e2)) (q (w 0x944408243114a 0x316121814b0efe 0x1c641328943121d 0x31612180c5004a) (w 0x22cc62381511961 0x243c2ed88b30ac6 0x22dc45284f10bce 0x31401285e3115e))) (q (q (w 0x2ac09742658486 0x1dbc34a86bf0202 0x7b44b281870eda 0x15846238b470a96) (w 0x33640d182dd127a 0xc2c6c386bd12de 0x1f941fb874b0e7e 0x13345ef8517195a)) (q (w 0x20243a984ab090e 0x22b433c84f10efe 0x228445588a9105a 0x109445785210c7e) (w 0x3fa0c3c1a11166 0xcc456f8b3d05ae 0x2bbc12181871722 0x163c132863f09c6)))) (q (q (q (w 0x22b44528881018a 0x309a062c719004a 0x1d8c26d84d50196 0x1cfc50689c11732) (w 0x3fe1eb84251672 0x3fc44b833d1199 0x17ac2f087ad038a 0x1dfc6958bbd1406)) (q (w 0x158c10c418789e2 0x61e54c818683db 0xca450187a90221 0x4460628719030e) (w 0xc843c785570115 0x8e411983e08117 0x143c2068411054a 0x1c4c3d685ef12d6))) (q (q (w 0x61e38c832113e2 0x167420786190871 0x32743e342198b52 0x222448089050fda) (w 0x26f43de42439212 0x1d46fd87b30962 0x90e2ed81510486 0x3312132c2390a3d)) (q (w 0x186c036840f041e 0x2e8c3bf84d5166e 0x17ac2f087210116 0xa9638c8111018a) (w 0x2254198c34510ed 0x22c23d864501fe 0x338c3bf81870bba 0x1c6427882a516ca)))))) (q (q (q (q (q (w 0x21f207fc0c50222 0x218460387e10572 0x54465686290486 0x179c2ed82191746) (w 0x13c40a780ff0bc6 0x31438c81110642 0x2cd207fc1110296 0x35e410a41118376)) (q (w 0xe0429c81111a3a 0x32b4287832705f2 0x1c4c3498ba318d6 0x18fc06285e10bd6) (w 0x5120c3c71901fe 0x32bc320821995b6 0x177413d87ad0c3e 0x3fc062877f0c7e))) (q (q (w 0x121c3e742438e32 0xcec11f893c854b 0x32bc10c423f8aa2 0x56465e823f0c3e) (w 0x18fc65683270646 0x10340c382430bde 0x314152850f0826 0x32b20c3c71901fe)) (q (w 0x1c4c3d68a091aee 0x1c6407f863f018a 0xcec6de42198efe 0x12046568327047f) (w 0x2b8416c82190eea 0x61c26689b9136e 0x1c6407f863f018a 0x12043ba41879532)))) (q (q (q (w 0x2f7c3bf8cad0ea6 0xc8421c89f10822 0x18fc06281870342 0x32e20c3c71901fe) (w 0x2cf4389864101de 0x27c45ef866d0af2 0xcea077c63f0652 0x138c2e685a31306)) (q (w 0x142c59e8adf01de 0xca44f88b910c7e 0xbcc09c8bb881df 0x2cf456f80ef05ae) (w 0xca45f889f11722 0x18fc0c3850b0a12 0x31638c80c501fe 0x121c1c3843f1631))) (q (q (w 0x27045cc896909b6 0x22cc59c873f141a 0x22941eb84f114ea 0x22c445480c50efe) (w 0x2e6416d40ef804a 0x1b7445740ff884a 0x1f9415e8afd067e 0x22cc21280ff0996)) (q (w 0xf5c44f88b714ea 0x22940778b911162 0x9427888ad1152 0x3cc50e40ef8e32) (w 0x15c0d381e10a6a 0x2c0c39e8c0f0a4e 0x3ce2f0827b04c2 0x15e60780570a4d))))) (q (q (q (q (w 0x3fe062828301dd 0x34dc39e80570339 0x3fc38985ef1606 0x3bc079825f0926) (w 0x156464740ef818a 0x1194061826109d2 0x3bc00580110596 0x7b445940c3818a)) (q (w 0x243c2f188af0bb6 0x229406184f10bce 0x3be012889f116e 0x3742aa8c990551) (w 0x1dfc2f185e704be 0x31407780c30f6e 0xca40868c0e8187 0x1c6406280ef0186))) (q (q (w 0x267a061c0c5006a 0x3be012889f0bd6 0x10fc60584ab0249 0x1dfc07787130c3e) (w 0x22c41eb863f09e2 0x1c6406188a51152 0xa7c50440f3804a 0x19b42bc8cb90e26)) (q (w 0x142c5c88bdf136e 0x30c31f80c501e6 0x3ce01288ad0e32 0x3ce07985e71335) (w 0xc8c19387870675 0x337406f816b00ae 0x37e31f89eb08ca 0x1dec4db8adb0551)))) (q (w 0x27ac06f87131a9a 0x37e31f8cdd04be 0xccc2f582c9134d 0xb340d0803d121e) (w 0x30c31f80df01e6 0x61c719018a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1080962878159519856),(13,657604719695413264),(18,59),(19,68915671629080378624761991),(23,1117019163707097209),(24,544999332760715289),(26,16644579511),(28,116010826260627),(29,128103306305670),(30,12953509935),(32,9187564022332975931565),(38,968376736571383955),(39,1117024664419754118),(40,1099011915244781735),(43,1094478076094898315),(47,120410953146502),(49,100067303096374),(54,1761465),(55,13355924648408021327914),(61,1121530463808970936),(62,386607293668238145668766643469147292467217),(63,1135039060446134318),(64,25942769225118331704216396750799578304220217090054),(65,7158165463547801387146),(66,73147945028910507017592978),(68,122406654118801118360379398),(69,5132063721736688653471193010454680),(75,130869245464505973024653331),(88,134700644655253),(96,12550611091),(97,8966113035201688486082),(102,626471110608410154864590667915),(103,8412683683695116361863),(104,8486466157489234174016),(107,864793942859759680),(119,15503720634),(122,1139516820946280621),(125,409875949568630810),(129,4169446095851568455709),(130,163425615864559321056148537350),(131,222849156487367540645478612998),(132,76472970648196653763477643),(133,14429905074),(136,76473745663680668939722921),(137,7342831510231122973240983493804074),(149,103366643605651),(150,8633945524040772264110),(153,1040449723973435575),(154,34760233285634986286137366),(155,58639839069354977142194310),(158,102814740168732),(170,864770849290018880),(171,8412557569709665771688),(173,80273610948643),(176,2028384577732141402395546015252498),(178,873790146729820294),(179,873792345753075846),(180,873796743799586950),(181,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,1053939631262097546),(186,873797843311214726),(193,1026919682631073959),(196,10846928735012546469894),(203,3936217655110472940055403155513522409217073162),(205,1139544862318100657),(207,864790096179986600),(208,139104932995265),(210,8929061902373466005673),(212,487301465229079083184048208329127470645254),(213,133605830647955),(215,1080966725309087856),(226,12886392910),(230,10994520702001000833034),(232,8412544060560386654376),(233,1515673),(239,1053944579064430763),(240,1053937981860438154),(241,1053944578930204810),(244,247606446115881703097323814922),(245,116009685147786),(247,1117010367815032890),(248,129359047465727611898249228),(253,136354878382214),(257,73450729886136376067539078),(262,73148092607368896418365574),(273,105564861153344),(282,8892357563211104788625),(283,7121262966551994310710),(285,19109680895795185690677187267669344262),(286,105564860956736),(287,76473745663674068514472104),(288,1338782651207984607975840436797446),(292,8929093428670369226921),(294,8080642281020952273050),(295,8855473103705027756171),(296,562165413741641321675455296180960576946210),(306,8892357570357997478059),(307,1089971177462849682),(308,1089973376486105234),(310,74960522106096258035064984),(311,106115355828398),(314,105564861186112),(315,4243161012903637917718),(316,508963938403745840),(317,1974499),(318,1914160141344309296),(326,100615448510488),(330,14429667463),(332,1139547611231781084),(345,9150449851754151936057),(346,101167352037531),(349,1094492919300546707),(351,579393721486876025016562384936),(352,869295894897729693),(354,8929264569304701395113),(362,7121285487298574753916),(368,1040455769877454919),(369,1121522214183026840),(370,4908912641489139218137072927146134),(371,1116998273120780440),(373,1116994424628682904),(376,1000293334364073782189368819741),(378,869294791224598582),(379,869298643609649198),(390,1134992872366907451),(391,120408201453623),(392,56826413437437686773571754),(393,1094495670428688586),(405,131954281660528),(406,7121285486749288890523),(408,128654538260535),(410,9187347846252058771629),(413,124806650757288),(416,8412557571359201657000),(417,134156727894211),(419,599232500292500697545736077446),(421,69520134534379144305860742),(423,869297544769167533),(433,14497276099),(437,1135041812513841332),(438,12282183815),(440,74959009283906837427200087),(454,864791744239296656),(457,7158165463545855164550),(459,2069018727022511956627962493747206),(460,8966104026902922125513),(461,601708682971479263127449272524),(463,1040450275608510671),(464,563013731203350588),(466,1035945575865450695),(467,977398780709625990),(468,8929206034605582499975),(469,1715940185088434193),(470,1121502422705234089),(473,15705333935),(475,28790456408),(476,1094495120404390089),(477,869297544769151130),(478,1094502817254269082),(480,65289927305004256930644102),(481,136903225057464),(485,14698070155),(488,842270998598467723),(490,111829881547431942942285874),(495,12175328519691929477130),(496,76472970675220451356410024),(498,133602676686913),(500,8929210537655454359691),(501,73148683042805687247913099),(502,1053962173398221003),(503,981897982156300426),(504,1053955576194228362),(505,1135039060446208174),(506,1053962173398212746),(509,1504253408134668358),(510,1099011914909573335),(511,120960977592459),(513,1094495120471548039),(514,126941195970631135958482956),(515,810742502202146832),(517,626472924476817990714052501698),(519,1139516821147631786),(525,284758551601751309691830812694),(527,616563056268892241041244569784),(528,563009332955283485),(529,47834058006550),(533,508966137426731025),(534,864793943195304000),(535,4612194984015327518780),(536,1058466323049701515),(539,34760011924705551545983001),(540,1139544861982597307),(541,131955422773392),(542,76473745672675772358877330),(544,309519165923766788923020664849),(545,15436898511),(546,74960485199096212155089048),(549,1116992773347090489),(551,15680295474736128458800),(554,16174759982),(555,12470512451469747757074),(556,194621209362531),(559,68915671624569631903293594),(563,8929210537655118815371),(564,1089990970954121427),(565,981902380739747986),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(569,8634067138824709456011),(570,1090000867967975594),(573,131953610571888),(574,1121523863249158325),(578,1121514518809747640),(584,74054823978158554413744268),(592,119310837670039),(598,1228827),(600,131955220938833),(605,599229175598801197092744413318),(607,102816686727315),(611,8412692696941886718105),(616,136354006220952),(617,5111768928802934171667606820806812),(623,846779546699489434),(625,9335174031210683580598),(638,1139516820879220912),(639,599233709255209296722970951818),(646,138553297944771),(648,138553297944732),(649,3023201),(658,194620672491619),(659,1094478076094898346),(660,1117010361103884343),(662,963865983741968409),(663,16242229475),(664,16242262243),(665,819750799357370422),(666,1094477526137757831),(668,1026919683100868776),(669,118210050842799),(675,73148720008353628869181578),(678,1080981568514555993),(681,9298086840439994327101),(683,9335151511563211866289),(686,4612194984015327526960),(692,9150548933144977547322),(693,1040437078247301184),(694,8043618171438351753274),(696,927841590474571830),(698,13282196222757367775272),(699,9187564043225643098295),(702,9335169527061367193780),(706,9150666052579047956630),(707,963152110539021030930667094022),(708,1080992019110232232),(709,616566985831226315848868618414),(710,986407629835837594),(712,8412710711340798935190),(713,9150454359204419666040),(719,103367622207080622914215958),(736,6936818046562150498458),(737,940906974040069923420387377230),(739,4243165518152600313878),(740,13208413754460270772294),(743,1139547611231781052),(744,69518621698681124309262435),(745,963870386151424139),(746,1135039063399415980),(747,1080994218401956012),(748,1135037413930401964),(762,8154424767462272884882),(763,8486321992267675230262),(765,1089991520709935315),(768,1035926881885814886),(769,846820508149126327687409426454),(774,626472622208523650349258932396),(775,4464634545520651739153),(786,1094498969097773234),(790,114852565058373786924490781),(791,84628054252211733247762454),(792,1058448728716075162),(794,7084346957657390940312),(797,13724918087124272185396),(798,25577393810344079191474197003519500690074068238353),(801,1121529913448792245),(807,1859791),(808,1117027414004367540),(809,9298262528113656627335),(810,1135043461982617780),(812,873798944500670602),(813,5132063722038993922395282962063532),(814,128657693171867),(815,842269899086995622),(819,1089970077414260850),(821,1135041812513890484),(836,569517103203583678677785837703),(839,856730678146176996341057290266),(841,1099011912761753775),(842,14351864145614343323654),(843,873798944500695178),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,842269348794122374),(851,3481969),(852,940906974040123966614305194044),(853,69291121041790809157195973726378098714),(854,37782916774058281973399612),(856,9298262511619103187123),(857,14499591230488700059682),(859,3547417),(860,2170445636063934524398860685770769),(861,626472622208523650349258932401),(862,3547421),(864,14794739135668052885538),(865,219906620964910),(866,14499591248083033849922),(867,102265117949968),(868,1860035030454681622),(869,968380584526274698),(871,6973711528656282279982),(872,819750794995089425),(874,163425616307353245215308726278),(875,128452353245149422426865676),(876,1040432681274720431),(877,1121528812863414441),(879,12215238809),(880,126034501605920164077453324),(881,3547447),(882,69823878640316744065187990),(883,7121285486749288890539),(884,14020088512500852293692),(885,1032515441575152628765896966170),(886,3187043),(887,80273610948675),(889,3547457),(890,76171514204269013099806900),(891,2028448957264014187361744988487686),(892,73146948904731627220058258),(893,1035908187906162790),(894,1089951383434608754),(895,15052993570294320398402),(896,4612231017210393067580),(898,1080944184179867760),(899,702641815480746012),(900,508966137426739217),(901,1116972981198831736),(903,1053922586415644778),(904,125903880405126),(905,15705358563),(906,118209178165313),(909,3481935),(910,9298212923638247186507),(912,1859759),(913,9187568552321285021865),(914,837769598330044584),(916,100067236249616),(918,3514711),(920,13356005721448725102666),(921,3416411),(924,3514715),(926,136355885326525),(931,309520072839559989372977274906),(932,2028466291749516073564784185065478),(934,100949254004974105169363023),(937,9187577558973267247304),(939,2941271),(940,3481959),(943,9298280542513306992820),(944,1058448728715903115),(945,12322906976431257542726),(946,3416427),(948,32342381650910976496189482),(952,264950301641537240492568870991),(955,842274847292006575),(956,1080983771161509969),(957,1121521114201645228),(959,121510666248348),(960,1139513522210095258),(961,73450656103665879947215002),(962,8966135536155247419546),(963,616567590331079147607972741289),(967,9335151511563211866284),(969,1094495120404078731),(971,601709588411321238805166506118),(973,8929066404873044705419),(975,58639802135330033620893830),(976,76473745663672971553325268),(977,626471413208682846405227020459),(979,414379550068850710),(980,118210050629767),(982,69521389057112788866498754),(983,138553096110173),(984,106115422896285),(988,8486331036855090684078),(994,1053937981860438171),(997,7158178969948368552070),(998,41377150588619933961616214087945437363),(1007,684627416971264024),(1022,1139543762806513837),(1045,819735405792378934),(1047,837749804301860922),(1049,968379483135492160),(1051,8633918497494601515146),(1052,1053958323832209555),(1054,927821796849270862),(1055,1053941280395296874),(1056,963869287847886934),(1058,981864992377716826),(1060,1026919682631098536),(1062,133605831188693),(1064,133605831123122),(1067,120410617757883),(1068,68915745411550324989280394),(1071,1135006073687965820),(1133,58657297095320941465881648524662882392),(1144,927840490828922958),(1159,12483674158),(1175,8006841801074392891543),(1178,8966144560948835467414),(1182,1139547611231748280),(1201,1094495120471548102),(1205,1139544311555645621),(1206,12483739695),(1207,3383655),(1208,1103483076057931942),(1209,12987624852554333225052),(1210,3449209),(1212,981886983817895994),(1213,105558351282222),(1215,1657386792527921231),(1216,544999332760977464),(1217,102816753819818),(1218,544999332492476472),(1219,13872496542763753201752),(1221,299615645461891774238419107865),(1224,2028448957264014187371642338213922),(1225,2332742054721546701969483549163546),(1227,837755298839748666),(1228,193521630511121),(1229,12886425774),(1231,12483674177),(1232,8965991420966902775942),(1233,14429905050),(1234,7158165463547801428106),(1235,76473745663672971553079447),(1239,7195099482442733838508),(1241,139104596893867),(1242,851266649557827642),(1243,1139547611231617208),(1244,16711983320),(1245,963850593868234838),(1247,3514721),(1248,3383643),(1251,1134987379708313724),(1252,864771402066083904),(1254,3394597274163891191830),(1255,299615645461891783585207615510),(1256,16980418780),(1257,3449175),(1258,3383639),(1259,26599578134329822517215302),(1260,138555110088899),(1262,1117010367546597430),(1263,2892119),(1264,3416445),(1266,64684652643872754857623598),(1268,103366643826845),(1269,1099011913835569335),(1270,14315123807345938333762),(1272,16980418748),(1273,133606032556210),(1274,1139516821147631770),(1275,14698373270),(1276,873796744336457862),(1277,102814740168794),(1279,12550586507),(1280,14430003350),(1281,12886393006),(1282,6936818044362321772691),(1283,37783101309053563637825553),(1284,1139547611231699122),(1285,57491443542417847953778846112267059206),(1286,3383631),(1287,2892111),(1288,2842967),(1289,34760011924706101771681818),(1290,1139547611231748312),(1291,990912328639307915),(1293,9297942725251046023214),(1295,783706608773414958),(1297,1094495120403906699),(1298,1035923583082487942),(1300,16711983288),(1301,3800425643785501401110),(1302,842274297670213779),(1303,1117010367009726510),(1304,3383659),(1305,986406528444915883),(1306,3449203),(1307,3383667),(1308,127006478434350),(1310,828762947891437703),(1311,102816485294234),(1312,102816753819802),(1313,3948013102772590428177),(1314,3122240455364105195389349438561857214248787978),(1315,16616688715103144019930474951534026758),(1316,1693419988129865753),(1317,102814672461875),(1322,284758551601733291994249576486),(1323,869297544769151147),(1324,1094498966614499475),(1325,1135028616293875868),(1326,120960977617083),(1327,101167352160403),(1328,14429667475),(1329,1261591),(1332,13577348635934461386769),(1333,13872496541113814548536),(1336,14698569875),(1338,16174809274),(1339,3481963),(1340,1103514963975757970),(1341,7707845546062093411765189583134806),(1343,14698438810),(1344,4612194984014522048541),(1345,126456723587174),(1346,1139544860908855483),(1347,1657454966879428688),(1350,12282380441),(1351,105564794454040),(1352,960675626661731354803788120098),(1353,8486466149785069477952),(1354,1094495120404332698),(1355,13577366650333239574576),(1357,118211594215559),(1358,842273747377643670),(1362,8966135553199758000274),(1363,2028466291749516060052333485178886),(1364,968389382498336903),(1365,117659489140822),(1366,5111783787408652626005325860470984),(1367,13872496542762007986201),(1368,1121529912375124149),(1369,103915594293414),(1370,9002983991055238496320),(1371,874060931337305936670510252112),(1372,14362820694),(1378,819734302320672815),(1379,309519165923766794971609792538),(1380,124806851911818),(1381,9298280542513307254996),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1385,869297544030929050),(1386,4169446095852172599366),(1387,9039899997201130422428),(1388,1094495120471548054),(1390,1094498968963555482),(1392,136905573990569),(1393,120410617782426),(1394,1094498968359362743),(1395,1139547611231649980),(1396,84629271881429188815798289),(1397,4464621029225755246617),(1398,70730278001252019864174786),(1399,9335174031210683621558),(1400,120409141239986),(1402,396364601333694486),(1403,810743601982406702),(1404,1080992019110232231),(1405,134702725243050),(1406,4464621029225822355481),(1407,1558314196654440474),(1408,414381199403401242),(1409,1099011914909311159),(1410,950361788171845811),(1411,1589814654229102662),(1412,396360752975921222),(1414,8966176068551893532811),(1416,1035925232752582790),(1417,623997044361407791257462669479),(1423,12322934004626561294410),(1424,1089998668676251814),(1425,409875950105501722),(1426,9298276039463033012434),(1428,623997044361407791257462661287),(1429,8929061902373466046630),(1430,139104060121269),(1431,118761685926023),(1432,1589839395187032124),(1434,76473745663680668939780273),(1435,69521204589670402503540930),(1436,193521630543951),(1437,508966138500841551),(1439,1121523865061089449),(1441,626472924366146514227314466984),(1443,508966138500808783),(1444,9298194954321929101383),(1445,133603012305043),(1446,1139540462862344379),(1449,103916131229862),(1451,864791196094267560),(1452,287236849679589296934451019855),(1455,127005270818862),(1456,100067302817846),(1457,309519165923766794971811274812),(1458,119858982666330),(1460,824254399454986286),(1462,1540278906819895321),(1464,284758853980834210783664201807),(1465,133605831155925),(1467,2535581007851665260734022372622370),(1468,1666430276203339874),(1469,13577366650333239771215),(1472,103366643630131),(1473,3039579),(1474,105565331357724),(1475,104580053358429769665429575),(1478,827042477460455760500823244872),(1481,4169428079804328566806),(1482,1878069771875745884),(1483,14020088509751939129436),(1485,4908912642396202648349303235002568),(1488,8080583716077814079510),(1494,193521630511183),(1495,76169411027718040785748122),(1497,114852565094406983399596124),(1500,1139516821147566234),(1502,119859653820506),(1503,1089975025887764626),(1504,8929066404872709161106),(1506,1058449279075721355),(1507,12618036865563303231567),(1508,103369872980071943854538774),(1509,70729097265498520244568235),(1512,1094477526137757862),(1513,76471531802160004332847150),(1514,136904768422005),(1515,1121502422705299632),(1516,1711436585662898236),(1519,9187505488733838868674),(1520,138551351492732),(1524,1139547609687875765),(1525,8929070911221921120426),(1526,626471715514145429128184512692),(1527,1121515067961442473),(1530,842273746773524627),(1531,1135041812513849533),(1532,1121523315305275561),(1534,1103514961828012178),(1535,6715398552734161813527),(1537,616563056305785725889457619113),(1538,103367400792108542938767439),(1540,1026942225639629000),(1541,414381199403401290),(1542,32342381646405727399788573),(1543,1094478076094898330),(1544,1914087023150121030),(1547,73450729886136926427529384),(1548,9298262516566905512115),(1549,864774697312247872),(1550,9335174029561080512725),(1551,9187564044322335940742),(1552,1139544861915488429),(1553,193521630543889),(1554,1094478076094881962),(1556,106394770402113085169139856),(1559,113811131285550),(1561,1121529913046393045),(1562,842273196279382070),(1564,851282596369686674),(1565,9187577548526832779416),(1566,1094477525197996179),(1567,1089990971155439762),(1568,3039575),(1569,84628054112583101765001223),(1570,4612203982418220867606),(1571,508963938672173104),(1572,508963938403483665),(1573,12618090910408166268950),(1574,12618090910408166268998),(1576,27808651550416138681237526),(1578,1139547609419415733),(1579,75264635363083714307678375),(1581,69521167673662056447795350),(1582,1121523865061171369),(1583,9150553451042148909206),(1584,15369650290),(1585,106115220611121),(1587,1094478076094660755),(1588,134704335896755),(1589,1121529913046163637),(1590,105565331259408),(1591,792729753094529159),(1592,70729097265498520043225243),(1593,7121294495598012334134),(1594,103366643761299),(1595,42041886280970014250817021570335572137),(1597,7969961822627082592394),(1598,864786795765776518),(1599,9298023808193931870364),(1600,9298023808193931911324),(1601,6899906535768877908119),(1602,788223404620783751),(1604,873796744135131270),(1605,8966135548799832473746),(1606,9187311815255613735056),(1607,8486470663288824971398),(1608,96218677297201),(1609,1094498968963571890),(1610,1094498968963571893),(1611,73450582456316567458594962),(1615,981902926401323098),(1617,73147133372170714242826386),(1618,75264598406562216347639958),(1619,1116998272381821015),(1621,9187577558973266985127),(1622,9335151499467107565724),(1623,5132053817913626334644123978662043),(1625,15369437304),(1626,1058470170803388525),(1627,1085473625619234989),(1628,128107534688406),(1630,9187577545776375971992),(1631,134706416558269),(1634,1139516821147680944),(1635,1139547611231699154),(1636,100615448510550),(1638,963870386017198219),(1640,873799495061913738),(1642,12282183833),(1644,85837127803408787347546131),(1647,117659959410774),(1648,126456052432998),(1650,995415378645098652),(1651,193522435817501),(1653,120409141239978),(1654,409871551522119706),(1656,8412584591307564245127),(1657,564559297937638673671957897362),(1658,70729134154481968390389898),(1660,120409074057386),(1662,119859251167322),(1663,6715407572583371309190),(1664,4464630030378501595162),(1665,8117553796213009563823),(1667,9298276039463032750258),(1668,8634062630277010899082),(1669,1139547610761617589),(1670,103366643761291),(1672,102816351084694),(1675,9335174003719671251113),(1677,105564861235264),(1678,101716571013289),(1680,12765628834750780792858),(1681,1121528813870317752),(1683,76473487157030168680571050),(1685,128655746842730),(1687,9335106460720444039306),(1688,309521584107388850967010287633),(1689,968374534997622918),(1690,58035339212007522172059782),(1691,968374537145409671),(1692,139104060145757),(1694,1121502422369714342),(1695,34760011924705551143452694),(1698,1103507265045233832),(1700,136353804386393),(1702,9335147005211651268781),(1703,623997043402050974995499638963),(1705,1053959970750283865),(1706,1089954680358510679),(1707,13208332681419566997542),(1708,136904567341208),(1709,1094478076094881946),(1710,58639839069350577686372486),(1711,117660630564950),(1712,1135022565288525917),(1713,8892199938323725557814),(1714,73146875099735434166681735),(1717,4243161012903637917722),(1720,133602945056915),(1722,1139540461855793340),(1724,76473745663680668939780263),(1727,1026919682966642856),(1728,1049464069583937707),(1732,9335151511563211907253),(1733,1094498966950027442),(1734,101167352037529),(1735,1080963428250927248),(1737,1139543209829400749),(1739,1116994972370542650),(1741,1139547609419407541),(1747,1135020366264770638),(1750,1135024764043100249),(1752,1035911484024758359),(1753,103366643761309),(1755,614090803521155593102628077624),(1756,940910601039015841510602686524),(1759,626472924476808980763803721880),(1761,76471679376112044857458838),(1766,616566985831122729758635704488),(1772,8855504605810728960144),(1773,616568195125877223662843969680),(1774,5111783787408652625982233968566452),(1783,963872585039945786),(1784,963856092365529116),(1787,8523269561548874596490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872382 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b94415833d1179 0xd9c00780150032 0x54c26a40c586d2 0xddc1b983630a1e) (w 0x187c31f80c506ea 0xda41b388a30a1a 0x2e6a061c0250186 0x3160618b370f5a)) (q (w 0x1bd406fc58118b9 0x6840bc858105ba 0x3fe1b4834281e7 0x126a021c0430059) (w 0xf5c44a4125887e 0xc8416b8bea82a7 0x73c4204187998a 0x331468b818705ae))) (q (q (w 0x27c40ab419d923a 0xc8468b818705ae 0x25c43384157998a 0xe9c2af4187858e) (w 0x8520d3c57b17f2 0x7b60ec81231906 0x117a10cccb90b11 0x4340a24243822a)) (q (w 0xa0e08d876084c3 0x12ac07b80b10ce1 0x21401188c11ad6 0xaac0a280f9085a) (w 0x202c012889f145a 0x2302011c0c903a6 0x2c605980dd04ee 0x32451689ff0105)))) (q (q (q (w 0x109c3e042a583a6 0x72457381128593 0x1c5c18388d10eca 0x1d34194810d0966) (w 0x109c469880b13ae 0x9444f84f309ea 0x135c2c783d7082e 0x1f02089c4f1071e)) (q (w 0x306a089c11302aa 0x1cd44e98495029a 0xe3c1eb811309b6 0x44e08987710592) (w 0x37446080c91835 0x23345c988c882ab 0x176c2f188bf0593 0x37446081550bca))) (q (q (w 0x27ac46741558166 0xa245808d6b087e 0x6d43f3819f096a 0x230415482ad03a6) (w 0x76c0eb82ff0216 0x202c27a80f902aa 0xa2608f88c3021a 0x234c46786eb0e81)) (q (w 0x12d41938d6b0a32 0x6d40c987e7033e 0xab418581d31306 0xb2e27a83030552) (w 0x12d446880230fcd 0x97c4678d6b1a02 0x10b407c81550596 0x230c086880b09ea))))) (q (q (q (q (w 0x212144c289023e 0x1b466882cb8a6a 0x45c45e82891182 0x280a144c42d0236) (w 0x109c28d42d98bd6 0x13744e0873f117e 0x3e446088cf089a 0x12d46b542db9186)) (q (w 0xb6c3e0814d0fce 0x230c46080f9119e 0x2f4144888285b7 0x1d241eb84231196) (w 0x230c25a8b0101f6 0x227c41888c5023e 0xb7600e80f9004a 0xb7616e814d0fcd))) (q (q (w 0x2ad2179c43f13d5 0x28468443338966 0x320410a43438242 0x2e0c27043a78546) (w 0x1134089440d8c2e 0x2342232c2230827 0x9740b24495805e 0x132e15582a90326)) (q (w 0x22fc226811304e9 0x1426364879489d3 0x280c46485ed09d1 0x233c50185eb1186) (w 0x142e390862689d3 0xc240ed85ed0685 0x45c008850b09d2 0x34c50180a1013e)))) (q (q (q (w 0x232a274c025113e 0x44c111450b88ca 0x16c45ca87168227 0x18a42f088cd163e) (w 0x44c21f83d70c3e 0x280c2f588c909e6 0x232c28588cf0766 0x280c2f688bf1186)) (q (w 0x12e428486608447 0x18a431f88d10566 0x124c2f58a930c3e 0x22fc06387e70166) (w 0x280c27489c90bda 0x10fc1d9822311a6 0x22fc46188cb0226 0x233a089ca030bda))) (q (q (w 0x17b445f811308ca 0x44e46588c31406 0x1bc2ca85bb0399 0x1d3426d8459154e) (w 0x1d3c50689c11462 0x1a6c34f873f0da6 0x108c03980fd0a36 0x941eb8a43084e)) (q (w 0x2314305897b09ea 0x1e6c02288bb1062 0x5340a387c11016 0x124c4618113199a) (w 0x220c1a28a030166 0x232c012889f0286 0x178416481c48227 0x12d40e6ca030bd6)))))) (q (q (q (q (q (w 0x1e6c2f684fe8447 0x50c50184e90926 0xb26012889f0226 0x31c3f380b30445) (w 0x732063c4e91392 0x18fc28a42238666 0x186c4688ae309d6 0x7341118add0966)) (q (w 0x74c0a380f10e42 0x31c0ec8ccd0612 0x2cc24981130592 0x9444f81431406) (w 0x13b2063ca030bce 0x3345528339027e 0x336607825f0e26 0x124c20984671185))) (q (q (w 0x232c27480d91392 0x9444f80c702aa 0x12e40584113919e 0x1f9c2f481a711a2) (w 0x55429888cf0192 0x119c46183090546 0x4ec405849315a2 0xc1c27489c900ba)) (q (w 0x227c06380d9085a 0x12d409a40b1804a 0x2c446485230277 0x2cc24984671186) (w 0x3243f384e91392 0x2b4446781551196 0x3642168309048a 0x2c6012889f018e)))) (q (q (q (w 0x124c1f4813b1185 0x1f9c27489c90166 0x91456888cf0192 0x227c06c842d0612) (w 0x2bb20e6c0c7004a 0x12ac5708a79197e 0x2192111c493117a 0x153c466820b0bc2)) (q (w 0x1cac38d8759163e 0x230c1f182230932 0x73445f80d10826 0x13a44e480b30926) (w 0x148c05883cd060e 0x10b456888cf1192 0x31c0aa88cb01b2 0x36424a8025113e))) (q (q (w 0xb8413c41cd818e 0x82621282091612 0x82e0d388d10972 0x17a443288cd117e) (w 0xf340e685eb0bba 0x3243f384930162 0xa8c0aa8ad10a62 0x31c06c842d0612)) (q (w 0x822058c025113e 0x1f9c2ee88cd096a 0x55456885310192 0x424640821510ca) (w 0x1741e682a308be 0x231c058834103fe 0x227c21683070612 0x31c06c89c9004a))))) (q (q (q (q (w 0x12620e6c8bf09d2 0x34425a8ce713be 0x1f9c0598493039a 0x42440588d30192) (w 0x10b446380b108be 0x3644e48025113e 0x1ab2068c4e9018e 0x230c2d8844d09e6)) (q (w 0x3442ef83e9119a 0x234c0ff805d079a 0xc2c05881090682 0x2b441848307119e) (w 0x27242168493118e 0x55446584e901b2 0x2c6012889f018e 0x34638987850199))) (q (q (w 0x1e9430b8a4b0d05 0x13cc3b38a31146a 0x9444f85b10b2e 0x12ac3148ae0839b) (w 0x167c625861111a2 0x1f9c05989d3146a 0x73446981090192 0x148c23388c3089a)) (q (w 0x17a406888cf1192 0x2334249805b03aa 0x232c05881c90bbe 0x231c27489c902aa) (w 0x227c06380d9085a 0x9c40b041ff804a 0x58601286170c22 0x12bc25b83950ded)))) (q (q (q (w 0x1e243968c4b0936 0x4ea104c44d02c2 0xf4c26e82090122 0x22ec41888c50ed2) (w 0x3243f382910166 0x234c08481a3008a 0x119c461844d039a 0x165c2da8735118e)) (q (w 0x233c29181ff0ece 0x272402d81d501a2 0x124c27480d9085a 0x2c40e485e91192) (w 0x55446585df119a 0x246012889f018e 0x312c12584b71321 0x2a427b872d012e))) (q (q (w 0x1844405878b0f12 0x1a2c3488629136a 0x16cc27884d90412 0x16bc2da80910b36) (w 0x68c0ff87670b2e 0x11340e688d30212 0x233c23385231186 0x17a446688c901a2)) (q (w 0x20c446288c70bbe 0xa4405984931176 0x55446580c90fce 0x75402d81c9008a) (w 0x10b427489c90162 0x9444f80c701b2 0x1f9c0c8820a808b 0x14c40ec88650192))))))) (q (q (q (q (q (q (w 0x124c23388c307ae 0x9444f81551196 0x44c46485dd119a 0x2724058805b0c16) (w 0x22fc27480c701b2 0xc2c5b14091808a 0xd04469830509e6 0x177446680910212)) (q (w 0x44c46188c9089a 0x124c463860b08ce 0x75402d81551196 0x10b427489c90162) (w 0x9444f80c701b2 0xbca048c045117e 0x12e455784970c52 0x1dec4ba89d311a2))) (q (q (w 0x1bc5e88767055e 0x135c55285210ab6 0x232c06487e70166 0x97c02288bf0392) (w 0x75404888cf01a2 0x10b44e480b100b6 0x13a4063815501b2 0x116012889f0926)) (q (w 0x4243c38ca71741 0x4fc56b84d30c42 0x34402288c309da 0x244467825f181e) (w 0x2c40ec805b03aa 0x3640aa842d1392 0x231c05984e9018e 0x1162498025113e)))) (q (q (q (w 0x9444f89f71185 0x12cc5914091808a 0x2c60228144812f 0x3e408680971015) (w 0x114012889f028a 0x25e048844d0122 0x202c6b580231835 0x280c05880f9021a)) (q (w 0x2443058025113e 0x124c20b82da8047 0x202c305809109ae 0x8f4012889f021a) (w 0x227c086880b09ea 0x5140118091004a 0x8e04b88d1008a 0x2a9204bc191034d))) (q (q (w 0x45c2b582890e26 0x280c12f8acd028a 0x24426b80450926 0x1f02063c025113e) (w 0x202c27a8a4305ba 0x24405880f9021a 0x233c06385e71196 0x35c012889f0046)) (q (w 0x2c60228025113e 0x15ac22140c7838a 0x31c12f8acd154a 0x24426b8493022e) (w 0x2c445f8025113e 0x5140228023119e 0x18ac5574023808a 0x10742f2865c808b))))) (q (q (q (q (w 0x2c616582aa8123 0x45c03685ed1406 0x2c2063c8bf01b6 0x2302058c0db022e) (w 0x35e1e880231066 0x31fc640817719fd 0x23441598afc8227 0x17ac46480cb0fce)) (q (w 0x280c2f088cd084a 0x8c46080dd038a 0x269c20589b68277 0x13ac27988c282ab) (w 0xc2c255849f140e 0x37450180db1aba 0x22f401188c10286 0x1f320e2c025113e))) (q (q (w 0x1f045ab81c517de 0x44c0a4813f064a 0x232c09d815511a6 0x17b439085e7119a) (w 0x1e6c14085eb0bc2 0x36c03688c71aba 0x22f436581d90286 0x3745018025113e)) (q (w 0x51209dc0231182 0x13412f82ab010a 0x227c01188c100da 0x512026c13b004a) (w 0x109468d413b8276 0x71650183d719da 0x43440580f9009a 0x227c09d811f1186)))) (q (q (q (w 0x1345018275004a 0x230409d842d018e 0x136012889f0046 0x134085823d1405) (w 0x512063c0231182 0x280c012889f01ae 0x8c460804d0216 0x13408581c481af)) (q (w 0x8c46080f9018e 0x47c461810d1016 0x9d4012889f01ae 0x2304026810b1406) (w 0x113427040238046 0x31e1c7894a809b 0xfba06bcc410935 0x260c5f5413b8812))) (q (q (w 0x73622984e0838b 0x7fe0f0805b08cd 0x1052104c44b0565 0x11a2029c05300b6) (w 0x77a105c6491736 0x46c08441df83fe 0x88e22684dc83ff 0x21aa11ec44d0935)) (q (w 0x177c45f85e1067e 0x88611085fc8497 0x166a13ac4f90dd5 0x13ba13cc15f02c6) (w 0x13cc28c428987ce 0xb2618f83068567 0x782165c28708f9 0x12ac55b42db8ba6)))))) (q (q (q (q (q (w 0xb8616b864285bb 0x99a199c5eb19bd 0x179c66f4339814e 0x24341908af0872b) (w 0xece28084f5123a 0xecc48d85290061 0x1e3c31482850c96 0x53c3f7814b1026)) (q (w 0xece2898c228063 0x247428083e7952e 0x279411288410062 0x17c417782170452) (w 0x52c4098915040a 0xc60a887c90866 0xb5c42081cf0389 0x27845d9891b075a))) (q (q (w 0x182c2808c230e82 0xfbe55c8cdf06ae 0x22c205c6290c1d 0xfbc48e819d1236) (w 0x24542f88357055e 0x53c3f7814b1026 0x182c01881510f92 0x67655c888b19be)) (q (w 0xc8448e83ab14f5 0x23e4521890c8757 0x1e0c2f680f9023e 0xabc57e891b075a) (w 0x1f2421983ab06ae 0x53c0a888130fde 0x244444580310296 0x24641998913122a)))) (q (q (q (w 0xe540ce8ab919be 0x18341d688488063 0x6760e7878f050a 0x204c0a883ab0f91) (w 0x245455c8031063e 0x192c3c74031872a 0xc46af431f82fa 0x19ac69140319556)) (q (w 0xc466f407b80f6 0x29042e287c48063 0xbaa199cb2d1306 0x31c418242eb829e) (w 0x189c0d585f4872b 0x29423543ab860a 0xe521f7c48109ca 0x5f42ed827b1b16))) (q (q (w 0x29ac449441384b6 0x1184133441d9136 0x544562442d88c6 0x312a219c8611406) (w 0x112e25a851d13be 0x11663a68a0f0a2d 0x1a7222fcd8f06ad 0x13a231c3170632)) (q (w 0x64c0d7404f8bd6 0x2acc00b4465828a 0x2162235c28708ca 0x24e42358d1d05f2) (w 0x11ae23282ab13fe 0x253c1eb85230819 0x179c482894701f2 0x9142f685eb028a))))) (q (q (q (q (w 0x11ac6758927089a 0x2b344ab853b122e 0x103623282ad08ca 0x11942068d110559) (w 0x1c140d783d0881b 0xa7c20680d301b2 0x3640274465881a 0x23b44d2446b881a)) (q (w 0x315a23ec465081a 0xc040848b130516 0x103449c82a30316 0x6bc568846b08ca) (w 0x11f40ec85eb0012 0x4d423989268213 0x19bc2558a79197e 0x7e400b81bf0cea))) (q (q (w 0x253c2f68523060e 0x179c10a824504a6 0x255c4a38109054e 0x6bc48b8ad10bd6) (w 0x119420680b301ba 0x764008800908d6 0x1cf4275410988fa 0xd842ca88e6881b)) (q (w 0xf142c4436186ba 0x48441c8d0888cb 0x2c4fc41218022 0x11f61948db288d7) (w 0x3432240c32913d1 0x121c656449583ba 0x12be1938302893f 0x12ce2768a5b09dd)))) (q (q (q (w 0x16241bd83c51a9d 0x12de129825f0ebe 0x179c2f585d10e1d 0x97401e8c7c89a7) (w 0x1c8c6e644d996d2 0x113406b861689cb 0x1bec1c78857108a 0x2cc12285eb09a6)) (q (w 0x33240b4836506ce 0x97437e85ed107a 0x23e206bc4d904be 0x241c481890107aa) (w 0x306461d436591f6 0x11b423f867089a7 0x1b9c10a436b86d6 0xe3c11e446d99e6))) (q (q (w 0x35e06c80d6847b 0x124660c84910d61 0x133c269848b0281 0x32406e832500d2) (w 0x14e42bf80d70236 0x28a412f875f0b02 0xfb20a0c253053e 0x17411a8087086a)) (q (w 0xdfc24384eb02b2 0xec12e836b0236 0x242f084e50192 0x35c0ea85db01ba) (w 0x28a43af85810a72 0x97c14f825300f6 0x106c437405d8282 0x21ec436887710ea)))))))) (q (q (q (q (q (q (q (w 0x106e19f802287db 0x133c02e806702b1 0x13942bf80c90282 0x14e406b80dd0bc2) (w 0x1ec514875f0b02 0x17612f829f04a6 0x506547841b0a59 0x1ec2f084e50719)) (q (w 0x1ee14f825f04a6 0x1a619280690921 0x8d40338605010d 0x14e400480c90076) (w 0x19c4034807b04a6 0x1d7c2c0853900ba 0xa7c514825304be 0xfb201dc0d70236))) (q (q (w 0x176c52e805d8836 0x2b5c2ef84a11642 0x374059830708fa 0x172033c4ab0342) (w 0xbe40ee85dd0976 0x19bc2558a7900ce 0x6840bb85810db6 0x37408d803b03fe)) (q (w 0x97c1228a290bc2 0xa8c14f80b304ba 0x106a01dc0d70012 0x17b41f6805d807a) (w 0x374122825f0166 0x17429687e080cf 0x17b406480dd00ce 0xeec29c40678bd2)))) (q (q (q (w 0x35c08d829f04a6 0x97423685ee80d3 0x54151829f04a6 0x2403480970076) (w 0x37412f853101ae 0x21bc212844a80d3 0x1f8443d886d10f2 0x374059841b10d6)) (q (w 0xec03380690192 0x11f40ac407b84be 0x14e40df822b0ebe 0x85409b809783f2) (w 0x97c034807b03b2 0x24151829f04a6 0x35c08d80c9002a 0x133c339406780ce))) (q (q (w 0xdf42a183830a7e 0x32406e829f00ce 0x233c19f887a80cf 0x50436785c680f7) (w 0x21ec43781f990da 0x8ae011833f092a 0x179c1158bb907e5 0x2cc12f806703ba)) (q (w 0x46c06480dd0076 0x28a4034406781ae 0xfa408d83eb053e 0x35c033825f01ba) (w 0xdac2698a5c80d3 0x28a412781a703fe 0xa8c14f825304ba 0x14c4064803b0012))))) (q (q (q (q (w 0xfa4233811b07d6 0x35c033825f01ba 0x69c04b81ec834f 0x12ec17c80691452) (w 0x374064811b00ce 0x2414f825304be 0x120c237406781ae 0x8540df84b680d3)) (q (w 0x94c12f875f0bd6 0x76401d82a3053e 0x1a4338403b81ae 0x16043af4097987e) (w 0x1b9459440d785a2 0x14e416880d70556 0x35e033825304be 0x69e51482d31ab1))) (q (q (w 0x22cc4528b93114d 0x32cc0e841ed804a 0xcda0e8c657059a 0x444595422b8296) (w 0x2904424424f8366 0xec42fc4337836a 0x2f424c436b875e 0x369c2ae4383896a)) (q (w 0x23c418f838d9216 0x85c114822506a6 0x187a1d7c903120a 0x18fc3c183ef0e42) (w 0x55c68b806d15ce 0x8c1488cc50642 0x10dc31d43bb867a 0x2db4675847711f6)))) (q (q (q (w 0x1e344788031039e 0xeb436082d700da 0x170c185831706ae 0x1d044ea89e11b72) (w 0x146c10f821d0e7e 0xeec4858da7071a 0x23fc47e8903075e 0x1f1c41d8025114a)) (q (w 0x53c3f6814b1022 0xa440a884b1120a 0x179c19e80230cae 0xae42f58db6871b) (w 0x1fb40a8838d1212 0x178419e8023029e 0x96c57b438d8bda 0x8cc1a98239072a))) (q (q (w 0x96e2ef847a8467 0x8c1d7c5df00fd 0xeee1a2886b067a 0x315433a8d8117d5) (w 0x21f40368357136e 0x12ac25a84c319be 0xc8436f87e110e6 0xe521f6c02510c6)) (q (w 0x7cc2918a3716f2 0x18a45f588750e7e 0x155c18f85e91332 0xc8443b81a110f2) (w 0x10d643d802510c6 0xc845f582650d75 0x9942ef8d8e84cb 0x5443dd8873086a)))))) (q (q (q (q (q (w 0xc84036835707da 0x21f2132c02510c6 0x21d459a8c490ac6 0x99411985e910f2) (w 0x1eec0368357042e 0x94431832102a2 0x102c2ab426587da 0x218c190823310f2)) (q (w 0xf740cb4233804a 0x13d407d851907a6 0x170407c811f10de 0x209415c8233198a) (w 0x1b7c3f0887110ce 0x52c40281510f76 0x94431832110ee 0xd1419e802307da))) (q (q (w 0x10fc66341978522 0x13c42f487a70e26 0xc840cb887d15ce 0x2f41f6802510c6) (w 0x8c2f282650062 0xa4436f87e1067a 0x170452b4197868a 0x2d941878ceb03be)) (q (w 0x2f40cb887b04ee 0xc841f682650062 0x52c40285e50776 0x218c43586df0fc2) (w 0xcf41a28023071a 0x2420cbc0250522 0xac08f869119ca 0xaac0a281fd1622)))) (q (q (q (w 0x155c03386491b86 0x6845eb87b90bca 0xc840a585e9059a 0x2460128863006a) (w 0x3e40868d6b1009 0x21bc119c02510c6 0x50443684df023e 0x9443181d300da)) (q (w 0x21e461187ba84cb 0x2704125814d0e7e 0x113411984dd0282 0x201427a80b110da) (w 0x45c086886f18fa 0x218c07c811f0236 0x92e4358091004a 0x36403385e903f5))) (q (q (w 0x9941258305028a 0x24443d802510c6 0x298c0fc426590d6 0x24443d8cd51346) (w 0x5120fcc02510c6 0x268c1f4827796d2 0x7e4437802510c6 0x21b40a0823283f3)) (q (w 0x92c437810b03a6 0x9940fc811f05f6 0x21ac01288630122 0x17a4066409190f6) (w 0x34c5b48b0d00b6 0x1e0456881f5028a 0x303c190825f0216 0x244435802510c6))))) (q (q (q (q (w 0x7e60cc8442819b 0x2a945b48a1f159a 0x33408f811b022e 0x218c048825f0216) (w 0x2a92048c86b004a 0x97c566810b03f2 0x152c0d68160819b 0xd342f288770a46)) (q (w 0x67c50d81e519b2 0x21f416682c70046 0x6d40c287e1008a 0xaa415682af03a6) (w 0x13e44388861104a 0x586226880510fe 0x91430b8523185d 0x1d644ba8a3502c2))) (q (q (w 0x1cdc39a86f30d7a 0x21b422684dd0e76 0x21ec43f84f90752 0x43440280cd10ea) (w 0x21bc08d8b69143e 0x218407c811f022e 0x3362f4802510c6 0xfa443781411889)) (q (w 0x21fc01288630c16 0x2da406e886d0166 0x17a4068416190c2 0x303c58681f500b6) (w 0x2da40b0887b15a2 0x9443180d301ba 0xebc66a814510c2 0x21844358091019a)))) (q (q (q (w 0x53c20d4091832e 0x1ebc2ae889c819b 0x225c6758bb905ea 0xd5c10b8d6302e6) (w 0xb72068c8950296 0x281c2d88c2305ea 0x3cc44e8d61112e 0x3441858c730642)) (q (w 0x22041318259014e 0x52c0a887bd004a 0x11020b0c8950022 0x58441b41e585ea) (w 0x4401288810836 0x7e61a885c082c3 0x22040fc85e502c1 0x28120b0c41b004a))) (q (q (w 0x22041ab80d102e6 0x2262068c011004a 0x7842808701187a 0xc2c190831d113a) (w 0x226c26185e501a2 0x3343f1801102c2 0x22240fc814b100e 0x1740cb80251102)) (q (w 0x1ef2068c0910836 0x201c280815103ca 0xc8444e825b0296 0x179444a841b0616) (w 0x29a20b0c0251102 0x5543a2889b0d4e 0x99c44987131846 0xc142f488971b1e))))))) (q (q (q (q (q (q (w 0xffc44641e18bbe 0x7820f2c4f109ea 0x7e43de88871122 0x78620d80251102) (w 0x5443de82f507cd 0x85c0f0889d04b6 0x179444a816106ae 0x51407081f902a2)) (q (w 0x201c41581e5019a 0x94440841b0296 0x24402e888901a2 0x5cc18340cd832e) (w 0x242f2816106ae 0x9444081f9019a 0x1740cb841b1112 0x2a9c44540cd8122))) (q (q (w 0x17fc21f85651552 0xf4c4e086a709ba 0x33b439f874507ba 0x224c17a821b1846) (w 0x22542ef85e9112e 0x1ef4414888f0bca 0x201c27a801d02a2 0x50c446841b0296)) (q (w 0x33407c8c35023e 0x24402e88811112 0x2d8202ec197004a 0x172066c05d032e) (w 0x34e42a940d18bda 0x1ce40fe834d09ba 0x85c47880230de6 0x3474678878b0f12)))) (q (q (q (w 0xbec22683650622 0x241c12282ff04a6 0x20f40c98acd055a 0x47c08b810d11f6) (w 0x132c157814501f2 0x23fc46a85e70bd6 0x94452853b11f2 0x27fc06880cd00ba)) (q (w 0x38601280d1114a 0x17841848067009d 0x9445281d90236 0x38406c80d3107a) (w 0x176068805d019a 0x3622066c63f0aad 0xf1457c40d18c96 0x95c55882e11a7a))) (q (q (w 0x4b42f187b881c3 0x4b627e82530586 0x34f40b0c0670555 0xcec4f94197859a) (w 0x2b440fa833703c3 0x79614381b504be 0x59c0b5836715c9 0x8ce293812b0437)) (q (w 0xaa415681e5181d 0x47c12641e584be 0x9360be8d268497 0xa9a12cc11f06d9) (w 0x96e168816182c2 0x4ac0a2418f831e 0x7860f088488257 0x243a132c5e10825))))) (q (q (q (q (w 0x1cc02e429197a6 0x8ce02b82328587 0x17216ec36318f5 0x2c1a542f59486) (w 0xc4650b8472861f 0xfaa067c379019d 0x441a1431d823e 0xd2e2fd84688687)) (q (w 0x2cda027c5e1009d 0x2d6402e435186c6 0xe36515805c86cb 0x1721d4c9cf00b9) (w 0x15dc2c543af9726 0xf4e1bd87ac8777 0x172199c17d0665 0x264c02e43dd981a))) (q (q (w 0x83608d820c87cf 0x8ea062c3630189 0x18941d5423b86be 0xfa64dc8aac8757) (w 0x82a000c0030001 0x76c0ce40038cca 0x157c2508b3e833b 0x6442f482d10556)) (q (w 0x195c017420b8af6 0x33e1be80ce805f 0x280a1bec37707a5 0xb1c5a141f983f2) (w 0x21608b8084858f 0xa000c0050001 0x15ec38940038c7e 0x2a141f78622800b)))) (q (q (q (w 0xf421e9c321060a 0x130c38041238246 0x30c34543eb8a02 0xfb62a185411276) (w 0xf8619089f107c1 0x5e401a82cd049d 0x15ec49e82c4849f 0xd2162c035059a)) (q (w 0xb1412741d183a2 0xf140aa84ce849f 0x24f45b982ab01e2 0x9240c58713136e) (w 0x3d42f381d1058a 0xd416686571966 0x5e42f582c6858b 0x18fc07f42c7806a))) (q (q (w 0x113c45842c5858a 0x2f5c18d81d0878b 0x74219ac035066a 0x9ba163c0f5058e) (w 0xffe01a82cd198a 0x7441ff82c50349 0x2f5c27e8cc5065e 0xb1a162c035059a)) (q (w 0xb141278035059a 0x32cc0ff424f84de 0xb340b081b30cae 0x9be1278035058a) (w 0x664137803d143d 0x8440968d7f18ea 0x5840d986571966 0xc841628035059a)))))) (q (q (q (q (q (w 0x139c09d426f849e 0x9bc2f78475092a 0x2ee429381fd169a 0x8440968d7f03a2) (w 0x93c0b083210366 0x32cc02e8417058a 0x4b601a82cd0cae 0x93e2f3813b87e6)) (q (w 0xa140c384650cdd 0x4b41668ddd0492 0x65c69e813b0bd6 0x33d45eb4187806a) (w 0x32cc1278cf10493 0x3840cb82cd0cae 0xd409d85eb030e 0xd40cb8248849f))) (q (q (w 0x65c11289ae832f 0x38412785e70726 0x34f4155809f030e 0x4ec2f58035059a) (w 0xd41668a58830f 0x1c1c2128a80832f 0x271c382870f105e 0x744160834f032e)) (q (w 0xd4166805d01c2 0x61c0c9818b025a 0x38609d85eb0e26 0x16c438484ab07d1) (w 0x1c14387801b06e6 0x8b452f8165138e 0xa2c3268357042e 0x32ac09680e11626)))) (q (q (q (w 0x64c01a85eb059a 0x4ec2f3813b030e 0x323c6348caa8037 0x105c06e82a90556) (w 0x2401a82cd00ba 0x116445740e18036 0x22a44538def1162 0x12c403f80250bce)) (q (w 0x52c3d7814f007a 0x17420b812d01c2 0x22bc6f781ec82cb 0x5140a780b3004a) (w 0x6c08e805d082e 0xcd2070c16501c2 0xec0c5830106a6 0x58409689ff03b2))) (q (q (w 0x6c08d8035059a 0x2c4c58685ee8077 0x32ac08d803b1bb6 0x17420b80e102c2) (w 0x6c0968035059a 0x17ac09d401b82a2 0x1ee4304401b8036 0xde41e185dd0bb2)) (q (w 0xd400d81a1059a 0x3862f0801a8077 0x19bc01d8489125d 0x3841dd8c1f01e2) (w 0x9c2ed80d70552 0x195c65981610082 0x6c01a81a1059a 0xd401e8454806b))))) (q (q (q (q (w 0xaf445b401b8036 0x1c7449640358fca 0xf601086948077 0x2b9c14c82010a71) (w 0x2a1c1ab40419412 0x80414c40d78d22 0xae457540e195ce 0x22e2096c92b01e3)) (q (w 0x4ee1868809062a 0x1fd20b2c27305e1 0x2f1c24b8893017a 0x65e1e480f6830f) (w 0x7465d689df178d 0x25420f6c5350405 0x8061e683d708ea 0x8fc101c63f15c1))) (q (q (w 0x88621482208493 0x1b52127ca950185 0x40407e81e7040e 0x34842cc8a970042) (w 0x270451886a70ec6 0x2ce439f8745141a 0x1f0c3ea84b10b62 0x40c1eb8501082e)) (q (w 0x178439441038faa 0x2b92081c1030036 0x28c43eb87310a42 0x2d8c3d2843f089a) (w 0x1f242f087d50c5a 0x31b43df87bb0a76 0x13e41eb80250836 0x79e08187c1062a)))) (q (q (q (w 0x81e1fc84010b29 0x80c4dc8287047d 0xf02101cae7136e 0x11741bb885116e6) (w 0x22c429188ae847f 0x9ce2fb889484df 0x356a070c0e10405 0xc6c61242038636)) (q (w 0x14e40888d16850b 0x44631f83d3050a 0x11c2268453072d 0x106469084db0042) (w 0x11e1eb8a0d1382 0x172143c2d31479 0x2341204299882e 0x3592162c271011b))) (q (q (w 0x2840f242c78016 0x97c5728aa5014a 0x28404e8288814b 0x1c7c22b8b8c8143) (w 0x136c04986a10e06 0x36438342cd95fe 0x18a45ec42f181a6 0xff439e83068603)) (q (w 0xc3623084eb1916 0xcbe61c873d0c45 0xdec262845d06a1 0xd46374887c866b) (w 0x8cc08d8b53175d 0x106c56680d916d2 0x1da21bdc99b04be 0x2ebc0e4828b05e6))))))))) (q (q (q (q (q (q (q (q (w 0x97c02b811b15a2 0x1e5a02bc05d07ae 0x66402b8a1f022e 0x13e4295887706f6) (w 0x17ac402899b10f6 0x106c33c83690a42 0x42c052405785b2 0x106c4cd887b04be)) (q (w 0xb6402b85eb05e7 0x2d8c43c405789ae 0x11342f185dd10ee 0x8c50d805d10da) (w 0x15c2f5880509f2 0x4ca02bc41b0cf2 0x17ac4cd805700da 0x1ae444a405785b2))) (q (q (w 0x52463685e709e6 0x280c099c829110a 0x8c19e805d004a 0x41216cc057024e) (w 0x2c0405b80bb07b2 0x2ee22685c71816 0x1bc3b58141076d 0xbcc08581c90a42)) (q (w 0x135c30583e515a2 0x4340a3802300ba 0xdee20d88771336 0x21b422681411815) (w 0x268c02e83d70836 0x178c43b837b10f6 0x266c08681470836 0x50405d437b8bd6)))) (q (q (q (w 0x17401281e510f6 0x1f844128867024e 0x21b44cd810d028e 0xdec02b43938836) (w 0x22c202bc4f305b2 0x13cc35c82d98bce 0x49c02e81490f7e 0x52601288a1105a)) (q (w 0x514184806703f5 0x7ee086800903b2 0x11341eb84f318a1 0xdee37e870f071e) (w 0x52205dc4b50175 0x2941bd426184c2 0x3645648cc90bce 0x17413080b301a6))) (q (q (w 0x15c0a481fb0a76 0x2ec37e426189ae 0x56c37780a509e6 0x364564828d1992) (w 0x17401284d701a6 0x174012813286f7 0x4ce0938023067a 0x13cc05d81e51291)) (q (w 0x244c02e802506f6 0x1fd402b884b11c6 0x14ec0fd8261028e 0x49c0a4810d0266) (w 0x298c62840bb80ae 0x2d8c2f081088267 0x174011831509f2 0xab40c98d34828f))))) (q (q (q (q (w 0x7ee1c78d3e8293 0x1c3c37e844d028d 0x2b2466485e7014a 0x364069853b09ae) (w 0x4dc1d38308828f 0x36400a81d90236 0x9840a382f084c3 0x136a0a3c0bb0cf2)) (q (w 0x11341eb87890e72 0x26ec37e870f07aa 0x986122825d0df6 0x2ebc182818110b1) (w 0x7942f382610612 0x522178c53b00ba 0x34d456685e704c2 0x2ec02b805d05e2))) (q (q (w 0x13e40a386790a76 0x1bc422686aa84c3 0x2b1c1a6891512a2 0x17841558109055e) (w 0x52417f8215042e 0x17420b84d701f2 0x8c18a84f90a76 0x9842f38193159a)) (q (w 0x51c0a28679028e 0x124319808c84c3 0x1bc24d86110c2e 0x1cd453b89d3146a) (w 0xf5c29184e10e6e 0x179c40f881b089a 0x4f400e8193159a 0x204c1c7814501f2)))) (q (q (q (w 0x98440c8801101a 0x9429d814713fe 0x15c011833d00ba 0x10bc02e408d8176) (w 0x22540318023062a 0x2345c284f90bce 0x18e05d8023067a 0x1742f0842f1165)) (q (w 0x4ec26b80250ada 0x8c05d867900c6 0x1bfc31c816e811b 0xb6205dc5650ace) (w 0x18e0318025011a 0x274c09780e50935 0x137439d87350d7a 0x21b2046c44d1426))) (q (q (w 0x105c21f844d18b6 0x12b426e40e580ba 0x146c39f89c101ca 0x21ec0a687bb084e) (w 0x1740e980c903da 0x13e44cd80571406 0x396031841b100a 0x27840ee8cb50d05)) (q (w 0xf341eb872710ee 0xe3c22681330936 0x2cc38a8b6910da 0x266c43a8a0300ba) (w 0x13e433c80231436 0x14bc031841b100a 0x4be0a280570c16 0x79438981dd0cb1)))))) (q (q (q (q (q (w 0x280c43d82f315a2 0x4ce4cd841b10d2 0x18c02b84d7025e 0x21b43aa8d56825f) (w 0x14840858275030a 0x21ec17983e5159a 0x15c43a805d09ae 0x3e40118a1b100a)) (q (w 0x266c097811b16d2 0x106c0318a030cf2 0x1741c7808c8277 0x21b403680b0811b) (w 0x46c50f813b011a 0x1f8409780f9022e 0x201450d84f901ca 0x21d450180230cf2))) (q (q (w 0x18c4cd80570836 0x280c4d1886c811b 0x19c1a840b18836 0x21dc5e282830616) (w 0x7ec39383d713c2 0x280c0598b690936 0x17420d8875071e 0x43409980b1089a)) (q (w 0x15c031899b011a 0x13cc1c984f309ae 0x23408680b10926 0x15e0318a031336) (w 0x1ca2031c96d121d 0x6c02e815100ea 0x16dc36b408d80ae 0x18dc5748a45148e)))) (q (q (q (w 0x1a02058c2b90cc2 0x291423b82b702ca 0x21f45ef83f70dfe 0x128c05984ab0162) (w 0x10fc34f86a1028a 0x40407e83870716 0x34843b184db01f2 0x1fc2ed887707ae)) (q (w 0x1d2c35b874500e6 0x278439f89c1141a 0x21c443988690e82 0x1f84402882510ce) (w 0x25d404688610dbe 0x1ca4213851b0e86 0x52c3d7805d02a2 0x19e402b801b09ae))) (q (q (w 0x2dec2ee847a8163 0x1cc16680470762 0xf5c69087630202 0x1cfc4e08a0d10ee) (w 0x209443387450d4e 0x1ca4213851b100a 0x52c3d7805d02a2 0x2c443a867909ae)) (q (w 0x23402b801b0062 0xc405888750bc6 0x2c602b801b011a 0x19436b85b716bd) (w 0x1d246768101154e 0x2db41c7838910ea 0x201405882c30706 0x218443888250fc2))))) (q (q (q (q (w 0x1cfc3a289d5011a 0x1ebc39484270a36 0x135c36f814b02a2 0x15c00d805d0cf2) (w 0x12d405e87a6811b 0x3962f3808c8163 0x1164097c5eb115d 0x37bc2f088b3084a)) (q (w 0x1b40e9803109e6 0x394458801b011a 0x4ee02b805d004a 0x79c1858b311845) (w 0x20242b6815106ae 0x17426b82c1044a 0x16c409d8057011a 0x51e01280e51162))) (q (q (w 0x6c392822b0759 0x776165835682cb 0x8b454b83b303cd 0x17421281dd042e) (w 0x52c40480e51162 0x23409d814702ca 0x15b401280570cf2 0x15c01284d70296)) (q (w 0x5962f088b2828f 0x51e0468025028e 0x16c40a5856d1675 0x51c2b085e11166) (w 0x23402b805d09ae 0x51e01280e51162 0xc2c4048d970841 0x941ab814b029e)))) (q (q (q (w 0x22c42d8814700ae 0x308a0a3c02501ca 0x1df44df814b0ada 0x8b43df8429152e) (w 0x15c26b8147042e 0x9407288b1011a 0x94046816500ba 0x2b437b413b8276)) (q (w 0x3ac0768071016a 0x14dc00080330ae6 0x22605a8088828f 0x16f4000805d0c7a) (w 0x3a20eec5bf02de 0x5bc0ee80ad0112 0x9ac29b8001028e 0x1fdc1148225107e))) (q (q (w 0x239c40d87d3029e 0x16f40728895109e 0x16fc623874b0d6e 0x1a9c54b808d0bfa) (w 0x52c3d7851b0e8a 0x17c4258821709ae 0x6c02e841702a2 0xafa044c0570cf2)) (q (w 0x185429284470aca 0x254433786290c26 0x1a744a986ed05c2 0xd5414982b70572) (w 0x28dc62385610a6e 0x22542fe85bf0e7e 0x9ac0a787f7109e 0x1d143538a97107e))))))) (q (q (q (q (q (q (w 0x135c0a587af0a36 0x5442f884b1042e 0x19e400d805d082e 0x15c11480e5044a) (w 0x19d44a9416f811a 0x22425584c303bb 0x1a9c54b87f702de 0x311c28d85610e8a)) (q (w 0x53c072821706aa 0x12c426b814b0f5e 0x17420b81510be2 0x772044c0570cf2) (w 0x12ac6a984c300da 0x6b418b81e882df 0x840248093020a 0xd842cc85fd0d06))) (q (q (w 0x1d8c69084db04f2 0x270451886a713c2 0x1cfc3a28741141a 0x3940468205004a) (w 0x12c426b814b0f5e 0x19e420b81510be2 0x1741eb853700ae 0x77659c81058b62)) (q (w 0x19e40a587af00ba 0x5ba0f2c05709ae 0x39402e856103ba 0x19e40a587af029e) (w 0x2cea0b7c4d700ae 0x135c0a587af0b62 0x77602b867900ba 0x278418b83010ce1)))) (q (q (q (w 0x1b43a08953057e 0x12f42608b3b043e 0x354c6118c470986 0x1740ee881b0fa6) (w 0x1ebc0a7815101ca 0x135c02b86790296 0x7720b7c16f0956 0x3943fb851b020a)) (q (w 0x135c0a587af029e 0x105c0a885f10962 0x41602b867900ba 0x2e634a80b91885) (w 0x302c04981010079 0xf602e8ced1612 0x15bc31d80730b0d 0x1e4429b84770dfe))) (q (q (w 0x3f409480b88127 0xf3c1ec80931646 0x6b434e86a3007a 0x1c2433e8319062e) (w 0x105c2f884b10842 0x14dc082816f00ba 0x1adc473884f112a 0x308c3a089e10e96)) (q (w 0x7940a887d31036 0x6c0a587af01ca 0xf626b80570cf2 0x2ec31b83b50ae9) (w 0xac405583a101da 0x1a843ae869d08c6 0x14dc34c86950d3e 0x11241da8b768127))))) (q (q (q (q (w 0x2d426e831701ce 0x5bc07e8cd90152 0x239c4278895020a 0x27043a586bd0d6e) (w 0x1f4c40d8c230e7e 0x1ebc07281e502a2 0x15c33c801b0296 0x33b205cc03d09ae)) (q (w 0x2ee02e83d90202 0x22540b780b90125 0x16fc35b88e7109e 0x1d2c01e80730b7a) (w 0x1f4c26b87af1846 0x79440d80bb020a 0x17c425880e50296 0x19e402e841702a2))) (q (q (w 0x51a049c0570036 0xf42de8093056e 0x1f4c611874b0d6e 0x225442788e71036) (w 0x52c3d780e503ca 0x6c02e815109ae 0x4140b780570cf2 0x118c055807c807b)) (q (w 0x291405a86950d3a 0x1cc34a40018002 0x1a741ab830b19b2 0x1af400082af0562) (w 0x16fc2de821f0d6e 0x2d1c05d8c470e96 0x24cc40d87d31846 0x77444a884f11ce)))) (q (q (q (w 0x224082816f007a 0x17420b85f10962 0x52c3d7815101ca 0x135c02b86790036) (w 0xf62f0894e8003 0x18ba03ec5e10119 0x16e434e8a630562 0x1f449b84630842)) (q (w 0x8407c80fd0d2a 0x2ec01e87631a42 0x1ebc072808d00ba 0x426b86790296) (w 0x2704506874b0d6e 0x22602b82b30e7e 0x39402e81030fa5 0x225a049c05702a2))) (q (q (w 0x109c000808900fa 0x15c00d805d0126 0xf5c5c3876280fb 0x12d4018803d0113) (w 0x2704506805d0956 0x2d600d851b0e7e 0x174049842700fa 0x135c0a587af0002)) (q (w 0x19e402b808d01ca 0x58c037884e80fb 0x1d8c47340b982be 0x2e403e80e786b6) (w 0x146c39f8a0d1462 0x39402e8093084e 0x15c33c814b0f5e 0x1ae440d407d89ae)))))) (q (q (q (q (q (w 0x2e6400880d0f6a 0x1b0c53182b701d5 0x8407c80fd000e 0x5b402e87631a42) (w 0xcc1028349007a 0x940a880b90176 0x2704506874b0d6e 0x174213851b0e7e)) (q (w 0x39c26b814b0f5e 0x146c05a873f141a 0x2e4049807d084e 0x394046805d004a) (w 0x19e40a587af02a2 0xce00084d700ae 0x23401985e10ff1 0xce0008057029e))) (q (q (w 0xf631e847901d1 0x22641b688ef026d 0x1bf202bc8cf067a 0x1f64ff86a517ea) (w 0x23615e84b90751 0xcf409186971131 0xc2447788cf00f6 0x44948025116a)) (q (w 0x3554503407b92be 0x28cc28089511232 0x54403f87d70c62 0x226440f8345029e) (w 0x24a403d801b0f62 0xc242f8895f0002 0x9445a83050616 0x62c32c82ac80f7)))) (q (q (q (w 0xcf443d889903b2 0xc8442488cf0836 0xc240fa807b0f02 0x22d4477893b060a) (w 0x15c43d407b804a 0x15e01288b50836 0x22640ce834510f5 0x24ec17c80570036)) (q (w 0x1ec01288b50be2 0x257404687fa80af 0x58405980c90127 0x25241b68d1d00fa) (w 0x14ec0c589190bd6 0x199c19e887b1132 0xa0419388cf0836 0x22d402b83071772))) (q (q (w 0x252202bc07b004a 0x2cc06480670126 0x96448c807d0bd6 0xcf443d88990a76) (w 0x9445a88cf0836 0x257c000892900f6 0x28cc27f407d80ae 0x1e6c68480a71782)) (q (w 0x22641a2887b0bce 0x4494807d0036 0x105c03d805712be 0x601288b500ba) (w 0x80410b827d0e89 0x13d467683571846 0x12c440f87d71252 0x7140a58151023e))))) (q (q (q (q (w 0x17c402e84170036 0x22d417d82ff01f2 0x3202bc001004a 0x1aec143818f0c6a) (w 0x64c4af85e7042a 0x24a437e82530066 0x43408d887b1132 0x233c20d833d023e)) (q (w 0x28c17f82fb00ae 0x17c401288b51276 0x3640a440578002 0x45c43d88990dfa) (w 0x233c20d833d0236 0x15c0008025116a 0x257c0ed840e80f7 0x24a417a803312a2))) (q (q (w 0x21ec08f881f0fae 0x22641a2814b02a2 0x3e402b807b0036 0x601288b50002) (w 0x255a02bc0bd0719 0x2262000c0010bc2 0x21ec1a2841b0036 0x27c0a240018002)) (q (w 0x18340c5825a80f7 0x1e3c1818afb0682 0x64c0ca802e80fb 0x28e00d8a388127) (w 0x2d63ff80330fe1 0x17b439083fd0185 0x39e583851681cb 0x1fc2076cc930001)))) (q (q (q (w 0x1cfc08f89c10446 0x3e43d980011846 0x40e32d878e8203 0xb42eb83790749) (w 0x6ac1d58171169a 0x25ac1f0832105fe 0x31c57a4105828a 0x36dc08280b3130a)) (q (w 0x7640a88d490962 0x18fc0da81c1042a 0xb543c783e10c52 0xd5c15786790062) (w 0x17842f683210bce 0x6c2f5872112d6 0x2b9c1f78cc6818f 0xfbc30d8a84820b))) (q (q (w 0x2b4c08282ea8247 0x6c39080c7039e 0xbaa063c32106ae 0x14244c341058036) (w 0x23544768629071e 0x178405e80ff11ca 0x1fac1b885eb0bda 0x331c479810505aa)) (q (w 0xd9c00a8019110e 0xd5c0638369001e 0xc8433c801b0062 0xa1432387a2818f) (w 0x8bc114822507c2 0x1e3a063c321018e 0x3fe11783210bce 0x3fc082c20f15f5)))))))) (q (q (q (q (w 0x40a07fc22907c2 0x55c0e281db0bc2 0xc8400d80ff06ae 0x73c12640ff818e) (w 0x31e00d80c701fe 0x1be4005801913f1 0x7cc1ab81d513ea 0x6600d824d0642)) (q (w 0x11ec5b284370201 0x12c401885710002 0x1ff40638151023e 0xd5c2be82df09e2) (w 0x5f4190801903e6 0x6c12681f7169a 0x18fc13640198532 0xc8400d89b303e6))) (q (q (w 0x2b9c6ec826c81ff 0x5dc190801b169a 0x15c417a83308203 0x1ca45b284170172) (w 0x143c20485ad00ba 0x4e4322861919d6 0x7f4080868d09e2 0x6c6628d930462)) (q (w 0x2b4c07c80c705de 0x640a780ff0606 0x156c02140b98642 0x50c3bf816b0ab2) (w 0x5dc0a88ceb0236 0x1c4c569813918ea 0x2b9c31f8cc71842 0xc0c09180b905d2)))) (w 0x640a780ff15a6 0xc8400d817d02ee 0x33 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1982578),(1,5132066197918740406717715165331656),(2,1121524965713928361),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1080962878159519856),(12,1139528366422450349),(13,1581239),(17,1572928),(18,59),(19,68915671629080378624761991),(23,126456119214201),(24,14362787926),(25,1024091),(26,9150422813657874776121),(28,116010826260627),(29,9298212975317508284491),(30,25577393810343913037974723889035387714191533195281),(32,626472924476817994562544238760),(34,113643639274792352479641625),(35,562165579976300144974562315531499812175906),(38,12765664862997775466522),(39,136351724200070),(40,1099011915244781735),(41,8707854109071897878667),(43,3800425643785501204505),(46,78),(47,120410953146502),(49,12483739822),(51,1121499123834839191),(52,1103514964244193426),(54,1761465),(55,13355924648408021327914),(61,12013748371),(62,344405969339219948460585438679841136541866),(63,1135039060446134318),(64,25942769225118331704216396750799578304220217090054),(65,7158165463547801387146),(66,8929192508411927126171),(68,7018540732099647441786795872354383),(69,5132063721736688653471193010454680),(70,36574175471421785630777366),(72,11677581358),(73,100617059360889),(75,9187568539678109270162),(80,1058466322848080019),(81,127005874454574),(82,8966135553199758074039),(88,414378999977271321),(90,138553096077336),(93,50033148010507),(96,12550611091),(97,1094496220117393614),(98,69521389070625237620080840),(99,1139528366422450351),(102,76473745663680669208248497),(103,118210990121095),(104,9335174029561348759733),(107,911200341589567198147782778960),(111,1121528812863496361),(112,1139547611231650008),(114,1099011914573996207),(115,3394597270315533418566),(118,1017933926738837618),(119,15503720634),(120,4464621029225755238425),(121,1121529364297031849),(122,1139516820946280621),(125,409875949568630810),(130,1103484725191123119),(131,222849156487367540645478612998),(132,1080966727188471920),(133,14429905074),(136,344407132474578344959339436282059079123114),(137,5111642646223766930734879345967238),(144,8634062628076712738963),(146,1540347076876484630),(149,103366643630227),(150,614084150112145694543290228761),(151,102266326270010),(153,8486484164189954982002),(154,34760233285634986286137366),(157,12483272795),(158,102814740168732),(160,963875885051740249),(164,58035339248042367847194774),(169,8633895931661332865078),(170,5132066197314093011453614564507799),(173,80273610948643),(176,1121499123901980838),(178,102266326351930),(179,873792345753075846),(180,873796743799586950),(181,124804368777350),(185,1053939631262097546),(186,873797843311214726),(193,1026919682631073959),(195,846820506821127387566534443087),(196,10846928735012546469894),(203,70427898891316682393043092),(205,1139544862318100657),(206,42041744304102182934816051328898687147),(207,864790096179986600),(208,139104932995265),(210,8929061902373466005673),(211,136904567341239),(212,487301465229079083184048208329127470645254),(213,133605830647955),(215,1080966725309087856),(230,12765664862996902658067),(232,4169428079804328591439),(233,1515673),(239,73148646149317538956542123),(240,8965928365623847772328),(241,1053944578930204810),(245,116009685147786),(246,73450729886136926427529366),(247,1117010367815032890),(248,129359047465727611898249228),(252,842274847359090842),(255,9335079424828693086347),(257,1094480824873951386),(259,1630361895557537869),(260,1116998272919207993),(261,1121523315976364201),(262,73148092607368896418242694),(268,8855486620552029077654),(269,73449143448125039587704966),(272,13577312604387052888081),(281,8965964399369407094918),(282,8892357563211104788625),(283,7121262966551994310710),(285,2332724718724998253256490438705158),(286,103367400792108542871592982),(287,8966135551550423122054),(288,1338782651207984607975840436797446),(289,68916852234211894783967389),(292,76473745663674070930456748),(293,986406528444940463),(295,8966113033551817031834),(296,562165413741641321675455296180960576946210),(300,120409074098311),(306,133606837543093),(307,1089971177462849682),(308,1089973376486105234),(311,8634112156672665083962),(313,8634112154473641828406),(315,824254399656312878),(317,1974499),(321,129205167079563),(322,1094480824873951402),(323,1121496923670519943),(324,1058466323049865370),(326,100615448510488),(328,9334903783343110029358),(330,14429667463),(338,873801144329429145),(346,101167352037531),(349,1094492919300546707),(354,2373205349243847972272472986828806),(355,8929061901823173116039),(356,869297543829495962),(357,136904768463029),(365,579420622632305915048553037976),(366,972895730300936330),(369,1121522214183026840),(370,4908912641489139218137072927146134),(371,1116998273120780440),(378,481935189854076945),(379,869298643609649198),(390,5030639288877096410457339300364434),(391,8486344547653704138899),(392,1053963273782313099),(393,1094495670428688586),(398,8929282597998741119115),(399,9335174029561348718773),(405,131954281660528),(406,7121285486749288890523),(407,614091709883496945490031198354),(409,9335137971623983227054),(410,9187573049875075080398),(411,68915671633577930871070874),(412,1089987120515678387),(413,124806650757288),(416,8412557571359201657000),(417,8634062628076712550547),(419,599232500292500697545736077446),(421,133055269994707),(423,869297544769167533),(433,14497276099),(434,35063092001902990348443728),(437,1657386792527667271),(438,12282183815),(440,74959009283906837427200087),(446,1035949424760234190),(454,463919145969909782),(458,8633923006042299809964),(460,8966104026902922125513),(461,601708682971479263127449272524),(463,1040450275608510671),(468,36574175471422336863240214),(470,1121502422705234089),(471,508963388647989270),(476,1094495120404390089),(478,1094502817254269082),(482,1052319762415772496972126568496),(485,14698070155),(488,842270998598467723),(490,111829881547431942942285874),(494,3948044634571011342365),(495,12175328519691929477130),(496,9334921798841533825192),(498,133602676686913),(499,284758551601751306392154980378),(501,4612231017208245100569),(502,9335083945472898482290),(504,1053955576194228362),(506,1053962173398212746),(509,1504253408134668358),(510,1099011914909573335),(513,1094495120471548039),(514,126941195970631135958482956),(515,810742502202146832),(518,9150688562879261024410),(519,1139516821147631786),(525,1572911),(526,931005871429744064899861381174),(527,616563056268892241041244569784),(528,563009332955283485),(529,47834058006550),(533,508966137426731025),(534,8080642294215360282803),(536,1058466323049701515),(537,100067235717174),(540,1139544861982597307),(541,131955422773392),(542,76473745672675772358877330),(546,74960485199096212155089048),(549,4243161012353412309014),(559,72542670466868099532832912),(565,873796744336531594),(567,1089990970819895442),(568,1089990970954113170),(570,1090000867967975594),(573,131953610571888),(576,139100771729565),(578,1121514518809747640),(586,129205234262155),(591,76473561097148644541825180),(599,1139513522008727722),(600,131955220938833),(601,9298145413631751454874),(607,102816686727315),(611,8412692696941886718105),(613,58639802162356030840946826),(616,136354006220952),(625,9335174031210683580598),(639,599233709255209296722970951818),(648,138553297944732),(658,194620672491619),(664,16242262243),(665,819750799357370422),(666,1094477526137757831),(669,118210050842799),(675,73148720008353628869181578),(678,1080981568514555993),(692,9150548933144977547322),(702,9335169527061367193780),(706,9150666052579047956630),(710,986407629835837594),(712,8412710711340798935190),(713,9150454359204419666040),(740,13208413754460270772294),(743,1139547611231781052),(746,1135039063399415980),(768,1035926881885814886),(769,846820508149126327687409426454),(790,114852565058373786924490781),(792,1058448728716075162),(807,1859791),(808,1117027414004367540),(809,9298262528113656627335),(810,1135043461982617780),(815,842269899086995622),(836,569517103203583678677785837703),(839,856730678146176996341057290266),(841,1099011912761753775),(842,14351864145614343323654),(844,14499438098204019736582),(845,14647012050793696149510),(848,15089733908562725388294),(850,842269348794122374),(851,3481969),(852,940906974040123966614305194044),(857,14499591230488700059682),(859,3547417),(861,626472622208523650349258932401),(862,3547421),(866,14499591248083033849922),(867,102265117949968),(869,968380584526274698),(872,819750794995089425),(876,1040432681274720431),(879,12215238809),(880,126034501605920164077453324),(881,3547447),(882,69823878640316744065187990),(893,1035908187906162790),(901,1116972981198831736),(903,1053922586415644778),(904,125903880405126),(905,15705358563),(909,3481935),(912,1859759),(914,837769598330044584),(916,100067236249616),(918,3514711),(920,13356005721448725102666),(921,3416411),(926,136355885326525),(931,309520072839559989372977274906),(937,9187577558973267247304),(939,2941271),(940,3481959),(945,12322906976431257542726),(955,842274847292006575),(956,1080983771161509969),(957,1121521114201645228),(959,121510666248348),(967,9335151511563211866284),(969,1094495120404078731),(973,8929066404873044705419),(975,58639802135330033620893830),(976,76473745663672971553325268),(980,118210050629767),(983,138553096110173),(997,7158178969948368552070),(1007,684627416971264024),(1022,1139543762806513837),(1045,819735405792378934),(1047,837749804301860922),(1054,927821796849270862),(1055,1053941280395296874),(1056,963869287847886934),(1060,1026919682631098536),(1062,133605831188693),(1067,120410617757883),(1071,1135006073687965820),(1133,58657297095320941465881648524662882392),(1178,8966144560948835467414),(1182,1139547611231748280),(1201,1094495120471548102),(1205,1139544311555645621),(1207,3383655),(1209,12987624852554333225052),(1210,3449209),(1212,981886983817895994),(1215,1657386792527921231),(1216,544999332760977464),(1219,13872496542763753201752),(1221,299615645461891774238419107865),(1227,837755298839748666),(1231,12483674177),(1232,8965991420966902775942),(1233,14429905050),(1241,139104596893867),(1243,1139547611231617208),(1245,963850593868234838),(1247,3514721),(1248,3383643),(1251,1134987379708313724),(1254,3394597274163891191830),(1256,16980418780),(1257,3449175),(1258,3383639),(1259,26599578134329822517215302),(1260,138555110088899),(1262,1117010367546597430),(1263,2892119),(1264,3416445),(1269,1099011913835569335),(1270,14315123807345938333762),(1272,16980418748),(1274,1139516821147631770),(1275,14698373270),(1276,873796744336457862),(1277,102814740168794),(1279,12550586507),(1280,14430003350),(1281,12886393006),(1283,37783101309053563637825553),(1284,1139547611231699122),(1285,57491443542417847953778846112267059206),(1286,3383631),(1288,2842967),(1290,1139547611231748312),(1295,783706608773414958),(1297,1094495120403906699),(1298,1035923583082487942),(1300,16711983288),(1303,1117010367009726510),(1304,3383659),(1305,986406528444915883),(1306,3449203),(1307,3383667),(1311,102816485294234),(1312,102816753819802),(1314,3122240455364105195389349438561857214248787978),(1315,16616688715103144019930474951534026758),(1316,1693419988129865753),(1322,284758551601733291994249576486),(1326,120960977617083),(1328,14429667475),(1329,1261591),(1336,14698569875),(1338,16174809274),(1339,3481963),(1343,14698438810),(1345,126456723587174),(1346,1139544860908855483),(1350,12282380441),(1351,105564794454040),(1352,960675626661731354803788120098),(1354,1094495120404332698),(1355,13577366650333239574576),(1357,118211594215559),(1358,842273747377643670),(1364,968389382498336903),(1371,874060931337305936670510252112),(1372,14362820694),(1378,819734302320672815),(1380,124806851911818),(1381,9298280542513307254996),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1386,4169446095852172599366),(1387,9039899997201130422428),(1388,1094495120471548054),(1390,1094498968963555482),(1392,136905573990569),(1393,120410617782426),(1394,1094498968359362743),(1397,4464621029225755246617),(1399,9335174031210683621558),(1400,120409141239986),(1402,396364601333694486),(1403,810743601982406702),(1405,134702725243050),(1408,414381199403401242),(1409,1099011914909311159),(1410,950361788171845811),(1411,1589814654229102662),(1412,396360752975921222),(1414,8966176068551893532811),(1424,1089998668676251814),(1426,9298276039463033012434),(1431,118761685926023),(1434,76473745663680668939780273),(1436,193521630543951),(1443,508966138500808783),(1444,9298194954321929101383),(1445,133603012305043),(1446,1139540462862344379),(1451,864791196094267560),(1458,119858982666330),(1460,824254399454986286),(1464,284758853980834210783664201807),(1465,133605831155925),(1469,13577366650333239771215),(1472,103366643630131),(1474,105565331357724),(1483,14020088509751939129436),(1488,8080583716077814079510),(1494,193521630511183),(1495,76169411027718040785748122),(1500,1139516821147566234),(1502,119859653820506),(1503,1089975025887764626),(1504,8929066404872709161106),(1507,12618036865563303231567),(1508,103369872980071943854538774),(1509,70729097265498520244568235),(1512,1094477526137757862),(1514,136904768422005),(1519,9187505488733838868674),(1520,138551351492732),(1524,1139547609687875765),(1525,8929070911221921120426),(1526,626471715514145429128184512692),(1530,842273746773524627),(1531,1135041812513849533),(1534,1103514961828012178),(1535,6715398552734161813527),(1537,616563056305785725889457619113),(1538,103367400792108542938767439),(1540,1026942225639629000),(1543,1094478076094898330),(1544,1914087023150121030),(1547,73450729886136926427529384),(1550,9335174029561080512725),(1556,106394770402113085169139856),(1561,1121529913046393045),(1562,842273196279382070),(1566,1094477525197996179),(1567,1089990971155439762),(1571,508963938672173104),(1572,508963938403483665),(1574,12618090910408166268998),(1578,1139547609419415733),(1583,9150553451042148909206),(1584,15369650290),(1585,106115220611121),(1587,1094478076094660755),(1589,1121529913046163637),(1590,105565331259408),(1591,792729753094529159),(1593,7121294495598012334134),(1595,42041886280970014250817021570335572137),(1598,864786795765776518),(1601,6899906535768877908119),(1602,788223404620783751),(1604,873796744135131270),(1606,9187311815255613735056),(1607,8486470663288824971398),(1608,96218677297201),(1610,1094498968963571893),(1611,73450582456316567458594962),(1615,981902926401323098),(1617,73147133372170714242826386),(1618,75264598406562216347639958),(1622,9335151499467107565724),(1623,5132053817913626334644123978662043),(1627,1085473625619234989),(1630,9187577545776375971992),(1631,134706416558269),(1634,1139516821147680944),(1635,1139547611231699154),(1636,100615448510550),(1638,963870386017198219),(1648,126456052432998),(1651,193522435817501),(1653,120409141239978),(1656,8412584591307564245127),(1657,564559297937638673671957897362),(1660,120409074057386),(1662,119859251167322),(1665,8117553796213009563823),(1667,9298276039463032750258),(1668,8634062630277010899082),(1669,1139547610761617589),(1675,9335174003719671251113),(1678,101716571013289),(1685,128655746842730),(1687,9335106460720444039306),(1688,309521584107388850967010287633),(1689,968374534997622918),(1690,58035339212007522172059782),(1691,968374537145409671),(1698,1103507265045233832),(1700,136353804386393),(1702,9335147005211651268781),(1705,1053959970750283865),(1717,4243161012903637917722),(1720,133602945056915),(1722,1139540461855793340),(1724,76473745663680668939780263),(1732,9335151511563211907253),(1734,101167352037529),(1735,1080963428250927248),(1739,1116994972370542650),(1741,1139547609419407541),(1750,1135024764043100249),(1752,1035911484024758359),(1759,626472924476808980763803721880),(1772,8855504605810728960144),(1783,963872585039945786),(1784,963856092365529116),(1787,8523269561548874596490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872382 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bbc27185a30221 0x6c31f85cf0f1e 0x68400c832113e2 0x123c04c80ae8087) (w 0x2be16b828e8133 0x6ec0df84870ced 0x2bc1f08cad1a2e 0x52c1828af10132)) (q (w 0x215c24f40998642 0x6ec0df85a50cee 0xf845f583391a2e 0x1e3c21c814b0036) (w 0x3762057c1a10642 0x5e413f8cc502a2 0x68421c8099015e 0x2ff417f807a8133))) (q (q (w 0x1794344816680f7 0x143c3bf85e306ea 0x2bc414181170286 0x6f403d8305072a) (w 0xf845f58d170366 0x52c04c864b091a 0x6406383210036 0x16841ca407b8086)) (q (w 0x2fac5a680c70032 0x10c00d807b17d2 0xbfc09540998642 0x2fa45f5809917fa) (w 0x6c021807b150a 0x168457d40438642 0x6c5428b4d17da 0xe3403a8bfe80f7)))) (q (q (q (w 0x33840a88729084e 0x352404cc01b00ba 0x31c0188043015f 0x17a444440438036) (w 0x1b4205cc01b0086 0x1ef405c80c70036 0x10a05cc1510036 0x178c16d40ff8bba)) (q (w 0x2ee2080c11f19d6 0x64063801b05b6 0x201417a88768207 0x3e4394834516ca) (w 0x4040a585e30206 0x6c00c80c70642 0x53c0a880b90086 0x10e2a18d448033))) (q (q (w 0x2008c01102e5 0x1ff41ca40b98c4e 0x4065e5840e818f 0x31da066c0cd0001) (w 0x3152081ca2917be 0x8dc562411197be 0x1032091c01b1112 0x24aa094c3fd085a)) (q (w 0x25846668033061a 0xcf40118321029e 0x226c1838c3d13fe 0x164a09bc72115a2) (w 0x4e649f8cf118de 0x4e444d833d11a1 0x28fc18381371342 0x4de4798ad10612))))) (q (q (q (q (w 0x2c09b836d177d 0x23cc4fc4139860e 0x13c3cd41478272 0xc2409b81470272) (w 0x34240538cf8809f 0x4e609d88b8814f 0x99a09dc02519fa 0x48a008cbeb0022)) (q (w 0x172c0884123868a 0x6040688d0b0032 0x1184000411185ae 0x55e3058268828f) (w 0x20afc2570001 0x188400041638c8e 0x5be30f800082db 0x19420b8c6230001))) (q (q (w 0x2684000418f8c16 0x6b63058530832b 0x99a0d9c61d0001 0x182c23741bb8c16) (w 0x6fe31f8000837b 0x11c20e0c45d0001 0x186c00041c58c16 0x77612f800083b7)) (q (w 0x20f2c2630001 0x182c56541e7952a 0x7ce572800083d3 0x20fbcadd0001) (w 0xf9400041fb964a 0x806586800083fb 0x2102cacd0001 0x2134000421f9696)))) (q (q (q (w 0x89661980008447 0x2115c9630001 0x2dcc000422d982e 0x8c61cc8000845f) (w 0x211bcc970001 0x31ac000424d992a 0x96e3058ca284af 0x212fc60b0f35)) (q (w 0x182c5fb4261995e 0x99e3058cbe84c7 0x2134cca50001 0x2824000426b98ce) (w 0x9d6349800084db 0x213ccd070001 0xff4000427d8806 0xa3e29a80008503))) (q (q (w 0x214ccb030001 0x173c00042b397a2 0xb064ec8000857f 0x15f2161c60b0ca5) (w 0x182c35d42cd8c16 0xb5e4f5800085ab 0x216cc93d0001 0xef400042db8f26)) (q (w 0xb861dc800085bf 0x2174c9350001 0x182c23a42eb92d6 0xbce4db800085e3) (w 0x2180cb350001 0x182c46d431595de 0xb9630582e4862f 0x151a028c0510001)))))) (q (q (q (q (q (w 0x36fc00043198c16 0xce66bc80008663 0x6921a4ca230001 0x182c04241a58c16) (w 0xaee15d8000810b 0x8321a3c60b068d 0x6ac000420d8c16 0x30e06180008357)) (q (w 0x2189c3130001 0xe6c000434d9a9a 0xc76305831c86a3 0x2c82079c60b01e5) (w 0x2b4400043618c16 0x77e30581de86d3 0x2faa1bdc60b09fd 0x1e8400043838c16))) (q (q (w 0xe4e66380008713 0x21caca150001 0x182c1a5415582aa 0xe5e60780008697) (w 0x672132c2650001 0x182c04b419d8c16 0x7860f08000812f 0x210dc21b0001)) (q (w 0x182c5e042338466 0xe6e3058c3e8733 0x2034c60b00d1 0x93c00042498492) (w 0x1060208000849f 0x20f6c1ed0001 0xa1400042038406 0xcbe1978000850b)))) (q (q (q (w 0x2163c60b058d 0x8fc00040e181c2 0xe8656c8000847f 0x219ac3350001) (w 0xc3400040a5814a 0xe966b88000861b 0x203ec60b00f9 0x182c03d40e581ca)) (q (w 0x31e30580c680f7 0x2094c1290001 0x182c0084001826e 0x6dc0a6803e8023) (w 0x27c04d800b01ee 0x26c0cb403f853a 0x366c33a8157007e 0x1ebc503403f85a6))) (q (q (w 0x20fc203801710be 0xd5c1a78cc50616 0x1ea40a8828500da 0x60a00bc295023e) (w 0x9841f681db095e 0x84c2f6872105d6 0x2c045de409b8382 0x1ea400b809b0f5e)) (q (w 0x64c2f385e101f2 0x12ac1098211031a 0x2c54d839b087e 0xac16e8295023e) (w 0xcc5f040178012 0x27c403e402b977a 0x345ef8c0280fb 0x17541128257082a))))) (q (q (q (q (w 0xd3c04b8a2900d6 0x1784390800f0016 0x179c00485ed07ea 0x1ea4288802b00da) (w 0x178421d8295023e 0x197c1f0406b8bda 0x4444f883ad19e2 0x1d4a04bc00f0642)) (q (w 0x13340678c1d087a 0x1ea4005809702b2 0x17ac2f08295023e 0xa1c0ac409b802e) (w 0x26c03540cf8036 0x1ae3d48017019e 0xb0c131810506ad 0x5c04b84c50cd2))) (q (q (w 0x86433740978bc2 0x17ac2f0822906aa 0xbf403683568137 0x36c04b809b042a) (w 0xcb204bc295002e 0x318405c826919e2 0x13340ac809704ae 0x1ea414a806b165e)) (q (w 0xb2035c72101b6 0x317c26a849d078e 0xc5c019803a805b 0xe1c02e8c2901ce) (w 0x8bc04584a90f5e 0x12ac016848908fe 0x249a016c01b0962 0x22343f88923025a)))) (q (q (q (w 0x25cc39f89c109ba 0x1a40b18cf0812f 0x1ebc04589d1198a 0x2c02e806d012e) (w 0xe7406284a5087e 0x17ac00d802d094e 0x17b400b806b029e 0x3e439085e10bce)) (q (w 0xa5408f80db0f52 0x31b417a8bbc805b 0x179c07c8d2b170a 0x47c3d4802d0a76) (w 0xbfc222402d852a 0x1ae1558d3704fe 0x89c021878f0055 0xbec17f8215190a))) (q (q (w 0xac1918b56812f 0x8541818c85044e 0xbac0348c5e8137 0xac5ab878f1a5e) (w 0x71a05cc00b0012 0x73c17e80b9006e 0xb9c04b809b041e 0x1784390858500d6)) (q (w 0xa5408f85e70bd6 0xb40a8814d002e 0xc252406b81b6 0x19a459740038cca) (w 0x9b40018069038e 0xdc1ce800b0f1e 0xc7c034800d0952 0xbf4015878f04da))))))) (q (q (q (q (q (q (w 0x1c84005820f039e 0x17b42f585e70bc2 0x864165800c8007 0x8541818c85044e) (w 0x178414a811f0006 0x54417180170bd6 0x36c016814d00d6 0x343bb866e8007)) (q (w 0x321411382190086 0xb8c00182ff042a 0x5c2f585e1052a 0x36c0168151029a) (w 0x8a001c53b00d6 0x63c656400b867a 0xdcc26a8362801b 0x53c0ca823f037e))) (q (q (w 0x7640ce87130f1e 0x27c44fa85eb039e 0x179c0018bb90642 0x1f2c18340178bc2) (w 0xcc44e402d84d6 0xae414d4037911a 0x1d2c3718037016a 0x85405981851852)) (q (w 0x654094804f13fe 0x1c4c13c824505f2 0xb41a985ed0bd6 0x6c00182030582) (w 0x53c0a880170bce 0x96c12f80a680d3 0x1ae2f3801b1466 0x35464f8033138d)))) (q (q (q (w 0x17b4035814504be 0x1a400b801b0006 0x1aa46318a9680d3 0x2a4204bc033124e) (w 0x29141b582b70562 0x111c34a83f713da 0x3f453184ab17be 0x1c4044876309b6)) (q (w 0x24b401d868f00e6 0x1f6c4ad882311ea 0x25c47b885d1282 0x53c05a803700ba) (w 0x1d2c35b806d1452 0x1a9c39f89c1141a 0x146c3a089e10e8a 0x1ac3d785e70036))) (q (q (w 0x1a40a884b10296 0x255201dc5e1002e 0xec04dc9250066 0xee00b85e700d6) (w 0x291405682b10101 0x2f7c34a83f713da 0xe2c531830b0956 0x2243b180fd0346)) (q (w 0x2534016807300e2 0x23d4496868f10be 0x21744a087db1046 0x278404d809711ee) (w 0x1af450689c10d4e 0x1cfc3a287410d6e 0xdc05a851b0e96 0x52c00d80030f5e))))) (q (q (q (q (w 0x5c0a884b1029e 0x179c2f582030bc2 0xd3c514805d0076 0x107a00bc06900da) (w 0x79c0a386cb07c6 0x5c12582e914fe 0x17ac19a806d1452 0xc2200bc03b00d2)) (q (w 0x19d40ed858303c2 0xe145ef8485197a 0x17b400b402d9452 0xddc1d6800c802f) (w 0xe0c0e781671092 0x3619087110036 0x5d401dc1431401 0x27ec01989c7001a))) (q (q (w 0xc08d811f021a 0x5a006c017022e 0x13e43a3403b8076 0x103c0b689c70c52) (w 0x6bc01d87cb02d2 0x17b441e800d0bc2 0x4f44fd816b0e1e 0x5c07c81170236)) (q (w 0x30d2006c0030bce 0x45c08d8d330016 0x342200bc00d0006 0x34005403b828e) (w 0x1ae699882a80d3 0x5c001806914c2 0x44c34380e480d3 0xc0a38a5d027e)))) (q (q (q (w 0xc244d1825f001a 0x5c03481d9060e 0xc006802a8007 0x225a015c0171346) (w 0xcf454187e315d6 0x4104802300ba 0x1c840098d1d02aa 0x342f685eb07da)) (q (w 0x28fc12f80cb002a 0x268c4ff85e10006 0x764183802b064e 0x21ba000c01700d2) (w 0x22a2001c87f0066 0x304200ac0250272 0xe3c4eb872b0be6 0x5e5b883d7178e))) (q (q (w 0x22ca015c4251611 0x9402e88b115aa 0x174000843280d3 0x280c0918cc48103) (w 0x342c000806d10c2 0x221c4488bdf0822 0x94440805d082e 0x179c0a984da8113)) (q (w 0x13c402e888d089a 0x5140598bc8812f 0x645018097023e 0x27544e080890062) (w 0x12ac27885190e7e 0xd2a044c0251102 0x26e52e809788fe 0x22544498273002d)))))) (q (q (q (q (q (w 0x17842f388970bd6 0x2234226805d0956 0x64501809b002f 0x26e01288810062) (w 0x16bc44b842b0f79 0x280c5a681a102a2 0x22404d800110c2 0x22601288810956)) (q (w 0x221c448858d17bd 0x26e0128881023e 0x3422053c43300b9 0x25e2f3825f012e) (w 0xdc08f809b014e 0x105c01288810112 0x47c04b408980ba 0x105c0128881002e))) (q (q (w 0x134200bc03100ba 0x22404080170dbe 0x90200bc0251102 0x1584331408184e2) (w 0x3f40e6408992ea 0x360068018812f 0xa0204dc025115e 0x17244c385210c52)) (q (w 0x8ac1a883871126 0x27c19740a79122 0x16bc0b884390d1a 0x158c4c38b470c52) (w 0x224c20e88890412 0x29c2f185e5098e 0x51c2c885db112e 0x221c44885030a0a)))) (q (q (q (w 0x1d0c4ba873f12de 0x29e44d84f10a32 0x10941288477178d 0x27c17440b993aa) (w 0x27e11b80ed0356 0xc1c67982db02e5 0x26041578209198a 0x2f7c44d873d03f6)) (q (w 0x93444384ab098e 0x3b40f282810c52 0x1c4c0fb8891013e 0x51c27584f115c6) (w 0x1ef411a80868197 0x22442128427112e 0x21c583851a810f 0xe1c1df888900aa))) (q (q (w 0x9f411582311056 0x13c41e682e10196 0x13ac0f38ae3070a 0x9340a3888703ee) (w 0x1c4c04f80ed03ca 0x51c52e40559122 0x152043c891013e 0x9f41a8882b0862)) (q (w 0x51c4438ae317be 0x224404f80ed03ca 0x224408f809e8197 0x157c0538054819f) (w 0x9f454d80290956 0x7ec44882e905be 0xa60a382230196 0xa441582db0619))))) (q (q (q (q (w 0x27c07681e50196 0x21c06782231122 0x10942ed88968053 0xe8c44487131612) (w 0x51c2548aa9070e 0x12ac18983cd0052 0x20aa02ac0db04fa 0x13ac02c80550232)) (q (w 0x220202ac1470626 0x93c08f8059804a 0x21e44880551812 0x17ac441833f10c1) (w 0x47c01d82db1772 0x49c28a80a70e26 0x132425584870052 0x21e02a808706f2))) (q (q (w 0x16ac43082c90835 0xf3439888950bce 0x141c08a889d03ce 0xa42908087100e) (w 0x22245d6873f1462 0x225c02c80550956 0xa4327802904f6 0x21e08e882a80b3)) (q (w 0xe7c38982890142 0xe8413e8029028e 0x27404340a180b2 0x156438985a7049e) (w 0x9f411583a10142 0xa6014805500b2 0x16c42b08bd50cfd 0x27843a286a716f6)))) (q (q (q (w 0xd1401b40558e82 0x21e08d825e80b3 0x514626811f10dd 0x2bd439f80b313aa) (w 0x2760488425175a 0x21f41b084b9070e 0x21b416881910386 0x2a3c50185dd10f2)) (q (w 0x31f2050c01903a6 0x2da408b82ad0332 0x2bdc1a081ff1482 0x6450188730142) (w 0x1d0c04483608143 0x24404e8bad070e 0x21f4044c2bd0972 0x2a3c0ff819102c2))) (q (q (w 0x28437280c916d2 0x21cc43685dd10f2 0x17ac00c8a0310ca 0x1c3c1eb883c813b) (w 0x3e408b89fb009a 0x27fc0a78ccc8143 0x32e538837a814f 0x21e443e8089151d)) (q (w 0x6442ee820b0192 0xd040a2801b0146 0x77c0908cf90732 0x105c4368873035a) (w 0x17ac001811f0122 0x2e043094089813a 0x1b84292830b0cf6 0x41c03287510262)))))))) (q (q (q (q (q (q (q (w 0xe44038823b0d42 0xf3422886bd146e 0x1d2c39f874115ea 0x339c2138ba10162) (w 0x2f425a84230a02 0x5443f088050f76 0x280c43086df0296 0x2242c7831d04ee)) (q (w 0x21c443f84d7023e 0x21b40018867104a 0xbbc04e85eb0122 0x109c28e40658a8a) (w 0x1c601287bf00ba 0x22608c811d105d 0x1fcc49c84b503a1 0x17447082a50bc2))) (q (q (w 0xa6422685eb0c02 0x14ec420853d0a86 0x6040bf8025115a 0x24fa048c92102f6) (w 0x24412c802f034e 0x17ac01288ad0a76 0x6040bd8b57033e 0xf84392409182fe)) (q (w 0x6040bf80910036 0xfc4259409d82f6 0x179c000811f014e 0x105c43989210296) (w 0xe0402e83450066 0x217c048801b1122 0x6040bf817b013a 0x6040bf8724813b)))) (q (q (q (w 0x24400d809d02f6 0x27655b851a8123 0x4a051c1bd0185 0x2445ef40138122) (w 0x9e04880268187 0x90a067c0911091 0x2440ff40d58122 0x396048818281b7)) (q (w 0x922073c091066d 0x24402040ed8122 0x246048809e8083 0x1fa440685010161) (w 0x53c0a588d711ea 0x27e1af8001001a 0x228207bc34510cd 0x27c00540fd804a))) (q (q (w 0xd2204fc0fd01ee 0xa943f440f781ba 0x944508359096a 0x6c45d833f10ce) (w 0x23aa07ec09f110a 0x235c07e802b0bc2 0xcfc45088670a76 0xd741ad802500ba)) (q (w 0x27c442801b1176 0x3f608488b2813f 0x41622d837d09d5 0x22dc45780f11165) (w 0x9402e88810fca 0xcc400282d8820f 0x6c07e832a800b 0x16400140fd804a))))) (q (q (q (q (w 0x16408f81f880b3 0x18c36f806d01fe 0x1f8a07fc01b0bc2 0x42636f87e1068a) (w 0xc425a85dd0131 0x6c2f081090dbe 0x44e03a805c8223 0x2bdc698862b04c9)) (q (w 0x2184402887f10fa 0x18c084805d00ea 0x7a43038356822b 0x6c014801718e6) (w 0x181c021866e8053 0xd1417b835715e2 0x177408281150052 0x544394814b082e))) (q (q (w 0x47c07f8cb700ba 0x6c2f0805900c6 0xd1444d40298222 0x66c02180c6820b) (w 0x33141f085db04ca 0x3fc65b80290642 0xa600d85e100c6 0x201443f83eb10f9)) (q (w 0x22741f588068087 0x3cc02183451136 0xc2c66281090296 0x3fc014823906ae) (w 0x10e00d85e100c6 0x195414080af0061 0x7dc2ee81790dbe 0x16413d811f0086)))) (q (q (q (w 0x18c0148239198a 0x2be00d85e101fe 0x79c01d83e30059 0x37c25580990062) (w 0x177402181f7015e 0x17420b85db04f6 0xd5c0bc8cb70dbe 0x331402c811f14fe)) (q (w 0x3fc03180290472 0x1fa014c01b0bc2 0x54439480290226 0x4ac0dd402d8036) (w 0x47c016832113ea 0x117a01dc01b00c6 0x1b40a8803b0636 0xee014801b00c6))) (q (q (w 0x2b3c4bf40438002 0x7c204cc5af0d0a 0x291410e85b50396 0xa5c1238a47007a) (w 0x184430980950526 0xc2c04c868b0c52 0xfdc282807301ae 0x30c35b8a370d4e)) (q (w 0x1d2c39f8745137e 0x20b444084ab175a 0x10940a588091156 0x5443df805d1166) (w 0x68c13788b10fca 0x41c2f380d10e4a 0x944518029029e 0xec07a801b0bd6)))))) (q (q (q (q (q (w 0xf604f804300da 0x6e410a805303c5 0x8a41d686850d0e 0xf457086750206) (w 0x41c2f380d10e4a 0x17ac0a8814f0876 0xa402e841701ea 0x94451801b0076)) (q (w 0x340a01ec04300da 0x14e131837f08b6 0x22c402a815100e1 0x17433885e70956) (w 0x1b401480251166 0x6c014810680ab 0x154133805280e3 0x22e445185eb00e2))) (q (q (w 0x10c0a78025007a 0x1d12029c30b0076 0x140459c85e7078a 0x52c10b84b11012) (w 0x105c029835702a2 0x1b401488b300ba 0x10c012803d1172 0xec4023403b8076)) (q (w 0x178c03486631162 0x41c6cb82b901e2 0x12c44168881116e 0x53c3f2841702a2) (w 0x2ce43a189750e7e 0x17467e814b132e 0x6c01d80291166 0x26a01ec09f004a)))) (q (q (q (w 0xfdc2f589ed0716 0x111c34a84a30186 0x136c04b8387087e 0x22c41eb87630042) (w 0x28344e0803d0bce 0x265c05d8b390e7e 0x52c40481510962 0x22ac451813b19fa)) (q (w 0x9403188b3105a 0xa400d805d082e 0x402010c09f0076 0x40368cc50022) (w 0xc84014801b01a2 0x11ac0dd40118042 0x209450580f913ea 0x5c29b8565068a))) (q (q (w 0x3144e08c4700e6 0x1cfc1ba864b042e 0x32b466287290efe 0x52c24a8b390a1e) (w 0x13c41be806d02a2 0x178c03d8b6519c2 0x105c19080110bce 0x17400d80210076)) (q (w 0x5e00080588023 0x11ea01ec0010041 0x5c014803d0022 0x4600d803b0042) (w 0xb3416a85a10705 0x1b40a88cc51b1e 0x5c00883210052 0x400d803b0042))))) (q (q (q (q (w 0x12d402b40118042 0x54404d87e50962 0x17420b85eb029e 0x220403180310052) (w 0x4400d80250032 0x862f58062802f 0x18c6f783af025d 0x1f9405e80291166)) (q (w 0x9444080110062 0x342201dc14f0036 0x47c02e84170196 0x4400d803b014e) (w 0xb600b802d0bce 0x112c1c685eb1245 0xdc05a80bd096a 0x53c258802d00b2))) (q (q (w 0x44018801702a2 0xa400d805d082e 0x2f425a89cc8023 0x5e01b80b50f5e) (w 0x10fc08f80a71a11 0xcc28080b11246 0x2d2444988190fea 0x53c02e8417071e)) (q (w 0x4018800d0296 0x61a016c5eb0036 0xee02e851d13be 0x354c28085b10139) (w 0x35242a68df11b5a 0x342421f803b0956 0xb400b811f014e 0x12c4006814b029e)))) (q (q (q (w 0x544014805d082e 0x17ac00d80010062 0x41443e400d8bce 0x158c2618c48802f) (w 0x331410b8301002e 0x11ec008801900da 0x54439481090052 0xb600d800d19c2)) (q (w 0x1ca4016807500fd 0x6c0a8802900ba 0x14cc02e402d801a 0xee00d800d02a2) (w 0xc5403680cd06ad 0x4401480190642 0xea00cc02d0036 0x6403f803b868a))) (q (q (w 0x22a00cc00d0052 0x18a403f801b0bc6 0x25d401d88611492 0x5c261851d0e86) (w 0x544258802d0032 0x105c00686df0212 0x36014801b00ba 0xe3200bc01b0042)) (q (w 0x2f40a884b11bde 0x244018814f0fca 0xa402e84170e26 0x5c45788810022) (w 0x94006801b0276 0x3400d80630bce 0x5bc6c48b04802f 0x6fc2f3872104ea))))))) (q (q (q (q (q (q (w 0x18c01485eb020e 0x53c00880251146 0x3600d800d002e 0xab40e9827f05d9) (w 0x5e0068a748023 0x146421386c712f1 0x30144ea873f0a3a 0x94457805d09ae)) (q (w 0x51416380888033 0x1e407181588037 0x1ad40878077017e 0x1a6c00381450d5e) (w 0x1144059801f0096 0x3f40e883af0056 0xe3c00c88a9002e 0x2c440841b00ba))) (q (q (w 0x94457882d001a 0xf2c1a34007813e 0xb1c172825500d6 0x105c06e810b00da) (w 0x2c012888100ba 0x660068023133e 0x512010c02503dd 0x6c4cf40298112)) (q (w 0x2c01288810046 0x3246f7401b801a 0x6455c80070036 0x3400580251102) (w 0x32401f82aa8037 0x546f78a8d05a6 0x1c25580210036 0x2c44080191572)))) (q (q (q (w 0x311a003c025001a 0x26cc27880fd1922 0x6fc07085610bc2 0x1741ca8d9b01da) (w 0x944408023133e 0xf7a00cc00d0016 0xdbc27d870d172e 0x2e412889e10d42)) (q (w 0x1d04025808f003e 0x2eb4015838d0e7e 0x1741c7842503a2 0xb4c6c6401b813e) (w 0x2ae46f7801a8043 0x135c01288b9105a 0x9f402f401b802a 0x3400580251102))) (q (q (w 0xee00d8164805b 0x267c00c8015005a 0x9444080210046 0x267a00cc00d0016) (w 0x3401280230076 0x10fc3908392805b 0xb400b80fd03a2 0x8c4cf805d1572)) (q (w 0x3400588810042 0x22bc00380190956 0x1b41554019804a 0x94440801901ba) (w 0x5200cc00d0016 0x3dc0d980a30082 0xcd40358c8f02be 0x374085806d0576))))) (q (q (q (q (w 0x2204003805d082e 0xee006800b004a 0x178419c80290029 0x9444080070326) (w 0x34011899f0016 0xce42ed8712802b 0x324151802d04da 0xec00388af002a)) (q (w 0x2204011899f0326 0x56006800b004a 0xa74016872104d9 0x64c01d801503a6) (w 0x22bc011899f0032 0x340058881000e 0x24c4cf4007804a 0x3400588810046))) (q (q (w 0x560128007116e 0xaaa00cc0d9005d 0x22dc00a80190022 0x2c0128881000e) (w 0x1e00680ef001a 0x2ae42b483a901f9 0x32406e85e1006a 0x1c0c582ab0166)) (q (w 0x8c4cf800b1102 0x4601288b7001a 0x1f9445b8aeb00b9 0x267c2f588af004a) (w 0xb4416782af0046 0x1c006800b1102 0x9444080fd004a 0x4400ac00d0016)))) (q (q (q (w 0x1400d4011802e 0x69415580dd0bce 0x62c45780110042 0x3f4011899f000e) (w 0x3400580251102 0x267c2f58017002a 0x142002c00d0046 0x6440ea81e10516)) (q (w 0xe5c0ee82b306d2 0xd9c01c8df70236 0x28bc2104007800a 0x21fc40280670b62) (w 0x2ebc2f5887713ee 0xc9c192831d0616 0x1940e2820d02fa 0x37dc004811b000e))) (q (q (w 0x3420d83670072 0xaf40224007800a 0x1eac547887d12ea 0x27dc31680c900ce) (w 0x35443b84f1100a 0xc43f831d0622 0x9746fb81d501b6 0x1940bb80070046)) (q (w 0x106c4368869000a 0x33e40014011801a 0xaa45b481d501b6 0x106c03281770022) (w 0x462f58005001a 0xa2c64181d501c9 0x64450f82330236 0x87c14782a90db2)))))) (q (q (q (q (q (w 0x4416b81dd0566 0x14006841b000e 0x1c2ee80fc800f 0x4604289a2800f) (w 0x42c00082ab03fa 0x34011800701ba 0x440f64007800a 0x1406e80010556)) (q (w 0x27dc0024011800e 0x5e4ff8004802b 0x8f443781df19f1 0x148c2a7875b0e5a) (w 0x2cc151828310ee 0x245128177002e 0x44436838f000a 0x1c006841b10ea))) (q (q (w 0xbc2004c18500ba 0x75c2e683191aea 0xc9c2268a5510ee 0x91400a800310de) (w 0x2da463e82a9004e 0x1402e81850012 0x106c43a801110da 0x21f2004c007001a)) (q (w 0x240b082ab0032 0x1c006841b000a 0x13b409f8ad68013 0xda4389805b0532) (w 0x5dc08d82010266 0x7b41168a1f0466 0x14006841b051e 0xc3a004c009000e)))) (q (q (q (w 0x1c002800901a6 0x295422688dc8013 0x7743878d351a12 0x23942f38185048a) (w 0xaa4007836711b2 0x105c4ff84cb0556 0x12fc008800700ba 0x3e00680050012)) (q (w 0x23742a787570479 0x7cc684838f0a46 0x332437d80830e1e 0x12fc02e841703d6) (w 0x1c4c0c280d90166 0xa8c00280090c62 0x141e88007001e 0x4600782a30012))) (q (q (w 0xe3c22683e711d1 0x1bec04185e703e6 0x27ec56481eb1992 0x61400880f90236) (w 0x2425f800700ba 0x4600780d9000a 0x4d446e4017856a 0xd9c4748d090a46)) (q (w 0x332437d85e706e2 0x12fc02e84171912 0x32406c80b30012 0x141598161001e) (w 0x441538245000e 0xbc027401b802e 0x58400b801b03b2 0x2400380050022))))) (q (q (q (q (w 0x282003c00f01b2 0x179c052823d1422 0x2cc06c8ac913f6 0x1c036805d082e) (w 0x26002811f0236 0x7c02480b70101 0x1bc24d83d50c22 0x1cd453b89d3146a)) (q (w 0x28422685230e6e 0x27ec0ad87df0e1e 0x46c0058417004a 0xe3c0068005022e) (w 0xb12007c09f00ba 0x1bc1ea86110092 0x3400580250a46 0x4604f844d00ba))) (q (q (w 0x1c0e9806d1aa5 0x29dc51a8010802f 0x1340ae87370e6a 0x1741c783d707ce) (w 0x5c6b54011889a 0x43407c80111036 0x142f3800f003a 0x206a008c00703a6)) (q (w 0x138426e83d709ea 0x4411e87270e66 0x179c08680f9089a 0x1012008c05d000a) (w 0xf6c1fd82070b76 0x1a6436286b300c2 0x2a41da81890d9a 0x15240d880ab015a)))) (q (q (q (w 0x29dc07580e90a9e 0x274c35b871b0eb2 0x2c301872f0e56 0xe3c2a2800d0836) (w 0x5e04f852300ba 0x1c0e984b50fe1 0x6a200dc005023e 0x2c2439f83db12de)) (q (w 0x106c005805d0a3a 0x148c421801d001a 0x1de200fc09f124a 0x7c02e84170bc2) (w 0x249400d8017016e 0x210c48f88150fe2 0x179c007801d0022 0x47c00381d3055e))) (q (q (w 0x1741c78005021a 0x3c0ee8148801f 0x26002800d0012 0x21f407e84b91315) (w 0xd3419d877b0666 0x2940c281b50e26 0x15140368023040a 0x74c547805d071e)) (q (w 0x3420d8003000e 0x1b40a0400f800a 0x35ac006800703a6 0x21bc402800f0023) (w 0x3e420d800916d2 0x14086811f0236 0x444024009801a 0x47c07c841b10de))))))))) (q (q (q (q (q (w 0x3e0068005021a 0x248c40c83d701f5 0x1742f385eb128a 0x14086811f01f2) (w 0x442f58db08023 0x2400381d3001e 0x5240cc8874801f 0x2940b58ac9040a)) (q (w 0x106c004800f03ba 0x47c08d800700da 0x260068005022e 0x1f417682271919) (w 0xbfc17d8d1d042a 0x24742f0814904a6 0x64c01985e7040a 0x21b44dd8cc9121a))) (q (q (w 0x47c08b810d0012 0x1b4002841b0236 0x2600381d3001a 0x2fd44dd400f86da) (w 0x3c00289ff0d4a 0x1c036841b10da 0xa7c3cf4011801a 0x24002801101a6)) (q (w 0x106c436800f11b2 0x46006800700da 0x76400783a50435 0x29040024017800a) (w 0x1c2a00dc009000e 0xa3437d82d1011a 0x51407e80b301a6 0x19400d80cf0bc2)))) (q (q (q (w 0x3c0e781d9002e 0x1b400280230836 0x44004800d000e 0x2400c8144801f) (w 0x12041ee8804802f 0x294001886f0a42 0xa0c43b800700da 0x2e84002800d0836)) (q (w 0x21f425c801700ca 0x75402d801305a2 0x29040598b69053e 0x1b4002841b028a) (w 0x2a3c0e480110012 0x3c006800703a6 0x460048144801f 0x42009c3090009))) (q (q (w 0x240078013053e 0xa8454e400f800e 0x460028007001e 0x3420d82910609) (w 0xa740da8009000a 0x5e0088007001e 0xc57881f501cd 0xa740088013002e)) (q (w 0x106c0038009001e 0xeba001c005001a 0xc40a280b3096a 0x178444b811f0002) (w 0x2c00285eb1506 0x1e001800d1406 0x5442b80b30249 0x28344ea8419079a))))) (q (q (q (q (w 0x8c21482210ee6 0x2a0c1c785e1112e 0x4018800b0bd6 0xc002800d1406) (w 0x1c3f1400980ba 0x340058003029a 0x21c060837a800f 0x105c25589dd05e6)) (q (w 0x227402e8001023e 0x1c63680090b62 0x34ac00285e1112e 0x2c0e98a030bce) (w 0x52007c003001a 0x225c00783af0166 0x2c2f58a830bc2 0x3450180010062))) (q (q (w 0x562007c003000a 0xdec44d82bf0652 0x2cc1a18ccd011a 0x227400787e3002a) (w 0x31b400485af0b62 0x225c2f58a83000e 0x47c2f385e11a56 0x2c011805d082e)) (q (w 0x3450180010062 0x2772003c003000a 0xc50180010016 0xaa004c005001a) (w 0x17ac1eb8a83071e 0x179c2f08d2b112e 0x280c000803100ba 0xc0028007111a)))) (q (q (w 0x24007c00d0016 0x18a40e986708013 0x109425a83650fc6 0x17ac5418c1d0712) (w 0x178469588970e42 0x4018805d0bce 0x1c01b888d1406 0x14006800b0006)) (w 0x784ab0012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h31 h48 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3941,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1120 82),(R u34 Z1917 34),(R u119 Z2886 119)⟩,⟨⟨Z365,Z4034,Z365,Z365⟩,(R u82 Z1319 82),(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z627,Z4108,Z627,Z627⟩,(R Z1494 u95 95),(R u48 Z2345 48),Z3644⟩,⟨(R u82 Z914 82),(R u98 Z1740 98),Z2691,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,Z2014,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,Z2205,Z3327⟩,⟨⟨Z663,Z4126,Z663,Z663⟩,Z1530,Z2488,Z3708⟩,⟨Z969,Z1790,(R u119 Z2730 119),Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3996,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1231,Z2065,Z2994⟩,⟨⟨(R u79 Z539 79),Z4068,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1415,(R u48 Z2241 48),Z3489⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,(R u63 (R u31 Z1566 31) 63),(R u98 (R u82 Z2586 82) 98),Z3759⟩,⟨(R u82 Z1010 82),(R u98 Z1836 98),Z2773,Z3903⟩⟩,⟨⟨⟨Z255,Z4017,Z255,Z255⟩,Z1277,Z2102,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z562,Z4090,Z562,Z562⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3569⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4167,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2647,Z3800⟩,⟨Z1072,Z1886,(R u127 (R u119 Z2841 119) 127),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u31 (R u7 Z1137 7) 31),(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,(R u82 Z1329 82),(R u98 Z2157 98),Z3223⟩,⟨⟨(R u79 Z645 79),Z4112,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1499 u95 95) u125 125),Z2374,Z3661⟩,⟨Z938,Z1751,Z2696,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,Z2021,Z2965⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨Z677,Z4130,Z677,Z677⟩,Z1536,Z2513,Z3719⟩,⟨(R u18 Z974 18),Z1795,(R u119 Z2739 119),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4004,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1242,Z2071,Z3003⟩,⟨⟨(R u79 Z544 79),Z4073,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1425,Z2257,Z3496⟩,⟨⟨(R u80 (R u79 Z805 79) 80),Z4155,(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,Z1606,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨Z1023,(R u98 Z1841 98),Z2783,Z3907⟩⟩,⟨⟨⟨Z281,Z4021,Z281,Z281⟩,Z1286,Z2111,Z3113⟩,⟨⟨(R Z588 u16 16),Z4094,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1444,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1695 65) 98),Z2655,Z3806⟩,⟨(R u18 Z1081 18),Z1893,(R u127 (R u119 Z2849 119) 127),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1162 119),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4043,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z650,Z4117,Z650,Z650⟩,Z1506,(R Z2378 u112 112),Z3674⟩,⟨Z952,Z1764,Z2706,Z3849⟩⟩,⟨⟨⟨Z146,Z3987,Z146,Z146⟩,Z1222,(R u48 Z2029 48),Z2971⟩,⟨⟨(R Z510 u66 66),Z4060,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1397,(R u48 Z2228 48),Z3399⟩,⟨⟨(R Z695 u16 16),Z4142,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1542,Z2539,Z3733⟩,⟨(R u18 Z986 18),(R u34 Z1802 34),Z2755,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1256,Z2080,Z3015⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,Z1429,(R Z2272 u112 112),Z3517⟩,⟨⟨(R u80 (R u79 Z811 79) 80),Z4159,(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,(R u80 Z1644 80),(R u119 Z2621 119),Z3774⟩,⟨Z1052,Z1855,Z2794,Z3912⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4026,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u18 Z1297 18),Z2116,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u80 Z598 80),Z4099,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u31 Z1449 31),Z2329,Z3615⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),Z2665,Z3823⟩,⟨Z1100,Z1901,Z2859,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R (R Z1979 u47 47) u55 55),Z2947⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u31 Z1358 31),(R (R Z2195 u47 47) u59 59),Z3319⟩,⟨⟨(R u79 Z657 79),Z4121,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1520,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3683⟩,⟨Z963,Z1777,(R (R Z2724 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,Z1226,(R Z2059 u112 112),Z2984⟩,⟨⟨Z520,Z4064,Z520,Z520⟩,Z1404,Z2233,Z3445⟩,⟨⟨(R u80 Z701 80),Z4146,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1552,(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),Z2762,Z3899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1267,Z2089,Z3085⟩,⟨⟨(R u79 Z555 79),Z4082,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1436,Z2285,Z3546⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4163,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,Z1659,(R u119 Z2632 119),Z3789⟩,⟨Z1063,Z1867,Z2804,Z3916⟩⟩,⟨⟨⟨Z353,Z4030,Z353,Z353⟩,(R u18 Z1306 18),(R u34 Z2126 34),Z3177⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1478,Z2339,Z3633⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),Z2681,Z3829⟩,⟨(R u82 Z1113 82),(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3942,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1126,(R u34 Z1924 34),(R u119 Z2889 119)⟩,⟨⟨(R Z379 u16 16),Z4035,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1322 82),(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z628,Z4109,Z628,Z628⟩,(R (R Z1495 u95 95) u125 125),Z2361,Z3651⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1742 98),Z2693,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1203,(R u48 Z2016 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z664,Z4127,Z664,Z664⟩,Z1533,Z2499,Z3710⟩,⟨Z970,Z1792,Z2733,Z3868⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3997,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1234,Z2067,Z2995⟩,⟨⟨Z541,Z4069,Z541,Z541⟩,Z1421,(R u48 Z2242 48),Z3491⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4152,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,(R u63 (R u31 Z1568 31) 63),(R u98 (R u82 Z2587 82) 98),Z3760⟩,⟨(R u82 Z1011 82),(R u98 Z1837 98),Z2778,Z3904⟩⟩,⟨⟨⟨Z261,Z4018,Z261,Z261⟩,Z1280,Z2103,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z565,Z4091,Z565,Z565⟩,Z1441,Z2307,Z3579⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1689 65) 98),Z2652,Z3801⟩,⟨Z1074,Z1887,(R u127 (R u119 Z2843 119) 127),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u31 (R u7 Z1146 7) 31),(R u98 Z1937 98),Z2912⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z646 79),Z4113,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1500,Z2375,Z3668⟩,⟨Z948,Z1752,Z2697,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R u48 Z2025 48),Z2966⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R (R Z1392 u95 95) u123 123),Z2223,Z3339⟩,⟨⟨(R Z692 u16 16),Z4131,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1539,Z2525,Z3721⟩,⟨(R u18 Z981 18),Z1798,Z2745,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4005,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1245,Z2074,Z3004⟩,⟨⟨(R u79 Z545 79),Z4074,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1426,Z2258,Z3498⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4156,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,(R u31 Z1607 31),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z1033,Z1850,Z2787,Z3908⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4022,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1288,Z2112,Z3117⟩,⟨⟨(R Z590 u16 16),Z4095,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1445,(R (R Z2325 u111 111) u125 125),Z3606⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1719 34),Z2656,Z3808⟩,⟨(R u18 Z1087 18),Z1898,(R u127 (R u119 Z2850 119) 127),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3950,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1168 119),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4044,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u31 Z1342 31),Z2170,(R Z3229 u128 128)⟩,⟨⟨Z652,Z4118,Z652,Z652⟩,Z1510,(R Z2379 u112 112),Z3675⟩,⟨Z960,Z1765,Z2707,Z3854⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,Z1223,(R u48 Z2031 48),Z2972⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,Z1400,(R u48 Z2229 48),Z3410⟩,⟨⟨(R Z697 u16 16),Z4143,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1549,Z2541,Z3735⟩,⟨(R u82 Z997 82),(R u34 Z1803 34),Z2756,Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4009,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1262,Z2083,Z3016⟩,⟨⟨(R u79 Z550 79),Z4078,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1430,(R Z2274 u112 112),Z3521⟩,⟨⟨(R u80 Z815 80),Z4160,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u80 Z1646 80),Z2623,Z3784⟩,⟨Z1053,Z1860,Z2799,Z3913⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4027,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1299 18),Z2117,(R Z3121 u123 123)⟩,⟨⟨(R u80 Z610 80),Z4100,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u31 Z1450 31),(R u48 Z2332 48),Z3619⟩,⟨(R u82 Z902 82),(R u98 Z1730 98),Z2666,Z3826⟩,⟨(R u82 Z1103 82),Z1903,Z2871,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3956,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1192,(R u119 Z1996 119),Z2948⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1365 u59 59),(R (R Z2196 u47 47) u59 59),Z3321⟩,⟨⟨(R u79 Z658 79),Z4122,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1527,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3684⟩,⟨Z965,Z1780,(R (R Z2726 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3993,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1227,(R Z2061 u112 112),Z2989⟩,⟨⟨Z521,Z4065,Z521,Z521⟩,Z1410,(R u48 Z2235 48),Z3446⟩,⟨⟨(R u80 Z711 80),Z4148,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u63 (R u31 Z1557 31) 63),(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),Z2763,Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1268,Z2091,Z3086⟩,⟨⟨(R u79 Z556 79),Z4083,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1437,(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨⟨Z830,Z4164,Z830,Z830⟩,(R u34 (R u1 Z1663 1) 34),(R u119 Z2633 119),Z3791⟩,⟨Z1064,Z1868,(R u127 (R u119 Z2834 119) 127),Z3917⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4031,(R u7 Z354 7),(R u7 Z354 7)⟩,(R u18 Z1308 18),(R u34 Z2137 34),Z3195⟩,⟨⟨Z624,Z4104,Z624,Z624⟩,Z1479,(R u48 Z2341 48),Z3637⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),Z2682,Z3830⟩,⟨(R u82 Z1114 82),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3943,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,Z1929,(R u119 Z2891 119)⟩,⟨⟨(R u80 Z393 80),Z4036,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3221⟩,⟨⟨(R Z639 u15 15),Z4110,(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R Z1496 u95 95) u125 125),Z2363,Z3654⟩,⟨Z917,(R u98 (R Z1745 u66 66) 98),Z2694,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,(R u48 Z2019 48),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1388 u95 95),(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨⟨Z669,Z4128,Z669,Z669⟩,Z1534,Z2511,Z3716⟩,⟨(R u18 Z971 18),Z1793,Z2736,Z3873⟩⟩,⟨⟨⟨Z194,Z3998,Z194,Z194⟩,Z1235,Z2068,Z2997⟩,⟨⟨Z542,Z4071,Z542,Z542⟩,Z1423,Z2252,Z3493⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z4153,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,(R u63 (R u31 Z1571 31) 63),Z2594,Z3761⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),Z2781,Z3905⟩⟩,⟨⟨⟨Z262,Z4019,Z262,Z262⟩,Z1282,Z2106,Z3111⟩,⟨⟨Z569,Z4092,Z569,Z569⟩,Z1442,Z2309,Z3582⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1692 65) 98),Z2653,Z3803⟩,⟨Z1076,Z1888,(R u127 (R u119 Z2846 119) 127),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,(R u98 Z1942 98),Z2920⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1334 82),(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z647 79),Z4114,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1503,(R Z2376 u112 112),Z3670⟩,⟨Z949,Z1754,Z2699,Z3847⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3985,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1216,(R u48 Z2026 48),Z2968⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2224 48),Z3341⟩,⟨⟨(R Z693 u16 16),Z4132,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1540,Z2537,Z3722⟩,⟨(R u18 Z983 18),Z1799,(R Z2751 u125 125),Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4006,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1251,Z2076,Z3007⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,Z1427,Z2259,Z3500⟩,⟨⟨(R u80 (R u79 Z808 79) 80),Z4157,(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,(R (R Z1632 u16 16) u64 64),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z1044,Z1852,Z2788,Z3910⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4023,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1290 18),Z2114,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z591 u16 16),Z4096,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1446,(R (R Z2326 u111 111) u125 125),Z3610⟩,⟨(R u18 Z885 18),(R u34 Z1720 34),Z2657,Z3810⟩,⟨(R u18 Z1089 18),Z1899,(R u127 (R u119 Z2852 119) 127),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3951,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1176 u71 71) u95 95),Z1955,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4045,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u31 Z1346 31),(R (R Z2191 u47 47) u59 59),Z3317⟩,⟨⟨Z654,Z4119,Z654,Z654⟩,Z1516,(R Z2381 u112 112),Z3680⟩,⟨Z961,Z1766,(R (R Z2721 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,Z1224,Z2047,Z2977⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,Z1401,(R u48 Z2230 48),Z3427⟩,⟨⟨(R u80 Z699 80),Z4144,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1550,(R u34 (R u18 Z2551 18) 34),Z3737⟩,⟨(R u82 Z998 82),(R u34 Z1815 34),Z2757,Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4010,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1264,Z2086,Z3017⟩,⟨⟨(R u79 Z551 79),Z4080,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1432,(R Z2275 u112 112),Z3524⟩,⟨⟨(R u80 Z817 80),Z4161,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u80 Z1649 80),(R u119 Z2626 119),Z3786⟩,⟨Z1057,Z1862,Z2801,Z3914⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4028,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1302 18),(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z611,Z4101,Z611,Z611⟩,(R u31 Z1459 31),(R u48 Z2333 48),Z3620⟩,⟨(R u82 Z903 82),(R u98 Z1731 98),Z2671,Z3827⟩,⟨(R u82 Z1107 82),Z1904,Z2872,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3957,Z88,Z88⟩,Z1198,(R (R Z2006 u71 71) u111 111),Z2958⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,Z2198,Z3323⟩,⟨⟨(R u79 Z659 79),Z4123,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1528,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3703⟩,⟨Z966,Z1781,(R u119 Z2727 119),Z3862⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3994,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1228,(R Z2062 u112 112),Z2990⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,Z1413,(R u48 Z2236 48),Z3458⟩,⟨⟨(R u80 Z712 80),Z4149,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u63 (R u31 Z1560 31) 63),(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2767,Z3901⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4015,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1273,Z2093,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4084,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4165,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),(R u119 Z2639 119),Z3794⟩,⟨Z1069,Z1872,(R u127 (R u119 Z2837 119) 127),Z3918⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4032,(R u7 Z356 7),(R u7 Z356 7)⟩,Z1311,Z2140,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z625,Z4106,Z625,Z625⟩,Z1481,(R u48 Z2342 48),Z3639⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),Z2683,Z3831⟩,⟨(R u82 Z1115 82),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u7 Z1132 7),(R u98 Z1932 98),(R u119 Z2892 119)⟩,⟨⟨(R Z402 u71 71),Z4037,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3222⟩,⟨⟨(R Z644 u15 15),Z4111,(R Z644 u15 15),(R Z644 u15 15)⟩,(R (R Z1497 u95 95) u125 125),Z2365,Z3656⟩,⟨Z937,Z1746,Z2695,Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1211,(R u48 Z2020 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4054,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,Z1535,Z2512,Z3718⟩,⟨(R u18 Z972 18),Z1794,(R u119 Z2738 119),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1239,Z2070,Z2998⟩,⟨⟨(R u79 Z543 79),Z4072,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1424,Z2253,Z3495⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z4154,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,(R u31 (R Z1574 u15 15) 31),Z2604,Z3762⟩,⟨Z1021,(R u98 Z1840 98),Z2782,Z3906⟩⟩,⟨⟨⟨Z276,Z4020,Z276,Z276⟩,Z1285,Z2109,Z3112⟩,⟨⟨(R Z587 u16 16),Z4093,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1443,Z2311,Z3589⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1694 65) 98),Z2654,Z3805⟩,⟨(R u18 Z1077 18),Z1892,(R u127 (R u119 Z2847 119) 127),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u119 Z1159 119),(R u98 Z1944 98),Z2922⟩,⟨⟨(R u1 Z421 1),Z4042,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1337,(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4116,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1504,(R Z2377 u112 112),Z3672⟩,⟨Z951,Z1763,Z2700,Z3848⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,Z1217,(R u48 Z2028 48),Z2969⟩,⟨⟨(R Z507 u66 66),Z4059,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1394,Z2227,Z3385⟩,⟨⟨(R Z694 u16 16),Z4141,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1541,Z2538,Z3724⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),Z2753,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4007,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1254,Z2077,Z3013⟩,⟨⟨Z547,Z4076,Z547,Z547⟩,Z1428,(R Z2271 u112 112),Z3505⟩,⟨⟨(R u80 (R u79 Z809 79) 80),Z4158,(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,Z1643,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z1051,Z1854,Z2789,Z3911⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4024,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1293 18),Z2115,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u80 Z597 80),Z4098,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1447,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1723 34),Z2664,Z3813⟩,⟨(R u18 Z1094 18),Z1900,(R u119 Z2855 119),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z429,Z4046,Z429,Z429⟩,(R u31 Z1353 31),(R (R Z2193 u47 47) u59 59),Z3318⟩,⟨⟨(R u79 Z656 79),Z4120,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1519,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3682⟩,⟨Z962,Z1770,(R (R Z2722 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z173,Z3991,Z173,Z173⟩,Z1225,Z2053,Z2978⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,Z1402,Z2232,Z3439⟩,⟨⟨(R u80 Z700 80),Z4145,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1551,(R u34 (R u18 Z2557 18) 34),Z3738⟩,⟨(R u82 Z999 82),Z1824,Z2761,Z3898⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,Z2088,Z3071⟩,⟨⟨Z554,Z4081,Z554,Z554⟩,Z1433,Z2276,Z3533⟩,⟨⟨(R u80 Z820 80),Z4162,(R u80 Z820 80),(R u80 Z820 80)⟩,(R (R Z1654 u95 95) u128 128),(R u119 Z2627 119),Z3787⟩,⟨Z1058,Z1866,Z2802,Z3915⟩⟩,⟨⟨⟨(R (R u7 Z321 7) u15 15),Z4029,(R (R u7 Z321 7) u15 15),(R (R u7 Z321 7) u15 15)⟩,(R u18 Z1303 18),(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨⟨Z615,Z4102,Z615,Z615⟩,(R Z1472 u61 61),Z2336,Z3632⟩,⟨(R u82 Z906 82),(R u98 Z1732 98),Z2678,Z3828⟩,⟨(R u82 Z1109 82),Z1905,Z2878,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1201,Z2011,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1370,Z2200,Z3325⟩,⟨⟨(R u79 Z660 79),Z4125,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1529,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3706⟩,⟨Z967,Z1789,(R u119 Z2729 119),Z3863⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3995,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1230,Z2064,Z2992⟩,⟨⟨(R Z533 u15 15),Z4067,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1414,(R u48 Z2240 48),Z3488⟩,⟨⟨(R u80 Z713 80),Z4150,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u63 (R u31 Z1562 31) 63),(R u98 (R u82 Z2583 82) 98),Z3758⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z2768,Z3902⟩⟩,⟨⟨⟨Z249,Z4016,Z249,Z249⟩,Z1274,Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z558,Z4088,Z558,Z558⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4166,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3799⟩,⟨Z1071,Z1877,(R u127 (R u119 Z2840 119) 127),Z3921⟩⟩,⟨⟨⟨(R u7 Z359 7),Z4033,(R u7 Z359 7),(R u7 Z359 7)⟩,(R u82 Z1316 82),(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z626,Z4107,Z626,Z626⟩,Z1490,(R u48 Z2344 48),Z3641⟩,⟨(R u82 Z912 82),(R u98 Z1739 98),Z2690,Z3832⟩,⟨(R u82 Z1119 82),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64),Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
